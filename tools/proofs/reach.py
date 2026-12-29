# Copyright 2026 Open Rattle contributors
# SPDX-License-Identifier: Apache-2.0
"""Which proof targets a change can reach: the part of tools/proofs that needs no Bazel and no container.

A *workspace* is a folder with a MODULE.bazel: `rattle/` and the folders of `stack/` that prove something
(`stack/http`, `stack/crypto`). A stack workspace uses `@rattle` (the folder `rattle/`), so a change under
`rattle/` can reach it too. For a changed path this module says which workspace and Bazel package it is in,
or why it is no input of any proof. Bazel itself (in the container) then turns packages into targets with
`rdeps`. A path that cannot be placed widens the plan, never narrows it.

Standard library only."""
import re

RATTLE = "rattle"

# Files that every rule of the workspace reads, or that change what Bazel loads.
WORKSPACE_FILES = ("MODULE.bazel", "MODULE.bazel.lock", ".bazelrc", ".bazelversion", "REPO.bazel", "user.bazelrc")
# Paths of rattle/ that every rule of every workspace reads.
RATTLE_GLOBAL = re.compile(r"^rattle/(bazel/|third_party/|bootstrap(\.sh|/)|antt/|BUILD\.bazel$)|\.bzl$")
# Outside rattle/: antt builds the checker that every proof runs, the models are read by a repository rule.
OUTSIDE_GLOBAL = re.compile(r"^(antt/|x86-model/)")
# Paths that no proof reads. The order matters: the first match wins.
INERT = re.compile(
    r"^(LICENSE|NOTICE|MAINTAINERS|CODE_OF_CONDUCT\.md|\.gitattributes|\.gitignore|\.github/|docs/|rfcs/|skills/|tools/|"
    r"antt/(docs|editors|bench)/|antt/[^/]*\.md$|rattle/(docs/|[^/]*\.md$|LICENSE|NOTICE)|[^/]*\.md$|stack/[^/]*\.(md|py|sh|ps1)$)")
ANTT_INERT = re.compile(r"^antt/(docs|editors|bench)/|^antt/[^/]*\.md$|^antt/LICENSE")


def workspaces(tree_paths):
    """The workspace folders of a tree, from its list of file paths: `rattle` first, then the stack ones sorted."""
    found = set()
    for p in tree_paths:
        if p.endswith("/MODULE.bazel"):
            d = p[: -len("/MODULE.bazel")]
            if d == RATTLE or d.startswith("stack/"):
                found.add(d)
    return sorted(found, key=lambda d: (d != RATTLE, d))


def deepest_workspace(path, wss):
    best = None
    for w in wss:
        if path.startswith(w + "/") and (best is None or len(w) > len(best)):
            best = w
    return best


def package_of(path, ws, has_build):
    """The nearest folder at or above `path`, inside `ws`, that has a BUILD file (`""` is the root package), or None.
    `has_build(dir)` says whether a folder (relative to the repository) has a BUILD.bazel or BUILD."""
    d = path.rsplit("/", 1)[0] if "/" in path else ""
    while True:
        if has_build(d):
            return d[len(ws) + 1:] if d != ws else ""
        if d == ws or d == "":
            return None
        d = d.rsplit("/", 1)[0] if "/" in d else ""


class Plan:
    """What the changed paths select.

    full[workspace] -> the reason that every target of the workspace is selected (a dict ws -> reason)
    packages[workspace] -> packages of that workspace that changed
    rattle_packages -> packages of rattle/ that changed (they reach the stack workspaces through @rattle)
    left_out -> [(path, reason)]: changed paths that are no input of a proof, said plainly
    """

    def __init__(self, wss):
        self.workspaces = list(wss)
        self.full = {}
        self.packages = {w: set() for w in wss}
        self.rattle_packages = set()
        self.left_out = []

    def widen(self, reason, which=None):
        for w in which or self.workspaces:
            self.full.setdefault(w, reason)

    def selects_anything(self):
        return bool(self.full or any(self.packages.values()) or self.rattle_packages)


def make_plan(changed, tree_paths, has_build, full_reason=None):
    """`changed`: paths from `git diff --name-only`. `tree_paths`: every path of the new tree (to find workspaces).
    `has_build(dir)`: does the folder have a BUILD file in the new tree."""
    wss = workspaces(tree_paths)
    plan = Plan(wss)
    if full_reason:
        plan.widen(full_reason)
    if not wss:
        plan.left_out.append(("(tree)", "no workspace (MODULE.bazel) found: nothing can be selected"))
        return plan
    for path in changed:
        if ANTT_INERT.match(path):
            plan.left_out.append((path, "documentation of antt: no proof reads it"))
        elif OUTSIDE_GLOBAL.match(path):
            plan.widen(f"{path.split('/')[0]}/ changed: every proof runs the checker built from it")
        elif RATTLE_GLOBAL.search(path):
            plan.widen(f"{path}: a file that every rule reads")
        elif INERT.match(path):
            plan.left_out.append((path, "no proof reads it"))
        else:
            ws = deepest_workspace(path, wss)
            if ws is None:
                plan.left_out.append((path, "in no Bazel workspace"))
                continue
            name = path[len(ws) + 1:]
            if "/" not in name and name in WORKSPACE_FILES:
                plan.widen(f"{path}: a file that every rule of {ws} reads", [ws] if ws != RATTLE else None)
                continue
            pkg = package_of(path, ws, has_build)
            if pkg is None:
                plan.left_out.append((path, f"in no Bazel package of {ws}"))
            elif ws == RATTLE:
                plan.rattle_packages.add(pkg)
                plan.packages[RATTLE].add(pkg)
            else:
                plan.packages[ws].add(pkg)
    return plan


def label_set(ws, pkgs, via_rattle=False):
    """`//pkg:*` for each package (root package: `//:*`); `@rattle//pkg:*` when the packages are rattle's seen from a stack workspace."""
    prefix = "@rattle//" if via_rattle else "//"
    return [f"{prefix}{p}:*" for p in sorted(pkgs)]


# The tests of a program with `loopback`. They are `manual`, so no pattern of a run takes them: CI
# names those that a change reaches (tools/ci/bazel_select.py). A test of a program builds it, and
# so proves it.
LOOPBACK_TESTS = 'attr("tags", "\\bneeds_loopback\\b", //...)'

# A crate that building proves. `bazel test //...` builds one even if no test names it; a selection of tests alone does not, so a
# crate that no test depends on, or only tests with something unproved below them, was proved by no run. Those are named themselves.
_MANUAL = 'attr("tags", "\\bmanual\\b", //...)'
# The tests that `bazel test //...` runs plus the manual ones of //compiler:proved (the compiler's own proofs).
_TESTS = '(tests(//...) except %s) union tests(//compiler:proved)' % _MANUAL
# The proved crates that no run builds, each with why.
LEFT_OUT = {
    "//examples/kernel:kernel": "checking its theorem takes 26.6 GiB of memory (its contracts 14.8); a runner has 16",
    "//examples/kernel/cli:cli": "building it proves //examples/kernel:kernel",
}


def without_left_out(query, left_out):
    """QUERY without the labels of LEFT_OUT."""
    return "%s except set(%s)" % (query, " ".join(left_out)) if left_out else query


# A test proves a crate only if building it needs that crate's theorem. Some rules read an interface or an object and no more
# (errors_test, imports_test, ...), so the kinds that build the proof are listed: a new kind counts as proving nothing until
# it is added here. It was compared with Bazel's action graph on the tree of 29 Dec 2026: no crate counted as proved that is not.
_PROVING_RULES = "^(_theorem_test|_verdict_test|_run_test|_crate_test|sh_test) rule$"
# A test counts for nothing if something below it is unproved, if a rule in between reads only a part of a crate, or if a
# `select` chooses there: a query follows every branch, and a build only one.
_NOT_THE_WHOLE_PROOF = ('attr("proved", "0", kind(rule, //...))'
                        ' union kind("^(_hosted_binary|_imports|_shims|_dev) rule$", //...)'
                        # every kind of rule: the `select` can stand in a crate, an alias, a filegroup, a genrule, the `data` of a test.
                        # The clause reaches all that is above that rule.
                        ' union kind(" rule$", rdeps(//..., kind("^config_setting rule$", //...), 1))')
_PROVING = '(kind("%s", %s) except rdeps(//..., %s))' % (_PROVING_RULES, _TESTS, _NOT_THE_WHOLE_PROOF)
UNTESTED_CRATES = without_left_out(('let built = attr("proves_on_build", "1", attr("proved", "1", kind("^_(library|binary) rule$", //...))) in '
                                    '$built except %s except deps(%s)' % (_MANUAL, _PROVING)), LEFT_OUT)


# Everything a workspace can prove. rattle/: the tests above and every crate that none of them proves. A stack workspace: every rule;
# the proofs run when a rattle_library is built.
ALL_RATTLE = '%s union (%s)' % (_TESTS, UNTESTED_CRATES)
ALL_STACK = "kind('rule', //...)"
# What a whole run of rattle/ proves: everything that it builds, without what hangs only from a test that proves nothing.
PROVEN_BY_A_WHOLE_RUN = 'deps((%s) except ((%s) except %s))' % (ALL_RATTLE, _TESTS, _PROVING)


def selection_queries(plan, ws):
    """(reach, everything): two Bazel query expressions for a workspace. `reach` is None when no changed path reaches the
    workspace; it equals `everything` when the workspace is selected as a whole. The driver intersects `reach` with `everything`
    (a manual test that is not in //compiler:proved is not run)."""
    everything = ALL_RATTLE if ws == RATTLE else ALL_STACK
    if ws in plan.full:
        return everything, everything
    sets = label_set(ws, plan.packages[ws])
    if ws != RATTLE and plan.rattle_packages:
        sets += label_set(ws, plan.rattle_packages, via_rattle=True)
    if not sets:
        return None, everything
    reach = f"rdeps(//..., set({' '.join(sets)}))"
    # rattle/: the tests (of a suite too) and whatever else is reached, of which `everything` keeps the untested crates
    return (f"tests({reach}) union ({reach})" if ws == RATTLE else f"kind('rule', {reach})"), everything


def crates_query(ws):
    """The query for the crates of a workspace that are built, not tested: what `everything` names beside the tests."""
    return UNTESTED_CRATES if ws == RATTLE else None


def built_not_tested(plan, ws):
    """Targets that are built, not tested, that the plan adds for a workspace: //compiler:verdicts (a filegroup of the
    compiler's results) when the compiler changed or the whole of rattle/ is selected."""
    if ws != RATTLE:
        return []
    if RATTLE in plan.full or any(p == "compiler" or p.startswith("compiler/") for p in plan.packages[RATTLE]):
        return ["//compiler:verdicts"]
    return []
