#!/usr/bin/env python3
# Copyright 2026 Rattle Foundation contributors
# SPDX-License-Identifier: Apache-2.0
"""planted.py COMPILER [NAME...]: plants bugs that a real change could make in the time calls of the ARM64 runtime, and
requires that `time_verify` fails for each.

COMPILER is a Mac compiler with its `libantt_facade.dylib` beside it. It builds the compiler of this tree once, and again for
each bug, but then only the crate with the bug and the executable: about half a minute a bug on an M4 Pro. NAME runs just
those bugs.

A bug is caught only if the compiler still builds, is not the sound one, and `time_verify` ends with a status that is named
here. "It fails" isn't enough: without the branch for a null pointer the call crashes, whether or not a check reads the times.

The bugs go into a copy of `rattle/`, so the checkout is never written to. It refuses to run as root: with a bug planted, the
calls would set this Mac's clock. For anyone else they answer EPERM. Exit 0 only if every bug is caught.
"""

import contextlib
import os
import shutil
import signal
import subprocess as sp
import sys
import tempfile
from pathlib import Path

RATTLE = Path(__file__).resolve().parents[5] / "rattle"
RUNTIME = "compiler/backend/arm64/src/runtime.rt"
DARWIN = "compiler/backend/arm64/src/darwin.rt"
# What the build makes of the crate with the bugs, and the executable.
MADE = ("arm64_macos.interface", "arm64_macos.rtc", "arm64_macos.mir", "rattle")
# The library's crates, and what each uses.
CRATES = {"core": "", "os": ",core", "global": ",core", "access": ",core,os", "alloc": ",core,global",
          "heap": ",core,os,access,alloc", "std": ",core,os,access,heap,global,alloc"}

# name | file | exact text, whose last line goes | the statuses that count as caught | what goes wrong
# A status is the number of the check that fails first, and -11 a crash. Without an instruction a register can keep what was in
# it, and which check sees that isn't fixed, so some have two.
BUGS = [
    # A call of a check, or of a translation, is left out.
    ("gettimeofday-widening", RUNTIME, """
            b.emit(ldr_uoff(Width::B32, X10, X9, 2));
            b.emit(str_uoff(Width::B64, X10, X9, 1));""", (22,), "the high half of tv_usec keeps what was there"),
    ("settimeofday-microseconds", RUNTIME, """
            refuse_wide_fraction(&mut b, X0, 1, 1_000_000, wide);""", (32,), "a million microseconds are a second more"),
    ("settimeofday-seconds", RUNTIME, """
            refuse_wide_fraction(&mut b, X0, 0, 8_277_292_036, wide);""", (34,), "a time after Linux's last one is taken"),
    ("settimeofday-zone", RUNTIME, """
            refuse_wide_zone(&mut b, X1, wide);""", (36,), "a zone that Linux refuses is taken"),
    ("clock-settime-row", DARWIN, """
        "clock_settime" => CallKind::ClockSet,""", (41,), "the call is ENOSYS"),
    ("clock-settime-clock", RUNTIME, """
            b.cbnz(X0, wide);""", (49,), "a clock that can't be set is EFAULT with a null pointer"),
    ("clock-settime-null", RUNTIME, """
            b.cbz(X1, fault);""", (-11,), "libc reads the null pointer"),
    ("clock-settime-seconds", RUNTIME, """
            refuse_wide_fraction(&mut b, X1, 0, 8_277_292_036, wide);""", (50,), "a time after Linux's last one is taken"),
    ("clock-settime-nanoseconds", RUNTIME, """
            refuse_wide_fraction(&mut b, X1, 1, 1_000_000_000, wide);""", (52,), "a second of nanoseconds is a second more"),
    ("utimes-first", RUNTIME, """
            refuse_wide_fraction(&mut b, X1, 1, 1_000_000, wide);""", (87,), "the first time's microseconds aren't checked"),
    ("utimes-second", RUNTIME, """
            refuse_wide_fraction(&mut b, X1, 3, 1_000_000, wide);""", (87,), "the second time's microseconds aren't checked"),
    ("futimesat-first", RUNTIME, """
            refuse_wide_fraction(&mut b, X2, 1, 1_000_000, wide);""", (97,), "the first time's microseconds aren't checked"),
    ("futimesat-second", RUNTIME, """
            refuse_wide_fraction(&mut b, X2, 3, 1_000_000, wide);""", (97,), "the second time's microseconds aren't checked"),
    ("utimes-null", RUNTIME, """
            b.emit(movz(X3, 0, 0)); // no flags: `utimes` follows the link
            b.cbz(X12, no_times);""", (-11,), "a null pointer, which means now, is read"),
    ("utimes-copy", RUNTIME, """
            b.emit(movz(X3, 0, 0)); // no flags: `utimes` follows the link
            b.cbz(X12, no_times);
            copy_timeval_pair(&mut b, X12);""", (84,), "both times are what was on the stack"),
    ("futimesat-directory", RUNTIME, """
            b.emit(mov_reg(X12, X2));
            b.emit(movz(X2, 0, 0));
            b.emit(movz(X3, 0, 0));
            fix_dirfd(&mut b, X0);""", (92,), "Linux's AT_FDCWD is no descriptor on a Mac"),
    ("futimesat-null", RUNTIME, """
            fix_dirfd(&mut b, X0);
            b.cbz(X12, no_times);""", (-11,), "a null pointer, which means now, is read"),
    ("futimesat-copy", RUNTIME, """
            fix_dirfd(&mut b, X0);
            b.cbz(X12, no_times);
            copy_timeval_pair(&mut b, X12);""", (94,), "both times are what was on the stack"),
    # An instruction of `refuse_wide_zone` is left out.
    ("zone-null", RUNTIME, """
fn refuse_wide_zone(b: &mut CodeBuf, src: u32, bad: usize) {
    let fine = b.new_label();
    b.cbz(src, fine);""", (-11,), "a null pointer, which means no zone, is read"),
    ("zone-load", RUNTIME, """
    b.emit(ldr_uoff(Width::B32, X10, src, 0));""", (36, 38), "the zone isn't read"),
    ("zone-sign", RUNTIME, """
    b.emit(sxt(Width::B32, X10, X10));""", (39,), "-900, the least that Linux takes, is refused"),
    ("zone-shift", RUNTIME, """
    b.emit(add_imm(X10, X10, 900));""", (36,), "901 is taken"),
    ("zone-compare", RUNTIME, """
    b.emit(cmp_imm(X10, 1800));""", (36,), "the branch reads older flags"),
    ("zone-branch", RUNTIME, """
    b.b_cond(Cond::Hi, bad);""", (36,), "no zone is refused"),
    # An instruction of `refuse_wide_fraction` is left out.
    ("fraction-null", RUNTIME, """
fn refuse_wide_fraction(b: &mut CodeBuf, src: u32, at: u32, limit: u64, bad: usize) {
    let fine = b.new_label();
    b.cbz(src, fine);""", (-11,), "a null pointer, which means now, is read"),
    ("fraction-limit", RUNTIME, """
    b.load_imm(X9, limit);""", (32, 33), "the limit is what X9 held"),
    ("fraction-load", RUNTIME, """
    b.emit(ldr_uoff(Width::B64, X10, src, at));""", (32, 33), "the number isn't read"),
    ("fraction-compare", RUNTIME, """
    b.emit(cmp_reg(X10, X9));""", (32, 33), "the branch reads older flags"),
    ("fraction-branch", RUNTIME, """
    b.b_cond(Cond::Hs, bad);""", (32,), "nothing is refused"),
    # An instruction of `copy_timeval_pair` is left out.
    ("copy-thousand", RUNTIME, """
    b.load_imm(X11, 1000);""", (85,), "the factor is what X11 held"),
    ("copy-multiply", RUNTIME, """
        b.emit(mul(X10, X10, X11));""", (85,), "microseconds are taken for nanoseconds"),
    ("copy-load-seconds", RUNTIME, """
        b.emit(ldr_uoff(Width::B64, X9, src, at));""", (84,), "the seconds aren't the caller's"),
    ("copy-load-microseconds", RUNTIME, """
        b.emit(ldr_uoff(Width::B64, X10, src, at.wrapping_add(1)));""", (84, 85), "the microseconds aren't the caller's"),
    ("copy-store-seconds", RUNTIME, """
        b.emit(str_uoff(Width::B64, X9, SP, at));""", (84,), "the seconds are what was on the stack"),
    ("copy-store-nanoseconds", RUNTIME, """
        b.emit(str_uoff(Width::B64, X10, SP, at.wrapping_add(1)));""", (84, 85), "the nanoseconds are what was on the stack"),
]


# A crash counts only after this check, the last one before the call with the null pointer.
CRASHES_AFTER = {"clock-settime-null": "clock_settime(11) ", "utimes-null": "futimesat refuses ", "futimesat-null": "futimesat refuses ",
                 "zone-null": "gettimeofday ", "fraction-null": "futimesat refuses "}
STOPS = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)
stopped = []


def plant(text, old):
    """The source without the last line of `old`, which has to be there once."""
    if text.count(old) != 1:
        raise ValueError(f"its text is there {text.count(old)} times, not once")
    return text.replace(old, old[:old.rindex("\n")])


def copy(source, target):
    """With -c a copy on the same APFS volume takes no room. To another volume, `cp` refuses it."""
    if sp.run(["cp", "-Rc", source, target], capture_output=True).returncode != 0:
        shutil.rmtree(target, ignore_errors=True)
        sp.run(["cp", "-R", source, target], check=True)


@contextlib.contextmanager
def stops_wait():
    """A stop that comes meanwhile is answered at the end. The signals aren't blocked: a child would inherit that."""
    came = []
    before = {each: signal.signal(each, lambda number, _: came.append(number)) for each in STOPS if signal.getsignal(each) is stop}
    try:
        yield
    finally:
        for each, handler in before.items():
            signal.signal(each, handler)
        if came:
            stop(came[0], None)


def made(what, command):
    # In a group of its own, so that no compiler runs on if this script is stopped. A stop during `Popen` would leave one that
    # nobody knows. Python drops a `SystemExit` that comes up in a destructor, so a stop is looked for here too.
    if stopped:
        sys.exit(stopped[0])
    child = None
    try:
        with stops_wait():
            child = sp.Popen(command, stdout=sp.PIPE, stderr=sp.STDOUT, text=True, start_new_session=True)
        said, _ = child.communicate()
    except BaseException:
        if child is not None and child.returncode is None:
            # macOS says EPERM if the command has just ended.
            with contextlib.suppress(PermissionError, ProcessLookupError):
                os.killpg(child.pid, signal.SIGKILL)
            child.wait()
        raise
    if child.returncode != 0:
        raise ValueError(f"{what} doesn't build: " + said[-2000:].strip())


def build(tree, stage, compiler, *options):
    made("the compiler", [sys.executable, "-B", tree / "bootstrap/macos/build_rattle.py", "build-rattle", compiler, stage,
                          "--dylib", compiler.parent / "libantt_facade.dylib", *options])
    return (stage / "rattle").read_bytes()


def status_of_test(tree, stage):
    """How `time_verify` ends, and what it says of a check that fails, or else the last check that passed."""
    with tempfile.TemporaryDirectory(dir=stage.parent) as folder:
        binary = Path(folder, "time_verify")
        made("time_verify", [
            stage / "rattle", "build", "--unproved", "--target", "arm64-macos", "--baseline", "--crate-name", "app",
            "--output", binary, "--library-crates", ",".join(CRATES),
            *(f"{name}={tree}/library/{name}/src/lib.rt{uses}" for name, uses in CRATES.items()),
            f"app={tree}/bootstrap/macos/tests/time_verify/src/main.rt,core,os,std"])
        run = sp.run([binary], cwd=folder, capture_output=True, text=True, timeout=60)
    last = (run.stdout.splitlines() or ["nothing"])[-1]
    failed = (line for line in run.stderr.splitlines() if line.startswith("FAIL"))
    return run.returncode, next(failed, f"no FAIL line after {last}")


def ignore_stops():
    for each in STOPS:
        signal.signal(each, signal.SIG_IGN)


def stop(number, _):
    """Ends the script so that its temporary folder goes. A second signal doesn't cut that short."""
    ignore_stops()
    stopped.append(128 + number)
    sys.exit(stopped[0])


@contextlib.contextmanager
def work_folder():
    """A temporary folder, whose removal takes a while, and which no signal cuts short."""
    with tempfile.TemporaryDirectory(prefix="planted-") as work:
        try:
            yield work
        finally:
            ignore_stops()


def main():
    if os.geteuid() == 0:
        sys.exit("planted.py: not as root: with a bug planted, the test would set this Mac's clock")
    if len(sys.argv) < 2 or sys.argv[1].startswith("-"):
        sys.exit("usage: planted.py COMPILER [NAME...]")
    compiler, names = Path(sys.argv[1]).resolve(), sys.argv[2:]
    for file in (compiler, compiler.parent / "libantt_facade.dylib", RATTLE / "build/compiler/cli/source-hash/src/lib.rt"):
        if not file.is_file():
            sys.exit(f"planted.py: there is no {file}. rattle/bootstrap/macos/README.md says how to build a compiler")
    if unknown := set(names) - {bug[0] for bug in BUGS}:
        sys.exit(f"planted.py: no bug is named {', '.join(sorted(unknown))}")
    for number in STOPS:
        if signal.getsignal(number) != signal.SIG_IGN:  # (`nohup` ignores SIGHUP)
            signal.signal(number, stop)
    bugs = [bug for bug in BUGS if not names or bug[0] in names]
    caught = 0
    with work_folder() as work:
        tree, stage = Path(work, "rattle"), Path(work, "stage")
        copy(RATTLE, tree)
        try:
            sound = build(tree, stage, compiler)
            status, said = status_of_test(tree, stage)
        except (ValueError, sp.SubprocessError) as error:
            sys.exit(f"planted.py: with no bug planted, {error}")
        if status != 0:
            sys.exit(f"planted.py: time_verify fails with no bug planted: status {status}, {said}")
        for name, file, old, wanted, wrong in bugs:
            source = (tree / file).read_text(encoding="utf-8")
            try:
                (tree / file).write_text(plant(source, old), encoding="utf-8")
                for output in MADE:
                    (stage / output).unlink(missing_ok=True)
                if build(tree, stage, compiler, "--skip-existing") == sound:
                    raise ValueError("the compiler is the same as without it")
                status, said = status_of_test(tree, stage)
                if status not in wanted:
                    raise ValueError(f"status {status}, not {' or '.join(map(str, wanted))}; {said}")
                if status < 0 and f"after PASS: {CRASHES_AFTER[name]}" not in said:
                    raise ValueError(f"it crashes, but not after {CRASHES_AFTER[name].strip()}; {said}")
                caught += 1
                print(f"caught  {name}: {wrong}. Status {status}, {said}", flush=True)
            except (ValueError, sp.SubprocessError) as error:
                print(f"MISSED  {name}: {error}", flush=True)
            (tree / file).write_text(source, encoding="utf-8")
    print(f"{caught} of {len(bugs)} planted bugs caught")
    return caught != len(bugs)


if __name__ == "__main__":
    sys.exit(main())
