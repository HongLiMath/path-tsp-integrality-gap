"""Check the Lean sources, axiom dependencies and kernel replay.

From the repository root with elan, Git and Python 3.9+ installed, run

    lake exe cache get
    python3 verify.py

To inspect the definitions and theorem statements after the build, run

    lake env lean audit/Statements.lean
"""
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def source():
    modules = {p.stem: p for p in (HERE / "PathTSP").glob("*.lean")}
    modules["PathTSP"] = HERE / "PathTSP.lean"
    seen = set()
    todo = ["PathTSP"]
    while todo:
        nm = todo.pop()
        if nm in seen:
            continue
        require(nm in modules, f"Missing source module {nm}")
        seen.add(nm)
        raw = modules[nm].read_text(encoding="utf-8")
        s = re.sub(r'(?s)/-.*?-/|--[^\n]*|"(?:\\.|[^"\\])*"', "", raw)
        markers = r"admit|sorry|sorryAx|axiom|unsafe|partial|native_decide|implemented_by|opaque|extern|run_tac"
        if nm != "PathTSP":
            markers += r"|macro|elab|run_cmd|set_option"
        found = re.search(rf"\b({markers})\b", s)
        if found:
            raise SystemExit(f"Inspect token {found[0]} in {nm}")
        todo.extend(re.findall(r"^import PathTSP\.(\w+)\s*$", s, re.M))
    require(seen == modules.keys(), f"Modules not imported: {modules.keys() - seen}")
    main = modules["PathTSP"].read_text(encoding="utf-8")
    targets = re.findall(r"^#print axioms (\S+)\s*$", main, re.M)
    require(len(targets) == len(set(targets)), "Duplicate audit target")
    for nm in ["PathTSP.verified", "PathTSP.Exact.uniform", "PathTSP.Exact.refinement",
               "PathTSP.Exact.optimal_factor", "PathTSP.HK.three_halves", "PathTSP.path_tsp_gap"]:
        require(nm in targets, f"Missing target {nm}")
    lines = sum(len(p.read_text(encoding="utf-8").splitlines()) for p in modules.values())
    print(f"Source: {len(modules)} Lean files, {lines} lines including root, {len(targets)} audit targets")
    return len(modules), set(targets)


def run(*cmd):
    print("+", " ".join(cmd), flush=True)
    done = subprocess.run(cmd, cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding="utf-8", errors="replace")
    if done.returncode or "PANIC" in done.stdout or "uncaught exception" in done.stdout:
        print(done.stdout)
        raise SystemExit(f"Verification process failed with status {done.returncode}")
    return done.stdout


def axioms(s):
    return {x.strip() for x in s.split(",") if x.strip()}


def audit(root_log, replay_log, modules, targets):
    logs = root_log + "\n" + replay_log
    require(not re.search(r"PANIC|uncaught exception|sorryAx|declaration uses .sorry.|error:", logs),
            "Diagnostic error in the logs")
    matches = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", root_log)
    names = {n for n, _ in matches}
    require(names == targets and len(matches) == len(names), f"Audit target mismatch {names ^ targets}")
    for nm, a in matches:
        require(axioms(a) <= ALLOWED, f"{nm} depends on {axioms(a) - ALLOWED}")
    whole = re.search(r"KERNEL-AUDIT modules=(\d+) declarations=(\d+) axioms=#?\[([^\]]*)\]", root_log)
    values = re.search(r"VALUE-DEPS definitions=(\d+)", root_log)
    defs = set(re.findall(r"^VALUE (\S+)", root_log, re.M))
    require(whole and int(whole[1]) == modules - 1 and axioms(whole[3]) == ALLOWED,
            "Module count or global axiom mismatch")
    require(values and len(defs) == int(values[1]) and
            {"PathTSP.Exact.program", "PathTSP.Exact.solveQ", "PathTSP.Exact.tableQ",
             "PathTSP.Exact.run", "PathTSP.Exact.array"} <= defs, "Definition traversal incomplete")
    replay = re.search(r"REPLAY passed modules=(\d+) declarations=(\d+) theorems=(\d+) axioms=#?\[([^\]]*)\]",
                       replay_log)
    copies = re.search(r"identicalCopies=(\d+)", replay_log)
    require(replay and copies and int(replay[1]) == modules and axioms(replay[4]) == ALLOWED,
            "Replay record incomplete")
    require(int(whole[2]) == int(replay[2]) + int(copies[1]), "Declaration count mismatch")
    print(f"Checked {len(matches)} named declarations, including PathTSP.verified")
    print(whole[0])
    print(values[0])
    print(replay[0])


def main():
    modules, targets = source()
    version = run("lake", "env", "lean", "--version")
    require("version 4.19.0," in version, f"Unexpected version {version}")
    print(version.strip(), flush=True)
    run("lake", "build", "PathTSP")
    ax = run("lake", "env", "lean", "PathTSP.lean")
    replay = run("lake", "env", "lean", "--run", "audit/Replay.lean")
    audit(ax, replay, modules, targets)
    print("Build, dependency checks and kernel replay succeeded.")


if __name__ == "__main__":
    main()
