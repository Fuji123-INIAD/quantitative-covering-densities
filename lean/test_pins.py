"""Exercise the actual dependency checker against a disposable Git package."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

script = Path(__file__).resolve().with_name("audit.py")
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    dep = root / ".lake/packages/mathlib"
    dep.mkdir(parents=True)

    def git(*args):
        return subprocess.check_output(["git", "-C", str(dep), *args], text=True).strip()

    def check(error=None):
        result = subprocess.run([sys.executable, str(script), "pins"], text=True,
                                cwd=root, capture_output=True)
        if error is None:
            result.check_returncode()
        elif result.returncode != 1 or result.stderr.strip() != error:
            raise SystemExit(f"unexpected dependency check: {result!r}")

    git("init", "-q")
    for d in (root, dep):
        (d / "lean-toolchain").write_text("test\n")
    git("add", "lean-toolchain")
    git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
        "-c", "commit.gpgSign=false", "commit", "-qm", "fixture")
    lock = {"packages": [{"name": "mathlib", "rev": git("rev-parse", "HEAD")}]}
    (root / "lake-manifest.json").write_text(json.dumps(lock))
    check()
    extra = dep / "Extra.lean"
    extra.write_text("-- disposable fixture\n")
    if git("status", "--porcelain", "-uno") or not git("status", "--porcelain", "-uall"):
        raise SystemExit("fixture does not distinguish untracked files")
    check("modified dependency .lake/packages/mathlib")
    extra.unlink()
    check()
    (dep / "lean-toolchain").write_text("changed\n")
    check("modified dependency .lake/packages/mathlib")
    print("PASS clean, untracked rejection, restored clean, tracked rejection")
