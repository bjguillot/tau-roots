import json
import shutil
import subprocess
import tempfile
from pathlib import Path

WORKSPACE = Path(__file__).resolve().parent
SUPPORT_FILES = ["TauSlp.java", "TauEvaluator.java"]


def _compile_and_run(program_path: str) -> dict:
    with tempfile.TemporaryDirectory(prefix="tau_eval_") as tmpdir:
        tmp = Path(tmpdir)
        for fname in SUPPORT_FILES:
            shutil.copy2(WORKSPACE / fname, tmp / fname)
        shutil.copy2(program_path, tmp / "TauCandidateGenerator.java")

        comp = subprocess.run(
            ["javac", "TauSlp.java", "TauCandidateGenerator.java", "TauEvaluator.java"],
            cwd=tmp, capture_output=True, text=True, timeout=30
        )
        if comp.returncode != 0:
            return {"combined_score": 0.0, "passed": 0.0, "error": f"javac failed: {comp.stderr[:400]}"}

        run = subprocess.run(
            ["java", "-Xmx2g", "TauEvaluator"],
            cwd=tmp, capture_output=True, text=True, timeout=45
        )
        if run.returncode != 0:
            return {"combined_score": 0.0, "passed": 0.0, "error": f"java failed: {run.stderr[:400]}"}

        for line in reversed(run.stdout.strip().splitlines()):
            line = line.strip()
            if line.startswith("{") and line.endswith("}"):
                data = json.loads(line)
                return {
                    "combined_score": float(data.get("combined_score", 0.0)),
                    "passed": 1.0 if data.get("passed", False) else 0.0,
                    "geo_ratio": float(data.get("geo_ratio", 0.0)),
                    "max_ratio": float(data.get("max_ratio", 0.0)),
                    "beta_slope": float(data.get("beta_slope", 0.0)),
                    "r_8": float(data.get("r_8", 0)),
                    "r_32": float(data.get("r_32", 0)),
                    "r_128": float(data.get("r_128", 0)),
                    "r_256": float(data.get("r_256", 0)),
                    "r_512": float(data.get("r_512", 0)),
                    "r_1024": float(data.get("r_1024", 0)),
                    "eval_ms": float(data.get("eval_ms", 0)),
                }
        return {"combined_score": 0.0, "passed": 0.0, "error": "No JSON line found"}


def evaluate(program_path: str) -> dict:
    return _compile_and_run(program_path)


if __name__ == "__main__":
    res = evaluate(str(WORKSPACE / "TauCandidateGenerator.java"))
    print(json.dumps(res, indent=2))
