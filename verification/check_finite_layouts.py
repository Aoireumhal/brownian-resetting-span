"""Replay the finite-site certificates distributed with the analytic proofs."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--fine-lower", action="store_true",
                    help="also repeat the optional fine two-site lower-bound scan")
args = parser.parse_args()
archive = Path(__file__).resolve().parents[1] / "paper" / "finite-layout-certificates.zip"
with TemporaryDirectory() as work, ZipFile(archive) as bundle:
    bundle.extractall(work)
    check = Path(work) / "finite-layouts" / "check.py"
    command = [sys.executable, "-B", str(check)]
    if args.fine_lower:
        command.append("--fine-lower")
    subprocess.run(command, cwd=check.parent, check=True)
