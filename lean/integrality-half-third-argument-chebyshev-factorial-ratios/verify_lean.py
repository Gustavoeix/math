VERSION='4.33.1'
MATHLIB='0df444a360eaa60ab8c11dca51a86af692955474'
FILES=['A211417.lean', 'A276100Abstract.lean', 'A276100Full.lean']
from pathlib import Path
import argparse, hashlib, os, re, shutil, subprocess, tempfile

home=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description="Replay this result's Lean sources and audit every reported axiom.")
parser.add_argument("--mathlib", help="Path to the pinned Mathlib checkout; required when importing Mathlib.")
args=parser.parse_args()
lean=shutil.which("lean")
if not lean: parser.error("Lean was not found on PATH.")
ver=subprocess.check_output([lean,"--version"],text=True,cwd=home)
if "version "+VERSION+"," not in ver: parser.error("Expected Lean "+VERSION+"; got "+ver.strip())
mathlib=Path(args.mathlib).resolve() if args.mathlib else None
if mathlib:
    revision=subprocess.check_output(["git","rev-parse","HEAD"],cwd=mathlib,text=True).strip()
    if revision!=MATHLIB: parser.error("Unexpected Mathlib revision: "+revision)
allowed={"propext","Classical.choice","Quot.sound"}
with tempfile.TemporaryDirectory(prefix="arithmos-lean-") as td:
    tmp=Path(td)
    for src in FILES:
        text=(home/src).read_text()
        shutil.copy2(home/src,tmp/src)
        cmd=[lean,"-R",str(tmp),"-o",str((tmp/src).with_suffix(".olean")),str(tmp/src)]
        if re.search(r"^import (Mathlib|A[0-9])",text,re.M):
            if not mathlib: parser.error("Use --mathlib with the pinned checkout in the README.")
            cmd=["lake","env","bash","-c",'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec "$@"',"_",td,*cmd]
        proc=subprocess.run(cmd,cwd=mathlib or home,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(proc.stdout,end="")
        if proc.returncode or re.search(r"sorryAx|native_decide|error:|declaration uses",proc.stdout):
            raise SystemExit("Lean replay failed for "+src)
        axioms=re.findall(r"depends on axioms: \[([^\]]*)\]",proc.stdout)
        if not axioms and "does not depend on any axioms" not in proc.stdout:
            raise SystemExit("No axiom audit output for "+src)
        if any({x.strip() for x in a.split(",")}-allowed for a in axioms):
            raise SystemExit("Unexpected axiom in "+src)
print("Lean source replay and axiom audit passed.")
