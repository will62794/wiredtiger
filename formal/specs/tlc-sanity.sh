#!/bin/bash
# TLC sanity runs for the order-relation specs.  TLC's cfg cannot express
# the pair-set constant `Ord`, so this patches copies into the equivalent
# integer encoding (TsLe == <=, Epoch == 0) in a scratch dir and runs TLC
# random simulation there.  Per formal/README.md, TLC runs are sanity
# checks only and carry no evidentiary weight.
set -e
SPEC_DIR="$(cd "$(dirname "$0")" && pwd)"
WORK="${1:-/tmp/wt-tlc-sanity}"
JAR="${TLA2TOOLS:-/data/tmp/claude-1000/-home-ec2-user-orca-workspaces-wiredtiger-fv/daf92c7c-dc07-4081-8909-7ed0afda93aa/scratchpad/tla2tools.jar}"
TLAPS_TLA="$(ls /home/ec2-user/tlapm-src/_build/default/lib/tlapm/stdlib/TLAPS.tla)"

rm -rf "$WORK" && mkdir -p "$WORK"
cp "$TLAPS_TLA" "$WORK"
for f in ATxn.tla TxnLayer.tla; do
  python3 - "$SPEC_DIR/$f" "$WORK/$f" <<'PYEOF'
import re, sys
s = open(sys.argv[1]).read()

# 1. CONSTANTS block -> integer form
s = re.sub(r"CONSTANTS Key,(?:[^\n]*\n)*?[^\n]*the reserved initial timestamp[^\n]*\n",
           "CONSTANTS Key, Value, Txn, MaxTs\n", s)
s = re.sub(r"CONSTANT NoVal[^\n]*\n", "CONSTANT NoVal\n", s)

# 2. EpochInTs body -> integer form (keep the identifier: BY lists use it)
s = s.replace("ASSUME EpochInTs == Epoch \\in Ts",
              "ASSUME MaxTsIsNat == MaxTs \\in Nat\nASSUME EpochInTs == 0 \\in 0 .. MaxTs")

# 3. drop Ord-related ASSUMEs
s = re.sub(r"ASSUME OrdSubset == Ord \\subseteq Ts \\X Ts\n", "", s)
s = re.sub(r"ASSUME EpochIsLeast == \\A s \\in Ts : TsLe\(Epoch, s\)\n", "", s)
s = re.sub(r"ASSUME OrdIs\w+ == [^\n]*\n", "", s)

# 4. Ts + TsLe -> integer encoding
s = s.replace("TsLe(a, b) == <<a, b>> \\in Ord",
              "Ts == 0 .. MaxTs\nTsLe(a, b) == a <= b")

# 5. drop EpochIsLeast from BY lists
s = re.sub(r"EpochIsLeast, ", "", s)
s = re.sub(r", EpochIsLeast", "", s)

# 6. remaining Epoch values -> 0
s = re.sub(r"\bEpoch\b", "0", s)

# 7. drop OrdIs* from BY lists (they are gone)
s = re.sub(r"OrdIs\w+, ", "", s)
s = re.sub(r", OrdIs\w+", "", s)

open(sys.argv[2], "w").write(s)
PYEOF
done
cat > "$WORK/sanity.cfg" <<'CFG'
CONSTANT
  Key = {k1, k2}
  Value = {v1, v2}
  Txn = {t1, t2, t3}
  MaxTs = 8
  NoVal = NOVAL

SPECIFICATION
  TL

INVARIANT
  TLInv
  UniqueCommits
  VersionsAreCommits
CFG
cd "$WORK"
java -cp "$JAR" tlc2.TLC -simulate num=10000 -depth 150 -config sanity.cfg TxnLayer.tla
