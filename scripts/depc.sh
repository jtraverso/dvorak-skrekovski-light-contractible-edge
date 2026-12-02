#!/bin/bash
# usage: depc.sh <dep_root> Mod/Path.lean ... -- compile dependency modules from the dependency root
# into its own .lake/build (global lock held for the whole batch).
P=/c/lean/dvorak_skrekovski
D=$1; shift
inner=$P/.tmp/depc_inner_$$.sh
echo "export LEAN_PATH=\"\$(cat $P/.tmp/leanpath.txt | tr -d '\r\n')\"" > $inner
echo "cd $D" >> $inner
for f in "$@"; do m=${f%.lean}
  echo "mkdir -p .lake/build/lib/lean/$(dirname $m)" >> $inner
  echo "echo BUILD $m" >> $inner
  echo "/c/Users/jtrav/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean.exe -o .lake/build/lib/lean/$m.olean -i .lake/build/lib/lean/$m.ilean $f || echo FAILED $m" >> $inner
done
bash /c/lean/palomar-helpers/lean_locked.sh $D bash $inner 2>&1 < /dev/null | grep -v jobassign
echo "EXIT ${PIPESTATUS[0]}"
rm -f $inner
