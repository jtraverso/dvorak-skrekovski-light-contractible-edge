#!/bin/bash
# Run the pp.all / axiom check files through the global lock; raw output in .tmp/chk_*.txt
P=/c/lean/dvorak_skrekovski
inner=$P/.tmp/chk_inner_$$.sh
cat > $inner <<EOS
export LEAN_PATH="\$(cat $P/.tmp/leanpath.txt | tr -d '\r\n')"
cd $P
L=/c/Users/jtrav/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean.exe
\$L checks/CheckChallenge.lean > .tmp/chk_challenge.txt 2>&1
\$L checks/CheckSolution.lean > .tmp/chk_solution.txt 2>&1
EOS
bash /c/lean/palomar-helpers/lean_locked.sh $P bash $inner > /dev/null 2>&1 < /dev/null
rm -f $inner
echo CHKDONE > $P/.tmp/chk_done
