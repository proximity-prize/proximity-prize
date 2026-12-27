import ProximityPrize.SubmissionBinaryLower.IntSum67
import Mathlib.Tactic.Linarith
import ProximityPrize.Benchmark.BinaryTargetLower
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 19000
private theorem oddGap64 (x n:ℤ):x≤n∨n+1≤x:=by omega
/- The residue-one branch uses the bounds from the earlier grade
    together with integer splits on linear forms in the local orders. -/
namespace _IS215_0
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def c:=a (g z1) z1
@[reducible] def e:=a (a (a (a (a (d (a (a (a (a (d (d (a (m 4 v3) v4) (m 1 v5)) (m 1 v6)) (m 6 v7)) (m 5 v10)) (m 4 v12)) v13) (m 3 v14)) (m 4 v16)) (m 3 v19)) (m 4 v23)) (m 2 v25)) v31
@[reducible] def f:=a (a (a (a (d (a (a (a (d (a (d (m 7 v5) (m 2 v6)) (m 12 v7)) (m 6 v10)) (m 8 v12)) (m 2 v13)) (m 10 v14)) (m 8 v15)) (m 6 v19)) (m 8 v23)) (m 4 v25)) (m 2 v31)
@[reducible] def h:=d (d (d (d (a (d (d (d (a (a (d (d (m 4 v2) (m 4 v3)) (m 1 v4)) v5) v6) (m 6 v7)) (m 5 v10)) (m 1 v13)) (m 3 v14)) (m 4 v16)) (m 3 v19)) (m 2 v25)) (m 1 v31)
@[reducible] def i:=a (g (n 2)) z1
@[reducible] def j:=d (d (d (a (d (a (d (d (a (m 2 v1) (m 4 v2)) (m 1 v3)) (m 1 v5)) v6) (m 8 v7)) (m 4 v8)) (m 2 v13)) (m 5 v16)) (m 2 v25)
@[reducible] def k:=a (a (d (a (m 2 v6) (m 2 v7)) (m 1 v16)) (m 4 v23)) (m 2 v27)
@[reducible] def o:=a (d (a (d (a v5 v6) (m 1 v7)) v15) (m 1 v16)) (m 4 v23)
@[reducible] def q:=a (a (d (a (d (d (m 4 v11) (m 2 v12)) (m 4 v14)) v16) (m 2 v18)) (m 2 v20)) v22
@[reducible] def r:=a (a (d (a (a (a (m 2 v1) (m 3 v6)) v7) (m 8 v10)) (m 4 v14)) (m 4 v19)) v22
@[reducible] def t:=d v10 (m 1 v23)
@[reducible] def w:=a (a (d (a (d (a v6 v7) (m 2 v9)) (m 2 v10)) (m 2 v14)) (m 2 v21)) v22
@[reducible] def x:=d (d (a (a (d (m 3 v6) (m 3 v7)) (m 2 v16)) v22) (m 4 v25)) (m 4 v27)
@[reducible] def y:=a (a (d (d (a v7 (m 4 v10)) (m 2 v12)) (m 4 v14)) (m 2 v20)) v22
@[reducible] def z:=d (a (a (d (d v5 (m 1 v6)) (m 2 v10)) v12) (m 2 v14)) (m 1 v20)
@[reducible] def D:=a (a (d (a (a v6 (m 3 v7)) (m 4 v10)) (m 4 v14)) (m 2 v16)) v22
@[reducible] def E:=a (d (a (d (a (m 2 v4) v6) (m 1 v7)) v15) (m 1 v16)) (m 4 v23)
@[reducible] def G:=a (d (a (d (a v3 (m 2 v4)) (m 1 v7)) v15) (m 1 v16)) (m 4 v23)
@[reducible] def H:=a (d (a (d (m 2 v3) (m 1 v5)) (m 4 v10)) (m 2 v14)) (m 2 v19)
@[reducible] def I:=a (a (a (a (d (a (d (a (a (a (d (a (d (d v4 (m 1 v5)) (m 1 v6)) (m 2 v7)) (m 3 v10)) (m 8 v11)) (m 4 v12)) v13) (m 3 v14)) (m 6 v16)) (m 4 v18)) (m 3 v19)) (m 4 v23)) (m 2 v25)) v31
@[reducible] def J:=a (a (a (d (a (a (a (a (a (d (a (d (m 7 v5) (m 2 v6)) (m 12 v7)) (m 6 v10)) (m 16 v12)) (m 2 v13)) (m 10 v14)) (m 8 v16)) (m 6 v19)) (m 8 v20)) (m 8 v23)) (m 4 v25)) (m 2 v31)
@[reducible] def M:=a (d (a (a (d v4 (m 1 v10)) v12) v14) (m 1 v20)) (m 2 v23)
@[reducible] def N:=a (a (a (a (d (a (a (a (a (a (d (d (m 6 v3) (m 1 v4)) (m 1 v5)) (m 10 v7)) (m 10 v10)) (m 2 v11)) (m 6 v12)) (m 2 v13)) (m 6 v14)) (m 7 v16)) (m 6 v19)) (m 6 v23)) (m 3 v25)
@[reducible] def V:=d (d (a (d (d (d (d (d (a (d (a (d (m 8 v2) (m 7 v5)) (m 2 v6)) (m 12 v7)) (m 6 v10)) (m 8 v12)) (m 2 v13)) (m 10 v14)) (m 8 v16)) (m 6 v19)) (m 8 v20)) (m 4 v25)) (m 2 v31)
@[reducible] def W:=a (a (a (a (d (a (a (a (d (a (d (d (m 5 v3) (m 1 v5)) (m 1 v6)) (m 8 v7)) (m 4 v8)) (m 8 v10)) (m 4 v12)) (m 2 v13)) (m 4 v14)) (m 5 v16)) (m 4 v19)) (m 4 v23)) (m 2 v25)
@[reducible] def c0:=a (d (a (a (d v4 (m 1 v5)) v6) v10) (m 1 v14)) (m 2 v23)
@[reducible] def c1:=a (a (a (a (d (a (a (a (a (d (a (d (a v4 (m 3 v5)) (m 1 v6)) (m 6 v7)) (m 3 v10)) (m 4 v12)) v13) (m 5 v14)) (m 4 v16)) (m 1 v17)) (m 3 v19)) (m 4 v23)) (m 2 v25)) v31
@[reducible] def c2:=a (a (a (a (a (d (a (a (a (a (a (m 11 v6) (m 21 v7)) (m 20 v10)) (m 4 v11)) (m 12 v12)) (m 4 v13)) (m 12 v14)) (m 14 v16)) (m 12 v19)) v22) (m 12 v23)) (m 8 v25)
@[reducible] def c3:=a (d v14 (m 3 v23)) v25
@[reducible] def c4:=a (a (a (a (a (d (a (a (d (a (a (m 8 v10) v12) (m 2 v13)) (m 4 v14)) (m 12 v15)) (m 8 v16)) (m 2 v17)) (m 6 v19)) (m 7 v20)) (m 8 v23)) (m 4 v25)) (m 2 v31)
@[reducible] def c5:=d (d (d (d (a (d (a (d (d (d (a (m 3 v1) (m 8 v2)) (m 2 v3)) (m 2 v4)) (m 1 v5)) (m 2 v6)) (m 12 v7)) (m 2 v10)) (m 2 v13)) (m 8 v16)) (m 4 v25)) (m 2 v31)
@[reducible] def c6:=a (a (a (a (a (d (a (a (a (d (d (a (m 4 v3) v4) (m 1 v5)) (m 1 v6)) (m 6 v7)) (m 5 v10)) v13) (m 3 v14)) (m 3 v19)) (m 4 v20)) (m 4 v23)) (m 2 v25)) v31
@[reducible] def c7:=d (d (d (d (a (a (d (a (d (d (a (m 4 v1) (m 10 v2)) (m 1 v3)) (m 4 v4)) v6) (m 25 v7)) (m 8 v8)) (m 2 v10)) (m 1 v12)) (m 2 v13)) (m 12 v16)) (m 4 v25)
@[reducible] def c8:=a (a (d (a v7 (m 4 v10)) (m 4 v14)) v22) (m 8 v23)
@[reducible] def c9:=a (a (a (d (a (d (a (a (a (d (d (m 8 v0) (m 3 v1)) (m 8 v2)) (m 2 v3)) (m 2 v4)) v5) (m 2 v6)) (m 28 v7)) (m 2 v10)) (m 2 v13)) (m 4 v25)) (m 2 v31)
@[reducible] def ca:=d (d (d (a (d (d (d (d (d (a (a (m 6 v2) v4) v5) (m 6 v6)) (m 10 v7)) (m 10 v10)) (m 2 v11)) (m 2 v13)) (m 6 v14)) (m 7 v16)) (m 6 v19)) (m 3 v25)
@[reducible] def cb:=d (d (d (a (d (d (a (d (a (a (d (m 4 v2) (m 5 v3)) v5) v6) (m 8 v7)) (m 4 v8)) (m 8 v10)) (m 2 v13)) (m 4 v14)) (m 5 v16)) (m 4 v19)) (m 2 v25)
@[reducible] def cc:=a (d (d (a (d (d (d (d (d (d (m 5 v4) (m 1 v5)) (m 3 v6)) (m 2 v7)) (m 5 v10)) (m 4 v11)) (m 1 v13)) (m 3 v14)) (m 2 v16)) (m 3 v19)) (m 3 v31)
@[reducible] def cd:=a (n 2) z1
@[reducible] def ce:=a (a (a (a (a (d (a (a (a (a (m 5 v6) (m 12 v7)) (m 8 v10)) v12) (m 2 v13)) (m 4 v14)) (m 6 v19)) (m 7 v20)) (m 8 v23)) (m 4 v25)) (m 2 v31)
@[reducible] def cf:=d (d (d (a (d (d (d (d (d (a (m 6 v2) v5) (m 6 v6)) (m 10 v7)) (m 10 v10)) (m 2 v11)) (m 2 v13)) (m 6 v14)) (m 7 v16)) (m 6 v19)) (m 4 v25)
@[reducible] def cg:=d (d v6 (m 1 v7)) (m 1 v22)
@[reducible] def ch:=d (d (a (m 2 v10) v20) (m 2 v23)) (m 1 v25)
@[reducible] def ci:=a (a (a (d (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) (m 1 v4)) (m 2 v5)) (m 24 v7)) (m 2 v10)) (m 2 v11)) (m 2 v13)) (m 3 v25)
@[reducible] def cj:=d (d (d (d (a (d (d (a (a (m 3 v1) (m 6 v2)) v4) (m 2 v5)) (m 10 v7)) (m 2 v10)) (m 2 v11)) (m 2 v13)) (m 7 v16)) (m 3 v25)
@[reducible] def ck:=d (d (a (d v0 (m 2 v4)) (m 2 v6)) (m 2 v25)) (m 2 v27)
@[reducible] def cl:=d (a (a (d (a (a (d (a (d v3 (m 1 v4)) (m 2 v7)) (m 4 v8)) (m 3 v10)) v13) (m 1 v14)) v16) v19) (m 1 v31)
@[reducible] def cm:=d (a (m 4 v15) (m 4 v16)) (m 1 v17)
@[reducible] def cn:=d (a (d (a (a (a (d (m 2 v5) (m 4 v11)) (m 2 v12)) (m 4 v14)) (m 2 v15)) (m 1 v16)) (m 2 v18)) (m 2 v20)
@[reducible] def co:=d (a (d (a (a (d (a (m 4 v4) (m 2 v7)) (m 4 v11)) (m 2 v12)) (m 4 v14)) (m 1 v16)) (m 2 v18)) (m 2 v20)
@[reducible] def cp:=a (a (d (m 4 v4) (m 1 v6)) v7) v22
@[reducible] def cq:=d (a (a (d (a (a (a v13 (m 2 v14)) (m 2 v16)) (m 3 v19)) (m 5 v21)) (m 2 v22)) (m 15 v25)) (m 3 v31)
@[reducible] def cr:=d v1 (m 2 v23)
@[reducible] def cs:=d v2 (m 3 v23)
@[reducible] def ct:=a (d v1 (m 1 v18)) (m 2 v19)
@[reducible] def cu:=d (d (d v0 (m 2 v3)) (m 4 v23)) (m 2 v27)
@[reducible] def cv:=d (a (a (d (d (d (m 2 v5) (m 2 v6)) (m 2 v7)) (m 4 v10)) v16) (m 2 v22)) (m 4 v25)
@[reducible] def cw:=d (a (d (d (a (m 4 v1) (m 2 v16)) (m 1 v17)) (m 4 v18)) (m 8 v19)) (m 4 v20)
@[reducible] def cx:=d v16 (m 4 v23)
@[reducible] def cy:=a (d (d (a (a (m 2 v6) (m 2 v7)) (m 4 v10)) (m 4 v11)) (m 1 v16)) (m 2 v18)
@[reducible] def cz:=d v19 (m 1 v21)
@[reducible] def cA:=a (a (d (d (a (a v6 v7) (m 4 v10)) (m 2 v12)) (m 4 v14)) (m 2 v20)) v22
@[reducible] def cB:=d (a (a (d (a (a v6 v7) (m 2 v10)) (m 2 v14)) v22) (m 4 v23)) (m 2 v25)
@[reducible] def cC:=a (d (a (a (d (m 4 v11) (m 4 v14)) (m 2 v15)) v16) (m 2 v18)) (m 4 v25)
@[reducible] def cD:=a (g (n 3)) z1
@[reducible] def cE:=a (d (d (a (a v6 (m 3 v7)) (m 4 v10)) (m 1 v16)) (m 1 v22)) (m 4 v25)
@[reducible] def cF:=a (a v13 v19) v27
@[reducible] def cG:=d (a (m 2 v5) (m 4 v14)) (m 3 v16)
@[reducible] def cH:=a (d (a (d (a v1 (m 2 v3)) (m 1 v5)) (m 4 v10)) (m 2 v14)) (m 2 v19)
@[reducible] def cI:=a (d (a (a (d v1 (m 1 v5)) (m 2 v6)) (m 4 v10)) (m 2 v14)) (m 2 v19)
@[reducible] def cJ:=a (d (d (a (d v12 (m 3 v19)) (m 3 v21)) (m 15 v22)) (m 65 v25)) v31
@[reducible] def cK:=d (a (a (d (a (m 4 v2) (m 6 v20)) (m 12 v23)) v25) v27) (m 1 v31)
@[reducible] def cL:=d (a (a (d (a v2 v19) (m 1 v21)) (m 4 v22)) (m 16 v25)) (m 2 v31)
@[reducible] def cM:=d (a (a (d (m 2 v19) (m 1 v21)) (m 6 v22)) (m 25 v25)) (m 2 v31)
@[reducible] def cN:=d (a (d (d (a v6 (m 2 v10)) (m 1 v12)) (m 2 v14)) v20) (m 2 v25)
@[reducible] def cO:=a (a (a (a (d v5 (m 1 v16)) (m 3 v19)) (m 4 v20)) (m 2 v25)) v31
@[reducible] def cP:=a (d (d (a (d v3 (m 1 v5)) (m 2 v10)) (m 1 v12)) (m 2 v14)) v20
@[reducible] def cQ:=a (a (d (a (d v7 (m 2 v9)) (m 2 v10)) (m 2 v14)) (m 2 v21)) v22
@[reducible] def cR:=d (a (d (d (m 8 v1) (m 1 v17)) (m 8 v18)) (m 16 v19)) (m 8 v20)
@[reducible] def cS:=d (a (a (a (a v1 v5) (m 2 v12)) (m 2 v14)) (m 2 v19)) (m 2 v20)
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 164 (b 82 (b 41 (b 20 (b 10 (b 5 (b 2 (b 1 (l (L z0 v7)) (l (L z0 v8))) (b 3 (l (L z0 (a (g v7) v15))) (b 4 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11)))))) (b 7 (b 6 (l (L z0 (d v3 v6))) (l (L z0 v6))) (b 8 (l (L z0 (d z1 v6))) (b 9 (l (L z0 v16)) (l (L z0 (d (a v0 (m 2 v7)) v16))))))) (b 15 (b 12 (b 11 (l (L z0 (a (m (-2) v4) v5))) (l (L z0 (d (a z1 (m 2 v4)) v5)))) (b 13 (l (L z0 v22)) (b 14 (l (L z0 (d z1 v22))) (l (L z0 v23))))) (b 17 (b 16 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22))) (l (L z0 v24))) (b 18 (l (L z0 v9)) (b 19 (l (L z0 (a (g v4) v25))) (l (L z0 (a v4 v25)))))))) (b 30 (b 25 (b 22 (b 21 (l (A (L z0 (a (d (a v7 v10) v14) v25)) (L z0 (a (d (d (a (a (d (a (n 2) (m 2 v3)) (m 2 v5)) (m 2 v7)) (m 4 v10)) v16) (m 2 v22)) (m 4 v25))))) (l (L z0 (a (a z1 (m 4 v12)) v17)))) (b 23 (l (A (L z0 (d (a (a v3 (m 3 v7)) (m 2 v16)) v17)) (L z0 (d (a (d (m 4 v7) v15) (m 4 v16)) v17)))) (b 24 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))) (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23)))))))) (b 27 (b 26 (l (A (L z0 (a (d (a (d (a v3 v4) v5) v10) v14) (m 2 v23))) (L z0 (a (d (d (a (a (d (a (a (n 2) (m 2 v3)) (m 4 v4)) (m 2 v5)) (m 2 v7)) (m 4 v10)) (m 2 v15)) v16) (m 8 v23))))) (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v23)))))) (b 28 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (b 29 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))))))) (b 35 (b 32 (b 31 (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21)))) (b 33 (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21)))) (b 34 (l (L z0 (a z1 v13))) (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v25))))))) (b 38 (b 36 (l (L z0 (d z1 v27))) (b 37 (l (L z0 (d z1 v28))) (l (A (L z0 cF) (L z0 (a (d (a v13 v19) v21) v28)))))) (b 39 (l (A (L z0 (d (a (g v18) (m 2 v25)) v27)) (L z0 (a (d (a (g (n 2)) v18) (m 2 v25)) v27)))) (b 40 (l (L z0 (a (a (d (a (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) v4) (m 2 v5)) (m 24 v7)) (m 3 v25)) (m 2 v10)) (m 2 v11)) (m 2 v13)))) (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v25)) (m 2 v10)) v12) (m 2 v13)))))))))) (b 61 (b 51 (b 46 (b 43 (b 42 (l (L z0 (d z1 v7))) (l (L z0 v31))) (b 44 (l (A (L z0 cG) (B (L z0 (d (d (d (d (a v5 (m 2 v14)) v16) v7) v3) (m 2 v10))) (L z0 (a (a (a (a (d (g v5) (m 2 v14)) v16) v7) v3) (m 2 v10)))))) (b 45 (l (L z0 (d v27 z1))) (l (L z0 (a (a (d (a (d (a (a (d (d (m 5 v0) (m 2 v1)) (m 4 v2)) v3) v5) v6) (m 18 v7)) (m 4 v8)) (m 2 v25)) (m 2 v13))))))) (b 48 (b 47 (l (A (L z0 (g v15)) (A (B (L z0 (g v23)) (L z0 (d (m 2 v4) v5))) (B (L z0 (a (g z1) v23)) (L z0 (a (d (g z1) (m 2 v4)) v5)))))) (l (A (L z0 (a (a (d (a (d (g (n 4)) v0) (m 2 v4)) (m 2 v6)) (m 2 v25)) (m 2 v27))) (L z0 ck)))) (b 49 (l (A (L z0 (a (a (a (d (g (n 4)) v0) (m 2 v3)) (m 4 v23)) (m 2 v27))) (L z0 cu))) (b 50 (l (T (a (a (d (a (a (d (a (a (a (d (d (m 8 v0) (m 3 v1)) (m 8 v2)) (m 2 v3)) (m 2 v4)) (m 1 v5)) (m 2 v6)) (m 28 v7)) (m 4 v25)) (m 2 v10)) (m 2 v13)) (m 2 v31)) z0)) (l (A (L v1 z1) (L (a z1 z1) v1))))))) (b 56 (b 53 (b 52 (l (A (L v7 z0) (L (a z0 z1) v7))) (l (A (L v4 (g z1)) (L c v4)))) (b 54 (l (A (L cp z0) (L (a z0 z1) cp))) (b 55 (l (A (L (a (m 2 v5) v22) z1) (L (a z1 z1) (a (m 2 v5) v22)))) (l (A (L (d v5 (m 2 v25)) (g z1)) (L c (d v5 (m 2 v25)))))))) (b 58 (b 57 (l (A (L (d cg (m 4 v25)) z0) (L (a z0 z1) (d cg (m 4 v25))))) (l (A (L (d (a (d (a (d v5 (m 1 v6)) v9) (m 1 v10)) v14) (m 1 v21)) (g z1)) (L c (d (a (d (a (d v5 (m 1 v6)) v9) (m 1 v10)) v14) (m 1 v21)))))) (b 59 (l (A (L w z0) (L (a z0 z1) w))) (b 60 (l (A (L v2 z0) (L (a z0 z1) v2))) (l (A (L (d (d (a (m 2 v16) v22) (m 4 v25)) (m 4 v27)) (g (n 2))) (L i (d (d (a (m 2 v16) v22) (m 4 v25)) (m 4 v27)))))))))) (b 71 (b 66 (b 63 (b 62 (l (A (L v1 z0) (L (a z0 z1) v1))) (l (A (L H z0) (L (a z0 z1) H)))) (b 64 (l (A (L x z1) (L (a z1 z1) x))) (b 65 (l (A (L h z1) (L (a z1 z1) h))) (l (A (L (a (a (d (m 8 v10) (m 4 v14)) (m 4 v19)) v22) (g (n 4))) (L (a (g (n 4)) z1) (a (a (d (m 8 v10) (m 4 v14)) (m 4 v19)) v22))))))) (b 68 (b 67 (l (A (L (a (a (d (a (m 2 v1) (m 8 v10)) (m 4 v14)) (m 4 v19)) v22) (g (n 4))) (L (a (g (n 4)) z1) (a (a (d (a (m 2 v1) (m 8 v10)) (m 4 v14)) (m 4 v19)) v22)))) (l (A (L (a v10 v21) z0) (L (a z0 z1) (a v10 v21))))) (b 69 (l (A (L (d (a v13 v21) (m 4 v31)) (g (n 2))) (L i (d (a v13 v21) (m 4 v31))))) (b 70 (l (A (L (d (m 5 v2) (m 12 v31)) (n 4)) (L (a (n 4) z1) (d (m 5 v2) (m 12 v31))))) (l (A (L (a (d (d (a v17 (m 2 v22)) (m 8 v25)) (m 14 v27)) (m 14 v31)) (g (n 9))) (L (a (g (n 9)) z1) (a (d (d (a v17 (m 2 v22)) (m 8 v25)) (m 14 v27)) (m 14 v31))))))))) (b 76 (b 73 (b 72 (l (A (L (d (d (m 5 v2) (m 11 v25)) (m 12 v31)) (n 4)) (L (a (n 4) z1) (d (d (m 5 v2) (m 11 v25)) (m 12 v31))))) (l (A (L (d v19 (m 2 v21)) z0) (L (a z0 z1) (d v19 (m 2 v21)))))) (b 74 (l (A (L (d (d (a v13 v21) (m 4 v25)) (m 4 v31)) (g z1)) (L c (d (d (a v13 v21) (m 4 v25)) (m 4 v31))))) (b 75 (l (A (L v0 z1) (L (a z1 z1) v0))) (l (A (L v12 (g z1)) (L c v12)))))) (b 79 (b 77 (l (A (L cb (g z1)) (L c cb))) (b 78 (l (A (L j z0) (L (a z0 z1) j))) (l (A (L v3 z1) (L (a z1 z1) v3))))) (b 80 (l (A (L v13 (g z1)) (L c v13))) (b 81 (l (A (L v8 z0) (L (a z0 z1) v8))) (l (A (L v23 z0) (L (a z0 z1) v23)))))))))) (b 123 (b 102 (b 92 (b 87 (b 84 (b 83 (l (A (L v9 z0) (L (a z0 z1) v9))) (l (A (L v31 z0) (L (a z0 z1) v31)))) (b 85 (l (A (L (a v4 v25) z0) (L (a z0 z1) (a v4 v25)))) (b 86 (l (A (L h z0) (L (a z0 z1) h))) (l (A (L j (g z1)) (L c j)))))) (b 89 (b 88 (l (A (L v5 (g z1)) (L c v5))) (l (A (L (d v25 (m 1 v31)) (g z1)) (L c (d v25 (m 1 v31)))))) (b 90 (l (A (L v3 z0) (L (a z0 z1) v3))) (b 91 (l (A (L v1 (g z1)) (L c v1))) (l (A (L (a v10 v21) (g z1)) (L c (a v10 v21)))))))) (b 97 (b 94 (b 93 (l (A (L (a (d (a v12 v14) (m 1 v20)) (m 2 v21)) z0) (L (a z0 z1) (a (d (a v12 v14) (m 1 v20)) (m 2 v21))))) (l (A (L (a (a (d v12 (m 1 v20)) (m 2 v21)) (m 2 v25)) (g z1)) (L c (a (a (d v12 (m 1 v20)) (m 2 v21)) (m 2 v25)))))) (b 95 (l (A (L (a (a (d (d (m 4 v3) (m 1 v17)) (m 4 v20)) (m 8 v21)) (m 8 v25)) z0) (L (a z0 z1) (a (a (d (d (m 4 v3) (m 1 v17)) (m 4 v20)) (m 8 v21)) (m 8 v25))))) (b 96 (l (A (L (d (a v13 v21) (m 3 v31)) (g z1)) (L c (d (a v13 v21) (m 3 v31))))) (l (A (L z (g z1)) (L c z)))))) (b 99 (b 98 (l (A (L (d (a (a v6 (m 3 v7)) (m 2 v16)) (m 1 v17)) z0) (L (a z0 z1) (d (a (a v6 (m 3 v7)) (m 2 v16)) (m 1 v17))))) (l (A (L (d v27 (m 1 v31)) z1) (L (a z1 z1) (d v27 (m 1 v31)))))) (b 100 (l (A (L v6 z0) (L (a z0 z1) v6))) (b 101 (l (A (L v1 (g (n 3))) (L cD v1))) (l (A (L k (n 3)) (L (a (n 3) z1) k)))))))) (b 112 (b 107 (b 104 (b 103 (l (A (L (d (a (m 3 v7) (m 2 v16)) (m 1 v17)) (g z1)) (L c (d (a (m 3 v7) (m 2 v16)) (m 1 v17))))) (l (A (L (d cx (m 2 v27)) (g (n 3))) (L cD (d cx (m 2 v27)))))) (b 105 (l (A (L (d (d v12 (m 1 v25)) (m 2 v31)) (g z1)) (L c (d (d v12 (m 1 v25)) (m 2 v31))))) (b 106 (l (A (L v16 z0) (L (a z0 z1) v16))) (l (A (L (d v0 (m 2 v31)) z0) (L (a z0 z1) (d v0 (m 2 v31)))))))) (b 109 (b 108 (l (A (L (d v16 (m 2 v31)) z0) (L (a z0 z1) (d v16 (m 2 v31))))) (l (A (L v25 z0) (L (a z0 z1) v25)))) (b 110 (l (A (L E z0) (L (a z0 z1) E))) (b 111 (l (A (L v11 z0) (L (a z0 z1) v11))) (l (A (L cy (g z1)) (L c cy))))))) (b 117 (b 114 (b 113 (l (A (L c9 (g (n 2))) (L i c9))) (l (A (L ci z0) (L (a z0 z1) ci)))) (b 115 (l (A (L v28 z0) (L (a z0 z1) v28))) (b 116 (l (A (L v11 (g z1)) (L c v11))) (l (A (L (d v3 (m 1 v6)) z0) (L (a z0 z1) (d v3 (m 1 v6)))))))) (b 120 (b 118 (l (A (L (d v4 (m 1 v25)) (g z1)) (L c (d v4 (m 1 v25))))) (b 119 (l (A (L (a (a v2 v12) v23) (g z1)) (L c (a (a v2 v12) v23)))) (l (A (L (d (a v13 v19) (m 1 v21)) (g z1)) (L c (d (a v13 v19) (m 1 v21))))))) (b 121 (l (A (L (d (a v0 (m 2 v7)) (m 1 v16)) z0) (L (a z0 z1) (d (a v0 (m 2 v7)) (m 1 v16))))) (b 122 (l (A (L (a (m 4 v12) v17) (g z1)) (L c (a (m 4 v12) v17)))) (l (A (L (d (a (d (m 4 v7) (m 1 v15)) (m 4 v16)) (m 1 v17)) z0) (L (a z0 z1) (d (a (d (m 4 v7) (m 1 v15)) (m 4 v16)) (m 1 v17))))))))))) (b 143 (b 133 (b 128 (b 125 (b 124 (l (A (L cH (g z1)) (L c cH))) (l (A (L v25 z1) (L (a z1 z1) v25)))) (b 126 (l (A (L v2 (n 3)) (L (a (n 3) z1) v2))) (b 127 (l (A (L (d v0 (m 8 v25)) (g (n 7))) (L (a (g (n 7)) z1) (d v0 (m 8 v25))))) (l (A (L (d (a v10 v19) (m 1 v21)) (g (n 6))) (L (a (g (n 6)) z1) (d (a v10 v19) (m 1 v21)))))))) (b 130 (b 129 (l (A (L v2 (n 4)) (L (a (n 4) z1) v2))) (l (A (L e (g (n 2))) (L i e)))) (b 131 (l (A (L cP z0) (L (a z0 z1) cP))) (b 132 (l (A (L (a (a v13 v20) v27) z0) (L (a z0 z1) (a (a v13 v20) v27)))) (l (A (L v4 z0) (L (a z0 z1) v4))))))) (b 138 (b 135 (b 134 (l (A (L (d v19 (m 1 v20)) z0) (L (a z0 z1) (d v19 (m 1 v20))))) (l (A (L (d v0 (m 1 v16)) z0) (L (a z0 z1) (d v0 (m 1 v16)))))) (b 136 (l (A (L (d (m 4 v16) (m 1 v17)) z0) (L (a z0 z1) (d (m 4 v16) (m 1 v17))))) (b 137 (l (A (L t z0) (L (a z0 z1) t))) (l (A (L v18 (g (n 2))) (L i v18)))))) (b 140 (b 139 (l (A (L (d t (m 1 v27)) (g (n 2))) (L i (d t (m 1 v27))))) (l (A (L c0 z0) (L (a z0 z1) c0)))) (b 141 (l (A (L cr (n 3)) (L (a (n 3) z1) cr))) (b 142 (l (A (L cs (n 4)) (L (a (n 4) z1) cs))) (l (A (L v3 (n 3)) (L (a (n 3) z1) v3)))))))) (b 153 (b 148 (b 145 (b 144 (l (A (L v5 z0) (L (a z0 z1) v5))) (l (A (L (d (a v25 v27) (m 2 v31)) z0) (L (a z0 z1) (d (a v25 v27) (m 2 v31)))))) (b 146 (l (A (L cu (g (n 5))) (L (a (g (n 5)) z1) cu))) (b 147 (l (A (L c5 z1) (L (a z1 z1) c5))) (l (A (L v12 (g (n 4))) (L (a (g (n 4)) z1) v12)))))) (b 150 (b 149 (l (A (L (d (a (d (a v2 (m 2 v22)) (m 2 v23)) (m 6 v25)) (m 1 v31)) (n 6)) (L (a (n 6) z1) (d (a (d (a v2 (m 2 v22)) (m 2 v23)) (m 6 v25)) (m 1 v31))))) (l (A (L v12 (g (n 3))) (L cD v12)))) (b 151 (l (A (L e (g z1)) (L c e))) (b 152 (l (A (L (a (d (m 3 v0) (m 11 v16)) (m 2 v17)) (g z1)) (L c (a (d (m 3 v0) (m 11 v16)) (m 2 v17))))) (l (A (L M z0) (L (a z0 z1) M))))))) (b 158 (b 155 (b 154 (l (A (L M (g z1)) (L c M))) (l (A (L v15 z0) (L (a z0 z1) v15)))) (b 156 (l (A (L (a (d (a (d (a v3 v4) (m 1 v5)) v10) (m 1 v14)) (m 2 v23)) z0) (L (a z0 z1) (a (d (a (d (a v3 v4) (m 1 v5)) v10) (m 1 v14)) (m 2 v23))))) (b 157 (l (A (L cs z0) (L (a z0 z1) cs))) (l (A (L t (g z1)) (L c t)))))) (b 161 (b 159 (l (A (L v13 (g (n 2))) (L i v13))) (b 160 (l (A (L cx (n 2)) (L cd cx))) (l (A (L (a (d (a v1 (m 2 v19)) (m 2 v23)) (m 3 v25)) (g (n 2))) (L i (a (d (a v1 (m 2 v19)) (m 2 v23)) (m 3 v25))))))) (b 162 (l (A (L cK (n 2)) (L cd cK))) (b 163 (l (A (L cG z0) (L (a z0 z1) cG))) (l (A (L (d (a (d (d (m 2 v10) (m 1 v12)) (m 2 v14)) v20) (m 2 v25)) (g (n 2))) (L i (d (a (d (d (m 2 v10) (m 1 v12)) (m 2 v14)) v20) (m 2 v25))))))))))))) (b 246 (b 205 (b 184 (b 174 (b 169 (b 166 (b 165 (l (A (L (d (a v23 (m 5 v25)) (m 1 v31)) z0) (L (a z0 z1) (d (a v23 (m 5 v25)) (m 1 v31))))) (l (A (L (a (a v15 v22) (m 4 v25)) z1) (L (a z1 z1) (a (a v15 v22) (m 4 v25)))))) (b 167 (l (A (L k (n 4)) (L (a (n 4) z1) k))) (b 168 (l (A (L (d (a (d v2 (m 2 v23)) (m 6 v25)) (m 1 v31)) z1) (L (a z1 z1) (d (a (d v2 (m 2 v23)) (m 6 v25)) (m 1 v31))))) (l (A (L (a v7 v22) z0) (L (a z0 z1) (a v7 v22))))))) (b 171 (b 170 (l (A (L (d (a v12 (m 4 v23)) (m 1 v25)) (g (n 3))) (L cD (d (a v12 (m 4 v23)) (m 1 v25))))) (l (A (L (d cx (m 2 v25)) z0) (L (a z0 z1) (d cx (m 2 v25)))))) (b 172 (l (A (L (a (d v17 (m 16 v23)) (m 4 v25)) (n 6)) (L (a (n 6) z1) (a (d v17 (m 16 v23)) (m 4 v25))))) (b 173 (l (A (L (d (d v0 (m 4 v23)) (m 10 v25)) (g (n 2))) (L i (d (d v0 (m 4 v23)) (m 10 v25))))) (l (A (L (d (m 28 v25) (m 1 v31)) z0) (L (a z0 z1) (d (m 28 v25) (m 1 v31))))))))) (b 179 (b 176 (b 175 (l (A (L v19 (g z1)) (L c v19))) (l (A (L v19 (g (n 2))) (L i v19)))) (b 177 (l (A (L v18 z1) (L (a z1 z1) v18))) (b 178 (l (A (L v19 z0) (L (a z0 z1) v19))) (l (A (L G z1) (L (a z1 z1) G)))))) (b 181 (b 180 (l (A (L E (n 2)) (L cd E))) (l (A (L o (n 2)) (L cd o)))) (b 182 (l (A (L (d (a (d v10 (m 1 v14)) v21) (m 2 v25)) (g z1)) (L c (d (a (d v10 (m 1 v14)) v21) (m 2 v25))))) (b 183 (l (A (L (a (a (m 4 v4) v7) v22) z1) (L (a z1 z1) (a (a (m 4 v4) v7) v22)))) (l (A (L cQ (g z1)) (L c cQ)))))))) (b 194 (b 189 (b 186 (b 185 (l (A (L y (g z1)) (L c y))) (l (A (L (d cg (m 4 v25)) (g z1)) (L c (d cg (m 4 v25)))))) (b 187 (l (A (L (a v22 (m 4 v25)) z0) (L (a z0 z1) (a v22 (m 4 v25))))) (b 188 (l (A (L (a v7 (m 4 v25)) z0) (L (a z0 z1) (a v7 (m 4 v25))))) (l (A (L y (g (n 2))) (L i y)))))) (b 191 (b 190 (l (A (L cA (g z1)) (L c cA))) (l (A (L z z0) (L (a z0 z1) z)))) (b 192 (l (A (L r (g z1)) (L c r))) (b 193 (l (A (L cp (g z1)) (L c cp))) (l (A (L v27 z0) (L (a z0 z1) v27))))))) (b 199 (b 196 (b 195 (l (A (L v13 z0) (L (a z0 z1) v13))) (l (A (L v10 z0) (L (a z0 z1) v10)))) (b 197 (l (A (L v14 z0) (L (a z0 z1) v14))) (b 198 (l (A (L (d (d v23 (m 2 v25)) (m 2 v31)) (g z1)) (L c (d (d v23 (m 2 v25)) (m 2 v31))))) (l (A (L (a v22 (m 4 v25)) z1) (L (a z1 z1) (a v22 (m 4 v25)))))))) (b 202 (b 200 (l (A (L (a (a (m 2 v5) v7) v22) z1) (L (a z1 z1) (a (a (m 2 v5) v7) v22)))) (b 201 (l (A (L (d (d v21 (m 2 v23)) (m 1 v25)) (g z1)) (L c (d (d v21 (m 2 v23)) (m 1 v25))))) (l (A (L (d (a (d (d v5 (m 2 v6)) (m 2 v10)) (m 2 v14)) (m 4 v23)) z0) (L (a z0 z1) (d (a (d (d v5 (m 2 v6)) (m 2 v10)) (m 2 v14)) (m 4 v23))))))) (b 203 (l (A (L (d v14 (m 3 v31)) z1) (L (a z1 z1) (d v14 (m 3 v31))))) (b 204 (l (A (L (d v16 (m 4 v31)) z0) (L (a z0 z1) (d v16 (m 4 v31))))) (l (A (L (d v27 (m 2 v31)) z1) (L (a z1 z1) (d v27 (m 2 v31))))))))))) (b 225 (b 215 (b 210 (b 207 (b 206 (l (A (L (d (a (a (a cz v22) (m 7 v25)) v27) (m 1 v31)) z1) (L (a z1 z1) (d (a (a (a cz v22) (m 7 v25)) v27) (m 1 v31))))) (l (A (L (d (a (a v16 (m 2 v22)) (m 4 v25)) (m 2 v27)) z1) (L (a z1 z1) (d (a (a v16 (m 2 v22)) (m 4 v25)) (m 2 v27)))))) (b 208 (l (A (L cL (n 4)) (L (a (n 4) z1) cL))) (b 209 (l (A (L (a (a (d (d (m 3 v7) (m 2 v16)) (m 1 v22)) (m 4 v25)) (m 4 v27)) z1) (L (a z1 z1) (a (a (d (d (m 3 v7) (m 2 v16)) (m 1 v22)) (m 4 v25)) (m 4 v27))))) (l (A (L x (n 2)) (L cd x)))))) (b 212 (b 211 (l (A (L (a (a (a cz (m 2 v22)) (m 9 v25)) v31) (n 2)) (L cd (a (a (a cz (m 2 v22)) (m 9 v25)) v31)))) (l (A (L cM (n 5)) (L (a (n 5) z1) cM)))) (b 213 (l (A (L cJ (g (n 16))) (L (a (g (n 16)) z1) cJ))) (b 214 (l (A (L w (g z1)) (L c w))) (l (A (L ck z1) (L (a z1 z1) ck))))))) (b 220 (b 217 (b 216 (l (A (L c7 (g z1)) (L c c7))) (l (A (L cq (n 5)) (L (a (n 5) z1) cq)))) (b 218 (l (A (L (d (d (a (d (m 2 v6) (m 2 v7)) v16) (m 4 v25)) (m 2 v27)) (g z1)) (L c (d (d (a (d (m 2 v6) (m 2 v7)) v16) (m 4 v25)) (m 2 v27))))) (b 219 (l (A (L v2 z1) (L (a z1 z1) v2))) (l (A (L cj (g z1)) (L c cj)))))) (b 222 (b 221 (l (A (L (a v14 v25) z0) (L (a z0 z1) (a v14 v25)))) (l (A (L v14 (g z1)) (L c v14)))) (b 223 (l (A (L G z0) (L (a z0 z1) G))) (b 224 (l (A (L (a (d ct (m 2 v21)) (m 2 v25)) (g (n 2))) (L i (a (d ct (m 2 v21)) (m 2 v25))))) (l (A (L (d (d v2 (m 1 v25)) (m 1 v31)) (n 3)) (L (a (n 3) z1) (d (d v2 (m 1 v25)) (m 1 v31)))))))))) (b 235 (b 230 (b 227 (b 226 (l (A (L (d (a (d (m 2 v10) (m 2 v23)) (m 2 v25)) (m 1 v27)) (g z1)) (L c (d (a (d (m 2 v10) (m 2 v23)) (m 2 v25)) (m 1 v27))))) (l (A (L cF z0) (L (a z0 z1) cF)))) (b 228 (l (A (L cw z0) (L (a z0 z1) cw))) (b 229 (l (A (L cR z1) (L (a z1 z1) cR))) (l (A (L cr (g z1)) (L c cr)))))) (b 232 (b 231 (l (A (L cr z0) (L (a z0 z1) cr))) (l (A (L o (g z1)) (L c o)))) (b 233 (l (A (L (a v7 (m 4 v25)) z1) (L (a z1 z1) (a v7 (m 4 v25))))) (b 234 (l (A (L cr z1) (L (a z1 z1) cr))) (l (A (L (a H (m 2 v23)) (g (n 2))) (L i (a H (m 2 v23))))))))) (b 240 (b 237 (b 236 (l (A (L (d (a (d v20 (m 4 v25)) (m 2 v27)) (m 2 v31)) z1) (L (a z1 z1) (d (a (d v20 (m 4 v25)) (m 2 v27)) (m 2 v31))))) (l (A (L v20 (g z1)) (L c v20)))) (b 238 (l (A (L (a v13 (m 2 v25)) z0) (L (a z0 z1) (a v13 (m 2 v25))))) (b 239 (l (A (L (d v0 (m 4 v23)) (n 2)) (L cd (d v0 (m 4 v23))))) (l (A (L k (n 2)) (L cd k)))))) (b 243 (b 241 (l (A (L cs (n 2)) (L cd cs))) (b 242 (l (A (L cN z1) (L (a z1 z1) cN))) (l (A (L ch (g z1)) (L c ch))))) (b 244 (l (A (L v6 (g z1)) (L c v6))) (b 245 (l (A (L (d v18 (m 1 v20)) (n 2)) (L cd (d v18 (m 1 v20))))) (l (A (L v31 z1) (L (a z1 z1) v31)))))))))) (b 287 (b 266 (b 256 (b 251 (b 248 (b 247 (l (A (L v19 z1) (L (a z1 z1) v19))) (l (A (L cF z1) (L (a z1 z1) cF)))) (b 249 (l (A (L ch (g (n 2))) (L i ch))) (b 250 (l (A (L (d (d (a (m 2 v10) v18) (m 2 v23)) (m 1 v25)) z0) (L (a z0 z1) (d (d (a (m 2 v10) v18) (m 2 v23)) (m 1 v25))))) (l (A (L (d (d (d ct (m 1 v20)) (m 2 v23)) (m 1 v25)) (g (n 2))) (L i (d (d (d ct (m 1 v20)) (m 2 v23)) (m 1 v25)))))))) (b 253 (b 252 (l (A (L cI (g (n 2))) (L i cI))) (l (A (L (d (d (m 2 v14) (m 6 v23)) (m 1 v25)) (n 2)) (L cd (d (d (m 2 v14) (m 6 v23)) (m 1 v25)))))) (b 254 (l (A (L I (g z1)) (L c I))) (b 255 (l (A (L (a (d (m 4 v14) (m 3 v16)) (m 4 v25)) (g z1)) (L c (a (d (m 4 v14) (m 3 v16)) (m 4 v25))))) (l (A (L (d (a (d (a (m 4 v10) (m 2 v20)) (m 4 v23)) v25) (m 3 v27)) (g z1)) (L c (d (a (d (a (m 4 v10) (m 2 v20)) (m 4 v23)) v25) (m 3 v27))))))))) (b 261 (b 258 (b 257 (l (A (L (d v0 (m 1 v16)) (g z1)) (L c (d v0 (m 1 v16))))) (l (A (L (a (d v15 (m 4 v16)) v17) (g z1)) (L c (a (d v15 (m 4 v16)) v17))))) (b 259 (l (A (L (d v18 (m 1 v20)) z1) (L (a z1 z1) (d v18 (m 1 v20))))) (b 260 (l (A (L cl z0) (L (a z0 z1) cl))) (l (A (L v20 z0) (L (a z0 z1) v20)))))) (b 263 (b 262 (l (A (L (d (a v12 v16) (m 1 v20)) (g z1)) (L c (d (a v12 v16) (m 1 v20))))) (l (A (L (a t v25) (g (n 2))) (L i (a t v25))))) (b 264 (l (A (L q z1) (L (a z1 z1) q))) (b 265 (l (A (L D (g z1)) (L c D))) (l (A (L r z0) (L (a z0 z1) r)))))))) (b 276 (b 271 (b 268 (b 267 (l (A (L cs (g z1)) (L c cs))) (l (A (L c8 (g z1)) (L c c8)))) (b 269 (l (A (L c8 (g (n 2))) (L i c8))) (b 270 (l (A (L D z0) (L (a z0 z1) D))) (l (A (L c0 (g z1)) (L c c0)))))) (b 273 (b 272 (l (A (L cf z1) (L (a z1 z1) cf))) (l (A (L c2 (g (n 2))) (L i c2)))) (b 274 (l (A (L (d (a v12 (m 4 v23)) (m 2 v25)) (g (n 2))) (L i (d (a v12 (m 4 v23)) (m 2 v25))))) (b 275 (l (A (L cB z0) (L (a z0 z1) cB))) (l (A (L N (g (n 2))) (L i N))))))) (b 281 (b 278 (b 277 (l (A (L ca z0) (L (a z0 z1) ca))) (l (A (L cv z1) (L (a z1 z1) cv)))) (b 279 (l (A (L cE (g (n 2))) (L i cE))) (b 280 (l (A (L (a (d v21 (m 2 v23)) v25) z0) (L (a z0 z1) (a (d v21 (m 2 v23)) v25)))) (l (A (L cc (g (n 2))) (L i cc)))))) (b 284 (b 282 (l (A (L (a t v25) z0) (L (a z0 z1) (a t v25)))) (b 283 (l (A (L o z0) (L (a z0 z1) o))) (l (A (L c3 z1) (L (a z1 z1) c3))))) (b 285 (l (A (L (a v7 v11) z0) (L (a z0 z1) (a v7 v11)))) (b 286 (l (A (L (a t v25) (g z1)) (L c (a t v25)))) (l (A (L (a (a (d (m 2 v5) (m 1 v6)) v7) v22) z0) (L (a z0 z1) (a (a (d (m 2 v5) (m 1 v6)) v7) v22)))))))))) (b 308 (b 297 (b 292 (b 289 (b 288 (l (A (L cg (g z1)) (L c cg))) (l (A (L q (n 2)) (L cd q)))) (b 290 (l (A (L c3 (g z1)) (L c c3))) (b 291 (l (A (L (d (a (a (d (m 2 v4) (m 2 v10)) v12) (m 2 v14)) (m 1 v20)) z0) (L (a z0 z1) (d (a (a (d (m 2 v4) (m 2 v10)) v12) (m 2 v14)) (m 1 v20))))) (l (A (L (a (a (d (d v2 (m 1 v15)) (m 1 v16)) v20) v23) (g z1)) (L c (a (a (d (d v2 (m 1 v15)) (m 1 v16)) v20) v23))))))) (b 294 (b 293 (l (A (L f (g (n 3))) (L cD f))) (l (A (L (d (a (a (d v5 (m 2 v10)) v12) (m 2 v14)) (m 1 v20)) (g z1)) (L c (d (a (a (d v5 (m 2 v10)) v12) (m 2 v14)) (m 1 v20)))))) (b 295 (l (A (L (a v19 v27) z0) (L (a z0 z1) (a v19 v27)))) (b 296 (l (A (L (a v20 v27) z0) (L (a z0 z1) (a v20 v27)))) (l (A (L (a (a (d (m 4 v2) (m 1 v17)) (m 4 v20)) (m 4 v23)) z0) (L (a z0 z1) (a (a (d (m 4 v2) (m 1 v17)) (m 4 v20)) (m 4 v23))))))))) (b 302 (b 299 (b 298 (l (A (L cm z0) (L (a z0 z1) cm))) (l (A (L V (n 2)) (L cd V)))) (b 300 (l (A (L J (g (n 3))) (L cD J))) (b 301 (l (A (L c1 z0) (L (a z0 z1) c1))) (l (A (L c4 z0) (L (a z0 z1) c4)))))) (b 305 (b 303 (l (A (L (a (a (d v2 (m 1 v16)) v20) v23) z1) (L (a z1 z1) (a (a (d v2 (m 1 v16)) v20) v23)))) (b 304 (l (A (L c6 (n 3)) (L (a (n 3) z1) c6))) (l (A (L f (g (n 2))) (L i f))))) (b 306 (l (A (L ce (n 6)) (L (a (n 6) z1) ce))) (b 307 (l (A (L cm z1) (L (a z1 z1) cm))) (l (A (L cS (g z1)) (L c cS)))))))) (b 318 (b 313 (b 310 (b 309 (l (A (L (d (a v0 (m 2 v15)) (m 1 v16)) z0) (L (a z0 z1) (d (a v0 (m 2 v15)) (m 1 v16))))) (l (A (L cO z0) (L (a z0 z1) cO)))) (b 311 (l (A (L (d (d (a (d (d v6 (m 1 v7)) (m 1 v10)) v14) (m 1 v25)) (m 1 v27)) (g (n 2))) (L i (d (d (a (d (d v6 (m 1 v7)) (m 1 v10)) v14) (m 1 v25)) (m 1 v27))))) (b 312 (l (A (L co (g (n 2))) (L i co))) (l (A (L cn (g z1)) (L c cn)))))) (b 315 (b 314 (l (A (L cC z1) (L (a z1 z1) cC))) (l (A (L (d (m 4 v0) (m 1 v17)) (g z1)) (L c (d (m 4 v0) (m 1 v17)))))) (b 316 (l (A (L (a (a (d (a (m 3 v2) v16) (m 1 v17)) (m 3 v20)) (m 3 v23)) z0) (L (a z0 z1) (a (a (d (a (m 3 v2) v16) (m 1 v17)) (m 3 v20)) (m 3 v23))))) (b 317 (l (A (L v4 (n 3)) (L (a (n 3) z1) v4))) (l (A (L (a t v25) (n 2)) (L cd (a t v25)))))))) (b 323 (b 320 (b 319 (l (A (L v27 z1) (L (a z1 z1) v27))) (l (A (L v22 z1) (L (a z1 z1) v22)))) (b 321 (l (A (L v22 z0) (L (a z0 z1) v22))) (b 322 (l (A (L v4 z1) (L (a z1 z1) v4))) (l (A (L (a t v25) z1) (L (a z1 z1) (a t v25))))))) (b 326 (b 324 (l (A (L c3 (n 2)) (L cd c3))) (b 325 (l (A (L c3 (n 5)) (L (a (n 5) z1) c3))) (l (A (L (d v7 (m 1 v15)) (g z1)) (L c (d v7 (m 1 v15))))))) (b 327 (l (A (L cz z0) (L (a z0 z1) cz))) (b 328 (l (A (L (a (d (a (d (d v3 (m 1 v5)) (m 1 v9)) v10) (m 1 v14)) v21) z0) (L (a z0 z1) (a (d (a (d (d v3 (m 1 v5)) (m 1 v9)) v10) (m 1 v14)) v21)))) (l (A (L W (g z1)) (L c W))))))))))))
def cT:=u 18 20 0xc01d8a4622a1784c5a51150145024129e446091109040250f0943a080b0242a37052c412a1041c40c4f02a6402
def cU:=u 21 23 0x25c1d8808c44d05e4d22c024159008a8244501c0250e112001888240401c21f0910f05c87508c261c2110390781c834424140da08231038d381523402
def cV:=u 24 20 0xae40342744041a405ea6c40205244413102c13142a1d846250c0300a183214fc2e31640a29f41619045a3b04545720565724240484501b80c6348458
def cW:=u 19 24 0x483c40100421f0842204834c90003c2f08448190c14907060161043c188541118900181740a18824310e8220a08454080ac20128fa1328458
def cX:=u 20 22 0x4607635c621e85e2685d0345a6b4542fc4e0604a4344601c44060400643c0643ac60303302c3342ac641c664121040c39c0a5f40815402
def cY:=u 14 8 0x81a085c3078c1a5058c0c3028c04
def cZ:=u 20 20 0x3813a97866194621405e124580e056324540e4501604a024440b43a380300a82c0ac2a4e028064161240e3840a0ac047c402
def e0:=u 20 20 0x8462168600d85e4045808056104540804a08442280402843c1843a400301a02c1a42a3b4269a41c084141c4122b40a5a400
def e1:=u 18 22 0x341d864621017a405c31150845211138404a311180c4410100443c110ea4030050b8a02c290a82c26550483c0a210203402
def e2:=u 16 24 0xc1ea05c185d243e24220c1a105e2448340224460c44282c2c2a2c62a03034082c0a2c107c12143a1c4e5454204a2426
def e3:=u 18 21 0xf0400d108d85e65070a02c3d0f0a42a0f189903005020b41289038943a031382c141d15030568c198304a9f0998458
def e4:=u 18 21 0x4040091084060d1008c4460e0b0443c0f0a8a462400c05c0a0516874121f038443a25051445419143886610128e426
def e5:=u 14 7 0x20684174c523078c1a3030c0a
def e6:=u 16 23 0xc1e2040243e140424220c1aac00306044022c0c102c142a1462403080323c0a145a143a44142454405624266458
def e7:=u 18 20 0x800d0e4040c17ac40209110702c1d0a88462700c03832030b8e40a05058845a250490454401590424083186458
def e8:=u 17 20 0x50955219848c4605e122d3116040ac44542020110f0487480300416030aa084c841c52071102818088402
def e9:=u 17 19 0x1118850c0185e222d2116080ac84544020210f0887500303016190a9684da41c42091d02a0804a400
def ea:=u 16 19 0x820ae1d8813aa0d8086614623057245424426040343a8030302824263c1e2c1884120c0c2c0a
def eb:=u 14 7 0x20682198c1e30694163030c0a
def ec:=u 16 18 0x80762462085e245a145844544040443e243a54264422141e141a5c125c10340a84028400
def ed:=u 22 25 0x620769a41984ec620e218003856275150324500e4128394481c51180e0400e50f80e43c08f0e8e20300be0b02fc2a08f0984ec240e508835c1e0d706854c121ad03990402
def ee:=u 23 23 0x9b0784d21f09a42204d8341901784d2240cb0602508040911110220653841c1010582030a82ba3120c03037881440504826a1d0e741415c8a80291404d0250ce458
def ef:=u 14 10 0x44d991e41a206621808575118c1e3068c12
def eg:=u 19 24 0x201b102198623107060048b46115032280e4461088440100821f0843a38060160b02e15010282084429078420d154120c81c290282e0238402
def eh:=u 19 23 0xa00d022020105ee0804311182a061e41c08058110a8b2311e0300785c090212a050743a0289cb1150342b144241c8a1bc19870250b426
def ei:=u 19 23 0x6f18880300f05e2d0ba081700a2d374543389c0812a022300c4404080090f0121d3e03020058410aa060900c102f814cd020820207402
def ej:=u 18 24 0x382882076191886060c2170c45411140404a11120c446110f8243a280c0182c070a8242619090442211078441a19048840ec90120402
def ek:=u 18 24 0x3079505d090f8242203068e05e0912080604100ac44651070c82c330a9b462d00c30408610295410b9048143a6113b645409140204a
def el:=u 16 5 0x84000c621c3a1080410c
def em:=u 17 25 0x811e206c4a19888c43060102b2115048a0404a2224191188080443e221e110e98060382c1e15040a0884424185a091903878090402
def en:=u 19 22 0x509503866108c430178422d18458440ac4115012224403438060130b84c1609c2a11050710708a0c094162081c390284e022c402
def eo:=u 19 21 0x3213a0c8c43c178f22c1e056188a8051401e220a442780687c0c03c1607c2a1384c790928a0e0a4164b8141f010ea011cc00
def ep:=u 19 21 0xac1e54080a90f952110ac1a0c0bd5100b920e1c82c398543918b90180340a2a8b405048f2072a4543c0ec382a9b2130c458
def er:=u 17 23 0x5019868c4205e322a09140409424482223090f8287440300416030a848440c1e220e030686828241226061302818090402
def es:=u 17 23 0x30100e068b4002221121802818702c061b310f0e854246280181502988242406321d0905088a83056321204130c220a458
def et:=u 17 23 0x1307aa0801834aa1f17012a8444c1a9e001d10830bd641c38161d0a878c5c03052056b049587454143a2a3861a284c3458
def eu:=u 17 23 0x918870c06458142b1115028a0104a0a210c1006878243a401a180c04058242a221251070482c0c1242062d02848088402
def ev:=u 16 24 0x60683462305e1c5a6454144e644614426040643e343ac0300c2e302c342a6422c41c2c14cc12540c3c0a240834046402
def ew:=u 13 5 0x1462e2d3049101a06
def ey:=u 17 22 0x8274c11e6c331118908a82450222120101087c443a60180a0b0585420284211210708830841222070902858090402
def ez:=u 17 22 0x683cc040241a310f83808c4221a0d06183080434463016190a888c580300e051916878244c0e622a1309081007c26
def eA:=u 17 22 0x283c40400c1a110f8180844220a0d02181080414461016090a848c48030060543048381c643a222a0709041302c26
def eB:=u 24 15 0x2591cc4b211e83786612c86012c8562594464b20404b243c25943a12c82c12cc2a25941e25941a12cc1212cc04
def eC:=u 17 21 0x61d8409d2027810cc246220300817488a8c04aa223190f0c87420348018160b0b8546426121251048881c3c04
def eD:=u 17 21 0xc1e60201c0d0888430600e061c0b04050c43c3a150918a00605c0a6a090f060c8745414222a1815950cc6458
def eE:=u 16 22 0x141e405d404034042446302c2828443c342a146280308412240e4418343a24540856a068306660d8813a204a
def eF:=u 15 23 0x1010101a143e28449000a241060405910f12150c6280605029a092c3a2828515082b1c2420f441286132458
def eG:=u 15 4 0x18c5104884018f6
def eH:=u 17 20 0x12311017840bb005c102b1115078a4204a5223091094080a43c321d400c0d0586c2aa20929030c8146c04
def eI:=u 17 20 0x120f181007809ac001221201812818382c0814190f0785414624018500c96814343a4a0a09151a0ad0458
def eJ:=u 15 10 0x6022c00287020b121e0c2a881041590f4110c
def eK:=u 16 21 0xc186813a1462245424426040643e343a8030202c242a442664221c1e1c1a141484121c0c3c0a24044c00
def eL:=u 16 21 0x813a18661462305e64583056245424426040643c343a8030382c3c2a6028442624165412640e240a3c04
def eM:=u 16 21 0x40682462085e245a445414464040443e243a20348030202c242a34264422141e141a6c120c10140a8402
def eN:=u 16 21 0x30402034343e342284001442085e2060102c142a0c6240300832240a1c121c3a341414540c242c265458
def eO:=u 16 21 0x141e40401834443e0c044422141a086084021446202c242a80300c0a0c121c0e44541c24209842062c26
def eP:=u 15 22 0x81a143e28455000a24106028191070816142a18c500c1205341218745050a2a0c2420f44128e132458
def eQ:=u 15 22 0x631105d40b82158a2a104a28908100a1f243c387420d2018182c38549098a114412181c3028a021c00
def eR:=u 17 19 0x2a19828c4805e822c3415848a824423020190f06874103240180e0b0785540283a0b15039a8145c04
def eS:=u 17 19 0x184e9e0cc4462142f04177c0b85458422a11138a06818324018080b0485444262a1207049a81c8408
def eT:=u 12 3 0x86685cc04
def eU:=u 14 6 0x882a208619882c30a8c04
def eV:=u 17 19 0xc174c0807c040e0018182488c782c321e1f0a828c4e412320719150c25831cc309d08200c094c426
def eW:=u 17 19 0x8174c0805c040e000c181088c582c321e170aa0060341222071115020ac40aa10ea0861040948426
def eX:=u 16 20 0x320a413a209c1462105d245424426040343c343a30348030382c3c2a142634248412240e0c041c00
def eY:=u 16 20 0x213a610814621860105d08562454204a54464040443c343a10348030302c342a44249c12240e2404
def eZ:=u 16 20 0x105da04040340c042446482ca43c4c2a146280308412240e245420564424213a186631d261d4204a
def f0:=u 15 21 0x423a43b1047844e186618c4615ca2a104a288c8100e1d4030205850a8c143418182d1048a071404
def f1:=u 17 18 0x1c0ec74622c2f0716908b0e4541a2805138609430401a1e0d0eaa84c3c144207330284811e402
def f2:=u 16 19 0x820ac1d818c620681462206030572454204a64464040343a803010281c1e0c18a4120c0a1c00
def f3:=u 16 19 0x80341c04305e641c182c1c2a346260306408640a7416640e344e645420564424d86654266458
def f4:=u 16 19 0x11d2211014622060105d2454204a64462040243c243a8030282c2c2a4426a412240e2c040c00
def f5:=u 16 19 0x105da04040340c042446482ca43c4c2a8030240e343a24542056442420aa213a186631d2204a
def f6:=u 15 20 0xb415876109d093418c4418042e94542094d1190201c3c387420d20181c2618495048a074c00
def f7:=u 15 20 0x8474c76148f18c620d12198631185728a851098201c3a806040b0a151828683d10496051404
def f8:=u 14 21 0x213a247a0d86198c623169454410143e30ea03020b0c2a20a1426508941e7048c0a3012402
def f9:=u 15 19 0x108ea10561d831382198631185728a84128a232040387500c0c14241e2830305a209140e
def fa:=u 15 19 0x88e98ec3136118c3188a2a1442608070ea018102c2854307860d141488247028a022c00
def fb:=u 15 19 0x88e910541d8123c3188830185728a84129a232040387420d2018082c18555048a071400
def fc:=u 15 19 0x64d0899106618c4218082e885628a841292232040687870ea018182c3854909a609140e
def fd:=u 14 20 0x81010343011060d11982c70a9416504940e5152c2444b10f644d914084c0866412ac26
def fe:=u 15 18 0xa0f204018085118606082c105030aa0181c0a1828515142bc1d8420842a909b104a
def ff:=u 15 17 0x5a0ac3b042a882f14542094d1190201c3c106500c0e0a141258187028a024400
def fg:=u 15 17 0x204058084179a232c0c305890f0e15403010647028a091c1428a82158840104a
def fh:=u 15 17 0xc1e608040d0a21102c105050a863140302815104860c1c3a18285150c2bb208
def fi:=u 15 4 0x81e042a8c7b08e0
def fj:=u 15 4 0x18c470e884040f0
def fk:=u 15 15 0x81006022060c88c20b121e0c2a482490eac3321844398827209d204a
def fl:=u 15 14 0x10ec114422188131223243c287020b06152426484910206022c00
def fm:=u 14 6 0x81a105680d0c2e5058c10
def fo:=u 15 5 0x2c6288b5f0ea840409a
def fp:=u 14 6 0x22720683148c1e3069416
def fq:=u 14 5 0x20347041416215a068
def fr:=u 13 3 0x305915d068
def fs:=u 12 2 0x8a285c
def _p:IntSum67.Proof:=(s 85 (u 15 4 0x18c51048e1d10aa) (s 24 (s 47 (s 32 (s 37 (u 20 20 0x50c623285e01c5aa1454114502ec4e1104a7644603c440e442110401143c1143ab603088c1288c107640c9c40a5d408a3402) (u 16 20 0x141e443e4422141a2400285e4448640254461444640c2462e030440acc10cc12243a64144454404a)) (u 15 18 0x60f2040487c908860d1c0020bd10092232c0c28c500c0e05441028b51048a1d2454)) (s 32 (s 37 (u 17 18 0xe8c4585e0e2d21161c8a834500a270c1286080343c1a1d380c2a84c3c144207330284811e402) (s 43 (u 21 23 0x39078480803843e1c2110390689a0bc3844891a0100311048878404624b8181a7028368208c40e1721d109051008a809056122280e012a1184c9a458) (s 22 (u 18 20 0x4010044420a17b84020c0b1043c0d0a8c462800c1340a47040645a3f048843a190518454201584450650985458) (u 19 21 0x1604008808191082c2f5040208058590f0221511462580607d0286e080845a258242d0e84a0a22454160ac191413a130b458)))) (u 16 18 0x141e4040443e4422141a8400085e840224628030340a5c10245a5c12243a445454261458))) (s 24 (s 47 (u 17 16 0x242f59009288c144412065908108c560301e17210208814b410222d3b048889d0454) (u 17 15 0x617ac8041444721011189c0601c2e1a08111689824640e220a21151084c3458)) (s 150 (s 253 (s 22 (s 46 (s 52 cY (s 51 (s 32 (s 37 (s 48 e4 (s 157 (u 18 21 0xc13a4619884621d1690454081282446091102040090f0243a800c0882c230a8c426510709414450486c0e0302a8402) (s 47 (s 59 cT (u 16 22 0x20762462185ec85c0c5a44541450104a44461040143c143a6030182c1c2a641c1c1434122c0c240acc04a402)) (s 43 e0 e9)))) (s 47 (u 17 24 0x1a310817a80b8645412280812848904446121f050e88060082c061509088183c441c060d0d0504824141022061102a88090402) (s 59 (u 21 22 0x5a0ec3a4620282f418170148b074454132280a01285089000c441421f0510e84c06058c26142110290784c8380a41a1e20a15f02a0c80933402) (s 48 (u 22 24 0x16c1d84c4620e81826185c2611502e4500f01283c4481d111803c440f10f81e43a3a00c02e82c0bb0a813c261690903c4220f10783c41a17504866c0e98701185402) (s 43 cW e9))))) (s 47 (u 17 24 0x1a310817a80b8645412281111848842040121f050e88060082c061509088183c441c060d0d0504824141022061102a88090402) (s 59 ec ep))) eT)) (s 32 (s 64 (s 120 (s 123 eG (s 134 (s 77 (s 112 (s 259 ew (s 52 (s 46 e5 (s 51 eb (s 78 (s 87 (s 47 (s 37 (s 59 cT e1) e2) (s 43 (s 37 e3 (u 17 23 0x1b0784080143e0a111b06850bc1448220e060b048781c2a0631100c0c814c4160e09070e828a80856c83404128e84c5458)) (u 15 19 0xa198a31105e28b4916082b2454408090f0a1d4030305870aa213441c4824b0386054402))) fr) fp))) (s 47 (s 37 (s 59 cT (s 46 cX e1)) (s 46 (s 48 ek ee) e2)) (s 43 (s 37 (s 48 (s 51 e4 e3) e0) (s 51 (s 59 cU (s 48 ed cW)) (u 17 24 0x30200d0f86844785e1a2439070a058643c2a150b189c06024082e09510389874144e120a1515030ac3068b0330c12ac84cf458))) (s 59 (u 18 20 0x4010044420a17b84020c0b1043c0d0a8c4624d0291c1019168fc12210e86414611508056111420076650985458) (s 48 (s 105 (u 19 21 0x4040088847017902012841c14058110f0521509c625006101038661d06414188a808158222807080400ecb834a021338458) (u 16 18 0x4040086084021446641c302c443c342a24628030245a6c12240e243a4454205628d24426)) e9)))))) fi) fo) el)) fj) (s 43 (s 37 (s 47 (s 59 cT (s 46 cX e1)) (s 48 (s 51 e4 e3) e0)) (s 47 (s 46 (s 48 ek ee) e2) (s 51 (s 52 eb (s 59 cU (s 48 ed cW))) (u 18 25 0x1c1e30100643e190881c1a3c178644869070982c310f09c2a11189a03009020a41299038943a051382414211503056a0198604aad099e458)))) (s 47 (s 46 (s 52 e5 (s 37 (s 59 cT cX) (u 17 26 0x60d06c62342f09168a0acd4541a270c1286890d44650200d0f948786c3ad018070b92058942a1a11690737824d410320611028c8108402))) (u 16 18 0x2462085e805c245a2056445414464040443c243a8030302c342a34266c122c10140a8402)) (u 21 21 0x8704003a2103017a708050e41c31c1621d0f0c785434462870180b9028618204045a1c20702b0512a8a84385603a280b42014c84c18458)))) (s 86 (u 20 22 0x10c1e420404243e4242210c1a02442904028441c2082c20c2a18462840301440a1f410a84121040e034144645402450160aa200ac44426) (s 87 (u 17 19 0x1f079e080f43e7a111f06bc805e41c3c161f0a8a8c5e0303e051f04108b4f4542855022b0f15cf426) (s 59 (u 20 19 0x480404843e4842210442f04021041c29c62100303c40a544101c45a04c3a184146845410450150aa240ae8007658426) (s 47 (s 46 (u 15 23 0x9188c2f105d28b51150a273446408090f8a1d6030305870a92110c1ec838306ae092c10481890292044402) (u 16 20 0x2462085e805c245a445414464040443e243a8030202c242a34264422141e141a6c122c10140a8402)) ep)))))) (s 43 (s 32 (s 37 (s 46 (s 52 cY (s 51 (s 48 (s 47 (u 16 21 0x24621060185ed05c0c5a44541450104a64461040143c143a4030102c142a1c144412240c1c0ae404a402) (s 26 eh (s 136 (s 137 (u 16 22 0x141e305c40406404141a2446302c2c36443c342a14162c12240ea4062454085624245112212c8110204a2426) (s 225 (s 108 (s 133 (s 132 (s 130 (s 59 (u 16 18 0x40762462085e405c0c5a44541450104a1040143c143a44261c14141214103c0a4404a402) (s 38 (s 157 (u 16 21 0x141e305c40406404141a302c2c36443c342a14162c12240ea40624540856504c60d8813a212c204a3458) (s 64 (s 99 (u 15 22 0x60f185c808020d22020c1a30c111198160c368878d0a9209240648a82158612104c425883190251c26) (s 110 (s 134 (s 123 eG (s 120 (s 129 (u 15 22 0x60f185c808020d22020c1a30c111198160c368878d0a9209240e480c915042b0c24209884090251c26) (s 83 (s 227 (u 17 22 0x183c4040041a0b01018342c00221c0c0b0481c2454042b1013181ec410c40820c71842582110806e041a04384204a) (s 228 (u 18 22 0x9078205c4010020340906a640014180c446290f0ac2a15048840e2115020561813060f65a718c1c8204b04110201284426) (s 226 (s 230 (s 143 (s 229 (u 18 22 0x2107a14042106a844210182102c410f2442ac102aac1281151042460448810a803da690c2071031c8e072a012c4031b0426) (u 17 21 0x1c05ce20204180e86d243c16152104b880d543a108410360c224210a509d08710420429c808e504478418c20a6)) (u 15 20 0x4080b0106001860888ca0b061b243c58549049207240648a8413087b111e239884b10252426)) (u 18 20 0x70171c404210d9243c0b0a814162104a0406550e8410810448210a284e821c40840829c80473020c60829821c2)) (u 15 22 0x60f185c808020d22020c1a30c0f1198160c368878d0a9209240e480c915042b184c122487110961426)))) (u 15 22 0x60f185c808020d22020c1a30c111198160c368878d0a9209240e480c2158612104c425882990251c26))) fj)) el) (u 15 22 0x60f40402068901060d0860288cc0b0a1b443c685430206051c12381c915042b204c4258844246e204a))) (u 16 23 0xc1e185c4040083444040c1a18604446302c0c36443c342a80302412240e2406245408560c24104c2080204a1c26))) (s 81 (u 21 24 0x5c0510e51886f0c1b005c03a2d1c91504e8a01104c008252051182a8840104000a1e0050e811870260300ca1310d0903283c1941a222070890236080954402) (s 20 (s 143 (u 19 25 0x140402180843000602f0d060e0804d1118ca1c1082c88050510f0861516462680619102172051045a14874b1150b02b164246409819140e08f42426) (u 22 25 0x110400c70106d4420fc182b64024c1118154440d1030594380c60b0f70280450f031c2a1f7188fc030591020d340a0230e8fb454108159084242c81304745015847a50866)) (s 134 (s 110 (u 16 24 0x341e60403c0424422060a4463438382c2828643c3c2a14628030240a74122418343a245418562424604c4866c0dc4426) (s 249 (u 16 22 0x141e404034042446302c08282436443c342a146280303408a412240e343a245408562068b0dc41f220d8204a) (s 240 (s 118 (u 16 19 0x141e305c4040640420606446302c0828443c342a1462a412240e343a2454085680ec204a2426) (s 175 (u 15 15 0x81006022c00488c50e0416243c1855102082b2424409885788862426) (s 179 (s 244 (s 143 (s 157 (u 16 20 0x813a211e40d8486614621856245424426040643c343a8030382c3c2a18282426341e8412240a3c04) (s 78 (s 194 (s 99 (u 17 20 0x10c2204e8818c209c12311818090b84454302549118c080643c321d400c0b0585c2a421309052c824a404) (s 261 (u 16 22 0x320a413a111e14623060585c2454644624426040343c343a8030382c3c2a34261424141e141ab412240e9404) (s 236 (s 162 (u 17 18 0x183085944d09d20429020820aa084e22180a0b8245470257d119006044260a0a23048481c5404) fl) (u 15 20 0xb415876109d091e18c46180a2a104a888c8100e1e1c3a806070986120c1e18357048a072c00)))) (u 16 21 0x2184111e211020aa1860285c1856245434466040643c8030382c3c2a34261424141e141a1c12240e6404)) (u 13 6 0x223c89c42e3079834c04))) (s 157 (u 16 22 0x813a511e60d83066146208562454204a24464040443c343a8030302c342a2828141e441814168412240e3404) (s 261 (u 16 21 0x320a413a111e14622060285c2454444624426040343c343a10348030382c3c2a24262424a412240e5404) (s 236 (s 174 (s 79 (u 17 22 0xc3b0813a404f09188a0c0385c222a3012ac88c643c321d040d20060582c2e15150986848141e0a0d55048881c8404) (s 155 (s 78 (u 15 12 0x43b104d904e2060b0b9111921e082c185490592096404) (s 194 (s 162 (u 19 19 0x9061084a24e13a0623c60428c082060aa0413852180282e06454540954d118281a180300884c21090a6090640e) fl) (u 17 22 0x8308211e2486102a841383056222a08130488cc040621e050e08069003038161d0a8884c84241e091103888103404))) (u 16 21 0x5136411e21101c6220563454304a34466040643c4c3ac030482c4c2a24264424c412240e140a4c044c00))) (u 17 22 0xc3b0c15c409d09188a0c0385c222a291188884643c321d040d20060582c2e15150986848141e0a0d55048881c8404)) (u 15 20 0xb415876109d091e18c4418042e14542094d1190201c3c387420d2018142628495048a074c00))))) eJ) (u 16 19 0x141e4040140414002446302c0828443c342a14628030440a8412343a2454085624242166204a)))) (u 16 13 0x385c4034a4002438082c0c2a203084084424410841f221e0210c)))) (u 17 19 0x5078808034048a0008180c88c302c0414110f06854146240180903868742454042b2843040942426)))))) (u 17 22 0x283c285c5020040d10808141a12210c181088c682c36150918a006134122207190e888a820561a122841040945426)) (u 17 22 0x283c285c5020040d10808141a12210c181088c682c521e1b0a848c500309a0911038c8744454102b210914210204a)) (u 17 22 0x283c285c081a2101028342442183021118d058a43c36150918a006134122207190e888a820561a122842840945426)) (u 15 20 0x183c41730200834880830692211060688ce0b321e3c2a2824903922a1856c1b084b083411c2)) (u 15 20 0x183c61720200834880830690304446605910f1a152412481c915042b212c422041a10e1204a))) (u 15 20 0x183c61720200834880830690306446605910f1a152412481c915042b1c24425884410252c26)))) (s 26 eu (s 38 (s 136 es (u 16 21 0x211014621860105c145808562454204a4040443c343a40348030302c342a442414146c12140c340a7400)) (u 16 23 0x14623060185c545818562454104c24426040643c343a0c3850348030382c3c2a642414144c12240c440a2408c400)))) eT)) (s 26 (s 48 (s 52 fq (s 47 (s 46 ei eH) (s 51 eh f3))) eu) (s 48 (s 46 (s 52 e5 (s 47 ei (s 110 (s 51 (u 14 16 0x817105d3011060911882c30a946280c2412903944e91520dc6199426) (s 143 (s 50 (u 17 22 0x1f0cc406412310a17840b83458222a0812848842040121e090e8906900302416130a9184c4c24120a37048f81c1c0a) (s 149 (s 78 (u 17 13 0x412a404e0e18010bd205c4a29191182068102c0a15050906824140e) (s 194 (s 157 (s 25 (s 38 (s 20 eL (s 260 (u 14 18 0x482213a2198c62217505c2159454313943c40c082c30a8c26304940e5020c04) (u 19 23 0xd88205833180640e8c43817ba02e1c458070ac391503227024426c0806d0ea2019140300a058150a84c141341e14828a9038620405404))) (u 16 23 0x60403c04244234461c38382c643c3c2a1462803040326408140a6c12140e343a3414245428563424304ca8667426)) eS) (u 17 22 0x4308813a588f2827048c40860222a18128e88c6040321e190e8b06900302c16170a8184c7c24360f1b06a1824440e)) (u 17 24 0x8c24a47981383c62282e04158e8a82c4e082505118a080543c1a1d120d1a060482c26150f09868488c1e460d2b048e81c5408))) (u 14 14 0x217485e5070c6240c140a5038c4e51510dc44aa0667099458))) (u 15 18 0x302e405d20682178c302446205850a923140302810d04aa07244e88a8d09186e211e))) (u 16 24 0x1c1e605c185d104014041c1a2860a4026446102c143c142a24624030ec080c5a44122c0e143a445434241450e8dc104a)))) (s 47 eH (s 133 (s 130 (s 152 (s 155 (s 50 (u 17 21 0x406412310818040ba805c222a08128c88c24421020090f0487500302416130a9084d241212070902898086c00) (s 59 f1 (s 25 (s 51 (s 52 eb (s 64 (s 108 (s 134 (s 99 (u 14 17 0x105d8101c043000860911982c90f1c2a40c8c12515085644b10c6412a426) (s 123 eG (s 120 (s 153 (u 14 17 0x105d8101c043000860911982c70ab032304940e515085644b2132412a426) (s 154 (s 84 (s 131 (s 160 fd (s 129 (u 14 17 0x105d8101c043000860911982c90f1c2a40c8c1250394542159102412a426) (s 83 (s 121 (s 151 (u 15 16 0x40bb0100a001060888d10f1a152032b824903922a1056425864b90254426) (s 77 (s 112 (s 244 (s 259 ew (s 157 (s 20 cZ eE) (s 132 (s 230 eV (s 233 (s 143 eB (s 136 (s 234 eZ (s 194 (s 78 fk (s 261 eX (s 236 (s 79 eC (s 162 (u 19 20 0x4830842512709d051343021460410104e03462290c00c174322a2a04aa688c250e8281a180300e84c1509166090640e) (s 161 (u 19 21 0x3c042c0c0591181c1603c2a6082c59048121d080a60815018429809b0e09e042801850880832e1300c1550a1984081020c6) (u 18 20 0x9e176b0400e0d1bc049100184467c0b1c43c7d0ab9832570381c3a611502880604b019400a508b9445612a4426)))) f6))) eW)) f4)) f5)) eY))) eJ) fi) fo)) (u 14 17 0x105d8101c043000860911982c90f1032304940e515085644b18f2412a426)) (u 14 17 0x105d8101c043000860911982c90f1c2a40c8c12503885644b10a6412a426)))) (u 14 17 0x105dc101c043000860911982c90f1c2a40c8c125039454215912c441a426)) (u 14 17 0x105d8101c043000860911982c90f1c2a40c8c125039454215912c82a104a)) fc)) fj))) el) (u 15 19 0x30790201c0418342181223182c487870aa018103218143048607145410ac8360855104a)) (u 15 18 0x82ea040380830004302446305890f0e15403020643048a07145410ac42008252426))) (u 14 18 0x417604020d1404511982c90f1c2a40c8c0a30394542158c2444b18664129c26)) (s 157 (s 52 (u 16 20 0x213a906814621856245424426040643c343a18348030382c3c2a44261c1e1c1a24168412240a2404) (s 38 (u 16 21 0x105d40401034240408601446302c1436443c342a80301c12240e440624540856204c206820aa213a204a) (s 108 (s 194 (s 20 (s 51 cZ eL) (s 51 eE (u 18 24 0x401746040080d01c04091090446210e0382c1e0a0643c0f0a81462200c2040805028140e3d060343a0915018564013180688a1986426))) (u 15 21 0x105dc08040d16022c0020c0d11861c382cc878f0a92040c12481c9150c2b2424209884b10c24426)) (u 16 23 0x105d604010342c042c002442106034460c38382c643c3c2a1462803024088c12240e343a24541856104c206860d8)))) (s 51 (s 52 eb (s 64 (s 233 (s 134 (s 230 eV (s 143 eB (s 136 (s 132 (s 123 eG (s 234 eZ (s 194 (s 78 fk (s 99 (u 17 21 0x2184409d08478818c389c12310218088a8604a3a2318100c878643a2c1a400c0b0585c2a06131f09218246c00) (s 238 (s 261 eX (s 108 (s 120 (s 240 (s 237 (s 160 fd (s 77 (s 112 (s 244 (s 259 ew (s 147 (s 177 (s 291 (s 236 (s 79 eC (s 174 (s 239 (u 17 16 0x102e8f0123800382c121e0f0a980604454205508760c13821de20f01075080948426) (s 235 (u 17 18 0x40ba40402e0241118b058643c2e15400c2081c40aa20ed28270c3bc813a24330875900948426) (s 38 (u 17 22 0x40ba8040101a0f01040c084462c16090d8c8785c2a801811048881c8406422a09090809840aa04330875880946426) (s 252 (u 18 19 0x2c40079118843881020a41609038245457091004c084b0c1842c7e2009c20410810a20433a13a381283c26) (u 17 19 0x10175008010340a02051181870202c421e090a848107412221d0413240cc41cc3cee107e042746426))))) (u 18 21 0x181d81e733015c944e8591e2c2a8b09e0e27078602d150f446610f07c3a420d2c030440b1142a590907c122d0380c04))) (s 154 f6 (s 153 (u 15 20 0x427424d0899106618c44180a2a104a688c8100a1e1c3a206900c0c161c2a284c5092a09140e) fc))) (u 25 14 0x16b048cb581dc5ac0e65ac04e96b0139c5c066b580202d610f16b0874b580302d601616b10a96b0825104404)) (u 18 21 0xc162404e844621e18084543d118844230100c43c310e84834800c0b02c2d0a8bc261309044149f0487c0e030286c04)) (u 20 22 0x3913a55926390c6294623905dfc05c524540cc503904a3944604444390403943c3943ac30302682c26c2a664269a4127ac0a26c047c402))) eJ) fi) fo)) (u 16 20 0x105d20402c040c0020606446282c243c2c2a80302412240e2454406820aa21da213a11d42184204a)) (u 15 8 0x180820b06152030482487710f05866)) fj) (u 16 20 0x213a40d8206814621860105d08562454204a54464040443c343a10348030302c342a9c12240e2404))) (u 17 19 0x101758080b0342430551196058c43c5a151f049081c84545a12204b0830839dc3486404e980945426)))) eW))) eY) f4))) el) f5) (u 16 19 0x105d40401034240418605446302c443c342a80301c12240e245408561424213a2080204a3426))) (u 16 19 0x105d404028340c042446302c443c342a80301c0a0c0e245408562c2420aa213a3066204a1c26)))))) (u 14 17 0x105d8101c043000860911982c70a8c125039454215912cc4da130412a426)) (u 14 17 0x105d8101c043000860911982cd0f1c2a304940e515085644b1130412a426)) (u 17 21 0x205d5020080d098080c00122108180c88c682c36150918a006124122207190e888a8205612122841040946426)) (u 17 21 0x205d101a1301018002442103019118d058a43c36150918a006124122207190e888a8205612122842840946426)))) (s 194 (s 25 (u 16 20 0x103484002860240c102c142a0c6240305032340a1c121c3a34141454085614242184304a14262458) (s 47 (s 51 (u 19 23 0x13219872310805e040ac7115042280604a2c88c1910870200e43c14874200d100180982c1385421090720a184121c818490280e0240402) (u 18 22 0x4c19844621a180185e19160405621150404a111094040510f0c43a340d20030340b0d42a35090641c11051b4121d030c40a)) (s 59 f1 (s 46 (s 52 e5 (s 132 (s 143 (s 78 (s 81 (s 38 (s 136 es (s 236 (s 218 (u 17 22 0x143682462203010179e8b00856222a051382098204a2020110f068740c36081a040b02854b426620e070498815a400) (u 17 22 0x73b009b430550318880c0185c0a2c0e158e8a8704a7020470f03874b834e4182e0b178542c265e120f050e814fc00)) (u 17 21 0x21d81884102a830c03458222a1013080948040321e090d8b06900302c16170a848280c1206070f029080c6c00))) (s 61 (s 236 (u 20 24 0x281d80807a044620a8600385e12056084542404c0804a104462843c0443a1243812034200301202c1242a29426364240241c044140f40a4840882400) (s 136 (s 260 (u 18 21 0x1c208f8440907a101d834625a180185ec1160e056191506442710f0e034700c0e02c390a814263909034142502aa400) (u 19 22 0x41041007a108c41e180142f14458208a84110880200843c10874480d200181202c248544d09892121641c10828d9048aa053e400)) (u 18 21 0x31d83c44080aa061e80c6225150904a25118f040310f0c034900c0c02c310a8642631090341c130504412250292400))) (u 18 24 0x28420a07a051886060a0170645816158245410130204a60101843c350e82438340d02832200c0802c210a8c42419050240a21020c400))) fs) (u 18 23 0x21849a479a09c09188586040170545811150604a18100643c190e89834080c90030160b05c2a210912c1e4b0687c142b048440e)) (u 13 3 0x247a21085d)) (u 20 22 0x1c1081b0aa02c62130600105e0405c1845810056204541004a10442500405043c07c3a34034800303402c3442a42424104142240a4c400))) (s 136 (u 16 21 0x211014622060105d44581856245424426040643c343a38348030382c3c2a0c263c2464120c0c2c0a5c00) (s 236 (u 17 21 0x21d812310a18040ba1458102b1115080948040521e190e8d069003034161b0a8384c6c246e090303098149c00) (u 17 21 0x21d850880d18860ba0856322a18128c88cc040521e250e9106980304416230a8784c8c24c20903038b814ac00))))))) (u 17 21 0xa040341a2700050c00c0c3416290f0d8542462801813029b824643a120a1115040ac6c2410c208128384c3458))))) (s 51 (s 26 (u 17 21 0x8034121f030104844244882011107010580c2a1a31100c0881444100a1d1915040ac342412283e19840941426) (s 47 er (s 46 (s 48 (s 52 eb (s 64 (s 81 (s 59 (u 19 21 0x8076188c402180042f3a05c308a8211404025084481087c110e84018114261084409078320e0241a1882845029d20240402) ej) (u 24 23 0x3e10aa7c20a21f08601f08563e14543e104a3e14483e14467c20403e143e7c243cf840305d182c5d1c2a5d1c261f0c243e14221f0c1e1f0c1a1f0c121f0c0e1f0c0a5d1c04)) (u 18 26 0xd078c040310f8ac0431088341a311209060c100924462a0b0c43c2b0a88462900c0340a05048f40e3105184540c158645020203a866301298426))) (u 16 24 0xc622860085e205c645808561454104a14482040143e243c1c3a38344030182c1c2a34241422141414120c0c2c0a9c00)) (s 46 (s 48 (u 17 24 0xa0330d18840c0405c322a09140409424482223090f8287440300416030a8884c2422060f03068682824121e070302818090402) (s 61 eP eF)) eQ)))) (s 46 eT (s 26 (s 47 (s 108 (u 15 24 0x408050f9202142240bc5122223440cc83880b121e242a38c580c1204340a1821d048e1d144e68a8215886c104a) (u 23 23 0x678101d701a15343e32c80854d088a9a24196402032889369070cb01619e43c32c85432718a6d01815a40a3ae8210d9048bc61d1934542a60ac0811412d86c15304a)) f3) (s 46 (s 52 e5 (s 81 (s 170 (u 15 21 0x2040287c9010a111448405890f12151c62c0609021a05541238745139a2a085632a901a2033104a) (s 171 (u 16 21 0x2040143e14221448243c242a1c6260302408340a54121c3a144e34540856a42469542156a066104ae426) (s 112 (u 17 23 0x18100d068343e1a110d120d058643c3215480c0c8102c0a7a091b0389874344e4a2a061588848095624702a19860943426) (s 47 (s 48 (s 59 (u 22 23 0x32e076621188f485ec41150504503a91389c04a271121e944604d1109c43e1390e8500302710882741e1410702741aa7304a9cc10841032d440a751022f2402) (u 18 24 0x41d810686b188d86036179705d04173545405141944e041281448d9118143e030eb5030340b0d42a0508b44126502b2408350108402)) (u 21 25 0x4f4623cc30112178d48b0250564f22a071140cc094664484a0201990f9288787d43a3b01a5800c0ec0587642a21a1219908adc8388241479a09419031fe814e0402)) (s 87 (u 16 24 0x80ae0c62105e205c245808561454104a14482040143e243c1c3a18344030182c1c2a442614223c1e3c1a24143412340a) (s 59 cU (s 48 (s 120 (s 64 (s 123 eG fi) (u 15 22 0x10201034287c3010a11085e289060b121e1c2a80609038a0a145410ac3090478108050cc41296131458)) (u 21 27 0x310790c0800d83425a1f1db010968440c41a25a2415c18080804ae446420162190f10885468c62c90181d902033814afc0e3461d0ed139a28a821856042286783c096094d1426)) (s 61 eP eF)))))))) fs)) eQ))))) (s 47 (s 52 (s 46 cY (s 26 fq eM)) ev) (s 26 (u 19 24 0x4c080f80d1321f114044c84421108bc2f7c40298838440b08a151b462980607d0287a2d15c125e81c4d0e9b22a0f85618848211428a132f458) (s 195 (s 59 ec (s 196 (u 21 24 0x2b0201590f85a8085642208c2f431009788382d02c16a150ed189780603b40a19a2d19f0484681c2b43a3b22a0661581084808450080c31986210284c23458) (s 48 (s 64 (s 134 (s 76 eA (s 259 ew eO)) el) ez) (s 157 (s 20 (s 51 (s 37 cZ (u 19 26 0x1e09d408661c8c430178322d18458180ac7115012280c04a1889011110621f0643a780603a0b0761530028188440d0781a0d164122a81c4d028760240402)) (u 18 24 0x504e9d8660d189805ec1160805619150644248101243e250e98030180b0642a800a1c426490884c1e110704c1a3505abc0e2b0286404)) (u 15 19 0x84e8a31086028b4516122a2040487c50e881a4030205850a84142422283cb048a054402)) (u 18 23 0x1013a1118858600a179045821150844260101843e310e88034800c0802c210a9542661088241e99070241a3105184123502a6400))))) et)))) (s 236 (u 14 7 0xc04300082c90f0c2a815a1d8) (s 295 (u 14 8 0x3010c0020b243c30aa056893a458) (s 32 (s 175 (u 14 8 0x857a056810243c20b0c2a3010c00) (s 174 (u 14 8 0x8572056810243c20b0c2a3010c00) (s 294 (u 14 9 0x20403010c0020b243c30aa0568932458) (s 47 (s 48 (u 24 18 0x2a20aa2a24623f30603f305e3f345a3f30567e6454dd2c52fcc4467e60407e643cfcc0305ec82c5ecc2a9374123f340c5ecc04fcc402) (s 25 (s 20 (u 16 20 0x20401c049c0030604402440c182c2028243c1c2a146240308032540a145a143a3414245460566458) eI) (s 293 (u 16 17 0x60405c040c002442205e4446b40c382c3c2a1032940a2412341424543056212c624a) (s 300 (s 37 (s 46 (s 52 cY (s 64 (s 51 (s 26 (u 19 21 0x30403006825010142f5a4020a88c3703020160343c088543f188a0180283230814231680e1d1f4541b0ac310903a283c866) (s 261 (s 260 eU (u 17 19 0x1882010cc2462202f11151088c44426020190f0c87420328018160b0b8546414a20929030c8149c04)) ff)) eT) fg)) (s 64 (s 46 (s 52 e5 (s 291 (u 18 18 0x40100805e61119440c300b2443c310a82c62100c8c40a710487c3a31050845460158312c50918804a) (s 261 (s 296 (u 19 19 0xc1010402f4844610818300b0163104032388241f0e8620a08454300ae0c4b0e1230c24a204988093861280804a) (s 292 (u 17 17 0x10040402f6111a8818c02c6215100c988148412860a2115300ac40801896409189490804a) (s 297 (u 17 18 0x30808405ea22311030c058442a101911048c8284454602b86200b258624a41260694074a4404a) (s 290 (s 298 (s 190 (s 301 (s 299 (u 19 18 0x3c02028442500bd4111942062402c8c854500c942094b414308a4a11503d2a16a5614258f0928792813252) (s 304 (s 309 (s 310 (u 16 14 0xa446440c242a24522454205628800a58212c226a426c224a624c2a50) (s 305 (u 16 7 0x405e441242440a56397c0a62826c) (s 303 (u 23 18 0x2102006405e36488c0100b03a615032032e308141910483222a13c0561a91000c89693252f0582602404c42189306a52806404a) (u 21 17 0x3c0400a2210501785088c4c02c11a150280c8288256c4520a22a0a0958964b02817c0512d19a978d725836252)))) (u 21 12 0x982212300b1300649040a7c12225695a484145025a52d301c04b2604d414252)) (u 17 18 0xc808405ea223110a8406444123229111503100f25840be0896904c0292c412606942b4a4404a))) (u 22 18 0x42010058442160178b04464c80b09a42a0b00c84840a16104858454096201382582b88285025a1364b0962460d09226c24a)) (u 19 18 0xa02f64446a0818480b0a2150a0322882431148a22a1e2440f1003c961e0be0c92c504981e9404d291404a)) (u 19 18 0x3c02028442500bd4111942062402c8c854500c942094b414308a4a1151684016a546e2581e921e12522252)) (u 15 18 0x10202c0420bcd118a06182c787870a8631403010655048e1d341428a82158d22104a))))) ff))) (u 15 18 0x631105e30ba2158a2a104a688c810121e1c3a106500c0c161c2aa824b030e052c04)) fg)) (s 51 er (s 26 (u 17 22 0x1808060348a0211108b0bcb4466a06280b18878a42a4231700c07064c40892056f048c874644e822a2415868490066) (u 15 23 0x6198631086010bc4158a2a104a28908100a1f243c387460d20180c2e305870a8a121422282910486060c0a)))) (u 16 17 0x604024042442205e4446240c943c3c2a10322412341434522454b0573a58592c324a))))) (s 59 (u 15 16 0x43b101d8a31085e28b4516082ba454408050e9a132c123820902a2014400) (s 52 (s 46 cY (s 26 fm (s 51 eb (s 46 e5 (s 38 (u 16 23 0x406818661462245830562454204c24426040643c343a143620348030382c3c2a141e141a14169412240a44061c04) (s 78 (s 87 (s 149 (s 20 (s 25 (u 16 20 0x38661462305e145a6458605624542040243c143a20324030182c1c2a80283416240e540a1c044402) eR) (s 48 (s 260 (s 262 (u 17 20 0x620f30100b80844423206160b0c050643c2e150918a0060a40a520b41048c8750c52222a1876204190068) (u 17 22 0x24418f20848347819818c4085d842b05151009884460a210c10248781c3a221c160d08060582c2e1511030a8150408)) fh) eD)) e8) fr) fp)))))) (s 20 (s 25 (u 20 21 0x290401d404074423305e7c4021d02c960282943c1d42a1bc6252030290326a40a2c4161145a1b40e14c3a37454740560745066458) (s 51 (s 26 (u 20 20 0x4e866204621405e1045a284583c056404540a450064440c442540340a032500301182c11c2a240282a4244840a25c04b4402) (s 48 (u 20 21 0x290401e404034424d85e14860644021e02cc70282943c1e42a17c62520306840a5f4161345a4c40e14c3a2f454780560345072458) (s 37 (s 261 (u 16 19 0x620a08661462305e64582056245424426040343a10328030382c3c2aa02824165412840a5c04) (u 15 18 0x210561d818c4617922c105628a841290201c3a106500c2814141658251028a025400)) (u 18 25 0xa040360d0943e2508894482e182040239030882c240a0a43c230a88c62700c028326d0288c12270e8dc14451509856250904450241297458)))) eR)) (s 262 (u 17 20 0x320f30100b80844422c16180a0c8785c2a1231400c088150412320c190e84828ac52222a1876204188068) (s 26 (s 157 (s 51 (s 108 (s 261 (u 16 21 0x620a813aa0d8b06614623057245424426040343a8030382c3c2a302824263c1e2c1884120c0c2c0a3c04) ea) (s 143 (u 21 21 0x5c13a3f08f110361b30cc344620302f089168188b0a00563422a04914008889400342e0181590b82505812c2a0c2070910282580930402) (s 233 (u 15 15 0x674889d111e41b03188a2a1442806040b0a150c1688245028a023400) (s 99 (s 37 (u 26 23 0xf0013a1f003619260c60df9188a1405e3c911614c80561bf11500fc45014101281024440a090eae9403440500c0a8ac2e0f180b03c642a136a0a011441c26d506060f4160f19010dec402) (u 26 26 0x2bb04e8d400d85ef83183de462249017924845855d01587bc454057114050404a14111200ea44414110f828243aaba00d0f8403029830b838a02c0e290a8314828141108849841c18a50605434160e2901105c402)) (s 132 (u 20 21 0xb13a0591e061080e8c67b866204621445a1f856404540c450024443f034340300a02c0a42a088282941c114182cc0a0a404bc402) (s 37 (u 22 23 0x7913ab8c4205f4623701793e4582ee158be4540891407a04a0591103d43a7c40d1780301560b055c2a26a0a0ff41c4d5060f3c146df03886c0a15701194402) (u 22 26 0x3cc4ebd710817d188dc05e6e1160bb8562f9150224501e81287a4480591107a43e0f50e9770345e00c05582c1570a89a8281e90888541c4d50616dc148c70380cc0a15701194402))))))) (s 149 en e8)) eo) (s 260 (s 321 (s 120 (s 130 (s 177 (s 322 (s 48 (s 281 (s 46 (s 51 (s 261 eU (s 37 (s 99 f2 (s 155 (s 143 ef (s 38 (u 15 20 0xb415876048f0c6210c02170a2a104c209451190201c3c387430d841a4030a82450392034c00) (s 285 (s 78 f0 f9) fb))) fe)) (s 81 ej (s 157 (s 108 ea (s 99 (u 20 27 0x340d8320c6af866204622d0600e05640454064503404a344485a446084441c0403443e1c43c2843ab40303282c32c2a07028344222841e1a41a18414b541232c0460402) (s 143 (s 285 f7 (s 155 ef fa)) em))) (u 15 25 0x213a41443188830105628a84128a242446408050f921e1c3a806060b0e151c261848508860f0c1aa82430386051c04))))) eT) (s 51 (s 261 eU (s 37 (s 99 f2 (s 155 (s 143 ef (s 285 (s 78 f0 f9) fb)) fe)) (s 46 (u 20 24 0xa076cb866184621a0600805d3e05c30454104501004a10448344461043e0843a2a0300682c06c2a20424104221441e1441a1a4122040e06c0480402) (s 157 (s 108 ea (s 143 (s 99 (u 18 26 0x2836068c61219854623c174205629150a04a29120244410100a43e110f0743a240d24030280b0a42a040a0a4220b0780c1a710481c0a05010c402) (s 285 f7 (s 155 ef fa))) em)) (u 15 23 0x84e8631105d40b84158a2a104a28908100a1f243c387440d2018182c385470986121422882450286022c00))))) (s 149 (s 46 (s 157 (s 25 (u 18 19 0x612a36198446280170a05621150444e500c880300e0b03c2a11090241e09068241411048840e210203c04) eS) (u 16 22 0x413a58661462085e205c14583056245424426040643c343a38348030382c3c2a1c263c2414147c121c0e1c0a)) (s 38 (s 285 (u 16 22 0x423a206808661462105d445830562454404c24426040643c343a243610348030382c3c2aa412240e84062c04) (s 132 (u 16 18 0x423a210848661462105d3056245424426040643c343a30348030382c3c2a8412240a0c04) (u 16 20 0x410828661462305d3056245424426040643c343a20348030382c3c2a102824188412140e140a1c04))) (u 18 23 0x240688a19814624c174305609151004c41118244218100643c0d0e88438080d080300e0b03c2a240a1241805038140a810201c04))) e8))) (u 16 20 0xc1e604010342c040c1a244220604446382c643c3c2a146280300c0aa4121c0e343a245430564232)) (s 51 (s 261 eU (s 134 (s 132 (u 14 14 0x81008343000860303082c90f0c2a302a056442090c8589458) (s 25 eI (s 133 (s 154 (u 15 20 0x4069f000a211060181820a063140303814d048a0c1c3a38285150c2bc10a8415c57109a2458) (s 222 (s 323 (u 15 10 0x8142418382821598333284c2104a18c9a19bc) (u 15 15 0x18100c1a140020c060b321e1c2a182961591411284250c44330b12458)) (u 15 21 0x4040780051088300c0c405820a221e242a18c500c0e053412283070e8e0a145450ac45890de2458))) (u 17 21 0xc1e381a2b000888430600e061c0b04050c43c3a150918a00605c0a6a090f060c8745414222a1815982146458)))) (u 18 21 0xc1e3010070349300044420c1801c0c1c0b02028310f0742a091890030170283c18190e85414111506056344306458))) eD)) (u 15 18 0x1020183448005108c16243c3854318a018140a882470e860a145410ac4a09142115c)) (u 15 16 0x183c40d0a21102c105050a863140302815104860c1c3a18285150c2bb162)) (u 14 7 0xc04300082c30aa0568822104)) (u 15 17 0xc1e608040d0a21102c105050a8631403028143060e1d0c1428a8615d8ec40f0)) (u 15 18 0x1141315c18c4615ca2a1442387440d2018102c285420a0a0c1c14882430386050c00)) fh)))))))))) (s 47 (s 52 (s 46 cY (s 26 fm eM)) ev) (s 59 ec (s 46 (s 52 cY (s 51 (s 48 (s 81 (u 18 24 0x382882076191886060c2170c45411140c446111084040110f8243a280c0182c070a8242619090442211078441a19048840ec90120402) (s 157 (s 195 (s 213 (s 104 (s 26 (s 25 (s 143 (u 16 23 0x4c1e4040843e240444222c1a086084021446202c242a246280303032245a6c12243a445418561c24191e21aa2c26) (u 19 24 0x4e0809d0f8860227422108840818272010444621058430a89e31460303e064090b85e2d34c122f81c4f0e93a2a0f8562f84811141588f0fc26)) (s 99 cV e7)) (s 20 (u 17 25 0xe0a214330f18870bc1c5a3a2c1e158e8a8144422211c100e87c3c3a0c1a500c0a058542a78141d088283c141a5a092f0287808c402) (s 143 (s 108 f8 eg) ey))) (u 20 22 0xf41e300403043e304220f41a0444216860784022d4460641c1c4626003058c101645a58c121e40e1843af045434424044505c0d05c426)) (u 16 20 0x6040343e340464221c1a3060c4026446302c342a2462c030345a44124c0e645419aa20aa48666426)) eK) (u 18 22 0x404eaa0a2111881860061788454211098040610f8c43a800c0802c210a9342661088641e19068441481048b40a210112400))) (s 25 e6 (s 26 (s 99 cV e7) eN))) eT)) (s 26 (s 52 fm (s 157 (s 195 (s 51 (s 25 (s 48 (s 46 (u 20 24 0xa076cb866184621a0600805d3e05c30454104503444610442100401043e0843a2a0300682c06c2a20424104221441e1441a1a4122040e06c0480402) (s 20 (u 22 20 0x422198684620a01784845a141160be0563411501e450031110044422500d06e0323700c02f82c0bf0a87a028129090ae40a0bf01258402) (s 108 (s 143 f8 ey) eg))) e6) (s 99 cV e7)) (s 20 (u 16 23 0x28661462305e145a6458405624542040243e143a4030102c142a802824220c1e441c0c1a44161c0e5c0a14044402) (s 149 en (u 16 19 0x412a98661462305e145a645824542040243e143a4030842624220c1e441c0c1a5c0e1c0a4402)))) eK) eo)) (s 195 (s 48 (s 64 (s 76 eA (s 259 ew eO)) ez) (s 25 e6 eN)) et)))))))))) (u 15 6 0x121b0c6280619048e1d11fa)) (u 15 5 0xc6280611048e1d112c)))))
end _IS215_0
set_option maxHeartbeats 84000000 in
theorem treeOddNq64 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (h9:0≤ y)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (q3:0≤ -xr+2*P-rB∨0≤ -2+xr-2*P+rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusex0:0≤ exc)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (xrOdd:0≤rB-1)
 (first63:0≤5*k-2*l-4*s+a+o-z+18*i-4*b+2*P+2*w)
 (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB):
 0≤8*k-3*l-8*s+2*a+2*d+1*o-2*z+28*i+4*P-2*R+2*w+2*exc:=by
 by_contra! bad62
 have sepOdd0:=oddGap64 (l) (1)
 have sepOdd1:=oddGap64 (i) (0)
 have sepOdd2:=oddGap64 (d) (-1)
 have sepOdd3:=oddGap64 (4*d-1*z+i+y) (0)
 have sepOdd4:=oddGap64 (2*o+y) (1)
 have sepOdd5:=oddGap64 (o-2*P) (-1)
 have sepOdd6:=oddGap64 (z-1*i-1*y-4*P) (0)
 have sepOdd7:=oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1)
 have sepOdd8:=oddGap64 (z+i-2*yy+2*R-2*g+2*zz+y) (0)
 have sepOdd9:=oddGap64 (s) (0)
 have sepOdd10:=oddGap64 (2*m+y-4*P-4*rB) (-2)
 have sepOdd11:=oddGap64 (l) (0)
 have sepOdd12:=oddGap64 (2*a-1*o+4*R-2*g+2*yr) (0)
 have sepOdd13:=oddGap64 (3*z-3*i+2*m+y-4*P-4*rB) (1)
 have sepOdd14:=oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1)
 have sepOdd15:=oddGap64 (8*R-4*g+4*yr+y) (-4)
 have sepOdd16:=oddGap64 (2*l+8*R-4*g+4*yr+y) (-4)
 have sepOdd17:=oddGap64 (R+zz) (0)
 have sepOdd18:=oddGap64 (w+zz-4*exc) (-2)
 have sepOdd19:=oddGap64 (5*s-12*exc) (4)
 have sepOdd20:=oddGap64 (π₀+2*y-8*P-14*rB+14*exc) (-9)
 have sepOdd21:=oddGap64 (5*s-11*P-12*exc) (4)
 have sepOdd22:=oddGap64 (yr-2*zz) (0)
 have sepOdd23:=oddGap64 (w+zz-4*P-4*exc) (-1)
 have sepOdd24:=oddGap64 (k) (1)
 have sepOdd25:=oddGap64 (T) (-1)
 have sepOdd26:=oddGap64 (4*s-5*a+o+z-8*i+4*b-8*R-2*w+4*g-5*m-4*yr-2*P) (-1)
 have sepOdd27:=oddGap64 (2*l+4*s-1*a-1*o+z-8*i+4*b-2*w-5*m-2*P) (0)
 have sepOdd28:=oddGap64 (a) (1)
 have sepOdd29:=oddGap64 (w) (-1)
 have sepOdd30:=oddGap64 (b) (0)
 have sepOdd31:=oddGap64 (g₁) (0)
 have sepOdd32:=oddGap64 (yy) (0)
 have sepOdd33:=oddGap64 (exc) (0)
 have sepOdd34:=oddGap64 (d+P) (0)
 have sepOdd35:=oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0)
 have sepOdd36:=oddGap64 (2*l+4*s-1*a-1*o+z-8*i+4*b-2*w-5*m-2*P) (-1)
 have sepOdd37:=oddGap64 (o) (-1)
 have sepOdd38:=oddGap64 (P-1*exc) (-1)
 have sepOdd39:=oddGap64 (a) (0)
 have sepOdd40:=oddGap64 (l) (-1)
 have sepOdd41:=oddGap64 (R+zz) (-1)
 have sepOdd42:=oddGap64 (T+g-1*uu+2*zz) (0)
 have sepOdd43:=oddGap64 (T-1*uu+2*zz+2*P) (-1)
 have sepOdd44:=oddGap64 (4*a-1*π₀-4*uu+8*zz+8*P) (0)
 have sepOdd45:=oddGap64 (w+zz-3*exc) (-1)
 have sepOdd46:=oddGap64 (o-1*z-2*R+T+2*g-1*uu) (-1)
 have sepOdd47:=oddGap64 (z+3*i+2*m-1*π₀) (0)
 have sepOdd48:=oddGap64 (rB-1*exc) (1)
 have sepOdd49:=oddGap64 (z) (0)
 have sepOdd50:=oddGap64 (l) (-3)
 have sepOdd51:=oddGap64 (2*z+2*i-1*m+4*g₁+2*rB) (3)
 have sepOdd52:=oddGap64 (3*i+2*m-1*π₀) (-1)
 have sepOdd53:=oddGap64 (m-4*g₁-2*rB) (-3)
 have sepOdd54:=oddGap64 (T-1*P-2*exc) (-1)
 have sepOdd55:=oddGap64 (m) (0)
 have sepOdd56:=oddGap64 (k-2*exc) (0)
 have sepOdd57:=oddGap64 (m-2*exc) (0)
 have sepOdd58:=oddGap64 (P) (0)
 have sepOdd59:=oddGap64 (2*d+z-1*i+e-1*m+4*g₁) (0)
 have sepOdd60:=oddGap64 (H) (0)
 have sepOdd61:=oddGap64 (2*z+2*i+4*R-4*H-1*m+2*xr) (-1)
 have sepOdd62:=oddGap64 (8*k-3*l-8*s+2*a+2*d+o-2*z+28*i-2*R+2*w+4*P+2*exc) (-2)
 have sepOdd63:=oddGap64 (7*k-3*l-6*s-1*d+2*o+24*i-2*R+2*H+2*w+3*P) (0)
 have sepOdd64:=oddGap64 (rC) (0)
 have sepOdd65:=oddGap64 (H) (-1)
 have sepOdd66:=oddGap64 (a-1*z) (0)
 have sepOdd67:=oddGap64 (d-1*P) (-1)
 have sepOdd68:=oddGap64 (s+T+g₁) (-1)
 have sepOdd69:=oddGap64 (w+yr-1*zz) (-1)
 have sepOdd70:=oddGap64 (k+2*i-1*m) (0)
 have sepOdd71:=oddGap64 (4*T+π₀) (-1)
 have sepOdd72:=oddGap64 (4*i-1*e+4*m-1*π₀) (0)
 have sepOdd73:=oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1)
 have sepOdd74:=oddGap64 (P) (1)
 have sepOdd75:=oddGap64 (s) (3)
 have sepOdd76:=oddGap64 (k-8*P) (-7)
 have sepOdd77:=oddGap64 (R+yr-1*zz) (-6)
 have sepOdd78:=oddGap64 (s) (4)
 have sepOdd79:=oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-2)
 have sepOdd80:=oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0)
 have sepOdd81:=oddGap64 (w+uu+rB) (0)
 have sepOdd82:=oddGap64 (d) (0)
 have sepOdd83:=oddGap64 (yr-1*uu) (0)
 have sepOdd84:=oddGap64 (k-1*m) (0)
 have sepOdd85:=oddGap64 (4*m-1*π₀) (0)
 have sepOdd86:=oddGap64 (R-1*g₁) (0)
 have sepOdd87:=oddGap64 (xr) (-2)
 have sepOdd88:=oddGap64 (R-1*g₁-1*rB) (-2)
 have sepOdd89:=oddGap64 (d-1*o+z+R-1*g+2*g₁) (0)
 have sepOdd90:=oddGap64 (l-2*g₁) (3)
 have sepOdd91:=oddGap64 (s-3*g₁) (4)
 have sepOdd92:=oddGap64 (a) (3)
 have sepOdd93:=oddGap64 (o) (0)
 have sepOdd94:=oddGap64 (P+rB-2*exc) (0)
 have sepOdd95:=oddGap64 (k-2*a-4*g₁-2*rB) (-5)
 have sepOdd96:=oddGap64 (3*l+8*s-2*a-2*d-1*o+2*z-12*i+2*R-2*w-8*m-4*P-2*exc) (1)
 have sepOdd97:=oddGap64 (T) (-4)
 have sepOdd98:=oddGap64 (s+2*y-2*g₁+6*P-1*exc) (6)
 have sepOdd99:=oddGap64 (T) (-3)
 have sepOdd100:=oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1)
 have sepOdd101:=oddGap64 (3*k-11*m+2*π₀) (-1)
 have sepOdd102:=oddGap64 (d-1*R+T+g-1*uu+2*g₁) (0)
 have sepOdd103:=oddGap64 (d-1*R+T+g-1*uu+2*g₁) (-1)
 have sepOdd104:=oddGap64 (e) (0)
 have sepOdd105:=oddGap64 (a+d-1*o+R-1*g+2*g₁) (0)
 have sepOdd106:=oddGap64 (s-3*g₁) (0)
 have sepOdd107:=oddGap64 (R-1*g₁) (-1)
 have sepOdd108:=oddGap64 (w) (-2)
 have sepOdd109:=oddGap64 (m-4*g₁) (2)
 have sepOdd110:=oddGap64 (l+2*yr-2*g₁+3*P) (-2)
 have sepOdd111:=oddGap64 (4*s+6*uu-12*g₁+P+rB-1*exc) (2)
 have sepOdd112:=oddGap64 (2*o+4*g-3*m) (0)
 have sepOdd113:=oddGap64 (2*R-1*T-2*g+uu-2*P) (-2)
 have sepOdd114:=oddGap64 (g₁+5*P-1*exc) (0)
 have sepOdd115:=oddGap64 (e+y+4*P) (1)
 have sepOdd116:=oddGap64 (2*z+2*i-1*m+4*g₁+2*rB) (4)
 have sepOdd117:=oddGap64 (s-2*g₁+6*P-1*exc) (1)
 have sepOdd118:=oddGap64 (i+y) (0)
 have sepOdd119:=oddGap64 (T+4*g₁-1*P) (-3)
 have sepOdd120:=oddGap64 (m-4*g₁-2*P) (0)
 have sepOdd121:=oddGap64 (π₀-16*g₁+4*P) (6)
 have sepOdd122:=oddGap64 (k-4*g₁-10*P) (-2)
 have sepOdd123:=oddGap64 (28*P-1*exc) (0)
 have sepOdd124:=oddGap64 (yr) (-1)
 have sepOdd125:=oddGap64 (yr) (-2)
 have sepOdd126:=oddGap64 (xr) (1)
 have sepOdd127:=oddGap64 (yr) (0)
 have sepOdd128:=oddGap64 (a+2*d-1*i+e-1*m+4*g₁) (1)
 have sepOdd129:=oddGap64 (2*d+z-1*i+e-1*m+4*g₁) (2)
 have sepOdd130:=oddGap64 (o+z-1*i+e-1*m+4*g₁) (2)
 have sepOdd131:=oddGap64 (R-1*g+zz-2*P) (-1)
 have sepOdd132:=oddGap64 (4*d+i+y) (1)
 have sepOdd133:=oddGap64 (i-2*yy+2*R-2*g+2*zz+y) (-1)
 have sepOdd134:=oddGap64 (i+4*R-2*T-4*g+2*uu+y) (-1)
 have sepOdd135:=oddGap64 (z-1*i-1*y-4*P) (-1)
 have sepOdd136:=oddGap64 (y+4*P) (0)
 have sepOdd137:=oddGap64 (i+4*P) (0)
 have sepOdd138:=oddGap64 (i+4*R-2*T-4*g+2*uu+y) (-2)
 have sepOdd139:=oddGap64 (z+i+4*R-2*T-4*g+2*uu+y) (-1)
 have sepOdd140:=oddGap64 (o-1*z-2*R+T+2*g-1*uu) (0)
 have sepOdd141:=oddGap64 (2*l+3*z+i+8*R-4*g+4*yr+y) (-1)
 have sepOdd142:=oddGap64 (4*d-1*z+i+y) (-1)
 have sepOdd143:=oddGap64 (rB) (0)
 have sepOdd144:=oddGap64 (w) (0)
 have sepOdd145:=oddGap64 (R) (0)
 have sepOdd146:=oddGap64 (g) (0)
 have sepOdd147:=oddGap64 (g₁-2*P-2*exc) (-1)
 have sepOdd148:=oddGap64 (y+4*P) (1)
 have sepOdd149:=oddGap64 (2*o+i+y) (1)
 have sepOdd150:=oddGap64 (zz-2*g₁-1*P) (-1)
 have sepOdd151:=oddGap64 (o-2*z-2*R+2*g-4*g₁) (0)
 have sepOdd152:=oddGap64 (g-3*exc) (1)
 have sepOdd153:=oddGap64 (m-4*exc) (0)
 have sepOdd154:=oddGap64 (rB-2*exc) (1)
 have sepOdd155:=oddGap64 (yr-1*zz+y+7*P+rB-1*exc) (1)
 have sepOdd156:=oddGap64 (m+2*y+4*P-2*rB) (1)
 have sepOdd157:=oddGap64 (s+yr-1*zz+4*y+16*P-2*exc) (4)
 have sepOdd158:=oddGap64 (3*i-2*m-1*y+4*P+4*rB) (1)
 have sepOdd159:=oddGap64 (3*z-3*i+2*m+y-4*P-4*rB) (2)
 have sepOdd160:=oddGap64 (yr-1*zz+2*y+9*P+exc) (2)
 have sepOdd161:=oddGap64 (2*yr-1*zz+6*y+25*P-2*exc) (5)
 have sepOdd162:=oddGap64 (T-3*yr+3*zz-15*y-65*P+exc) (-16)
 have sepOdd163:=oddGap64 (z+i-2*yy+2*R-2*g+2*zz+y) (-1)
 have sepOdd164:=oddGap64 (k-2*d+2*z-2*P-2*rB) (1)
 have sepOdd165:=oddGap64 (4*l+10*s-1*a-4*d+z-25*i+8*b+2*R-1*T-2*w-12*m-4*P) (-1)
 have sepOdd166:=oddGap64 (w+2*g+2*m+3*yr-5*zz+2*y+15*P-3*exc) (5)
 have sepOdd167:=oddGap64 (2*z-2*i+m-4*P-2*rB) (-1)
 have sepOdd168:=oddGap64 (s) (1)
 have sepOdd169:=oddGap64 (3*l+6*s+d-2*o-10*i+2*R-2*H-2*w-7*m-3*P) (-1)
 have sepOdd170:=oddGap64 (g+P) (0)
 have sepOdd171:=oddGap64 (g) (-1)
 have sepOdd172:=oddGap64 (a+2*d-1*i+e-1*m+4*g₁) (0)
 have sepOdd173:=oddGap64 (l-1*xr+2*yr-2*zz+2*P) (-2)
 have sepOdd174:=oddGap64 (s-1*P-1*exc) (3)
 have sepOdd175:=oddGap64 (2*R-2*g₁+2*P-1*rB) (-1)
 have sepOdd176:=oddGap64 (w+yr+rB) (0)
 have sepOdd177:=oddGap64 (4*l+2*m-1*π₀-4*xr+8*yr-4*uu) (0)
 have sepOdd178:=oddGap64 (8*l-1*π₀-8*xr+16*yr-8*uu) (1)
 have sepOdd179:=oddGap64 (l-2*g₁) (-1)
 have sepOdd180:=oddGap64 (l-2*g₁) (0)
 have sepOdd181:=oddGap64 (o+z-1*i+e-1*m+4*g₁) (-1)
 have sepOdd182:=oddGap64 (i+4*P) (1)
 have sepOdd183:=oddGap64 (l-2*g₁) (1)
 have sepOdd184:=oddGap64 (2*a-1*o+4*R-2*g+2*yr+2*g₁) (-2)
 have sepOdd185:=oddGap64 (uu-4*P+2*rB-2*exc) (1)
 have sepOdd186:=oddGap64 (uu) (-1)
 have sepOdd187:=oddGap64 (w+2*P) (0)
 have sepOdd188:=oddGap64 (k-4*g₁) (2)
 have sepOdd189:=oddGap64 (2*z+2*i-1*m+4*g₁+2*rB) (2)
 have sepOdd190:=oddGap64 (s-3*g₁) (2)
 have sepOdd191:=oddGap64 (z+2*R-1*T-2*g+uu-2*P) (1)
 have sepOdd192:=oddGap64 (2*R+uu-2*g₁-1*P) (-1)
 have sepOdd193:=oddGap64 (z) (-1)
 have sepOdd194:=oddGap64 (xr-1*uu) (2)
 have sepOdd195:=oddGap64 (exc) (1)
 have sepOdd196:=oddGap64 (yr) (1)
 have sepOdd197:=oddGap64 (w+yr+rB) (1)
 have sepOdd198:=oddGap64 (2*R+uu-2*g₁-1*P) (-2)
 have sepOdd199:=oddGap64 (2*R+xr-2*g₁-1*P) (0)
 have sepOdd200:=oddGap64 (l-1*xr+2*yr-1*uu-2*g₁-1*P) (-2)
 have sepOdd201:=oddGap64 (l-1*o+2*z+4*R-2*g+2*yr) (-2)
 have sepOdd202:=oddGap64 (2*g-6*g₁-1*P) (2)
 have sepOdd203:=oddGap64 (d-1*o-1*z+2*i-3*R+8*H+4*T+w-3*g+6*m-4*xr+3*yr+4*g₁+2*P+exc) (-1)
 have sepOdd204:=oddGap64 (4*g-3*m+4*P) (-1)
 have sepOdd205:=oddGap64 (4*R+2*uu-4*g₁+P-3*rB) (-1)
 have sepOdd206:=oddGap64 (k-1*m) (-1)
 have sepOdd207:=oddGap64 (e-4*m+π₀) (-1)
 have sepOdd208:=oddGap64 (xr-1*uu) (1)
 have sepOdd209:=oddGap64 (a-1*d+2*i-4*b+3*R+w-1*g+m+yr-1*exc) (0)
 have sepOdd210:=oddGap64 (uu) (0)
 have sepOdd211:=oddGap64 (T+m-1*uu) (-1)
 have sepOdd212:=oddGap64 (R-1*g₁+P) (-2)
 have sepOdd213:=oddGap64 (4*H-2*T-4*g+m-2*xr+2*uu+y) (1)
 have sepOdd214:=oddGap64 (z+3*i+4*R-4*g+2*m+y) (-1)
 have sepOdd215:=oddGap64 (2*l+3*z+i+8*R-4*g+4*yr+y) (0)
 have sepOdd216:=oddGap64 (s-3*g₁) (-1)
 have sepOdd217:=oddGap64 (i+4*R-4*g+y+8*g₁) (-1)
 have sepOdd218:=oddGap64 (i+4*R-4*g+y+8*g₁) (-2)
 have sepOdd219:=oddGap64 (z+3*i+4*R-4*g+2*m+y) (0)
 have sepOdd220:=oddGap64 (d-1*o+z+R-1*g+2*g₁) (-1)
 have sepOdd221:=oddGap64 (6*s+o-6*z-10*i-10*R-2*H-2*w+6*g-7*m-6*yr-4*P) (1)
 have sepOdd222:=oddGap64 (11*z+21*i+20*R+4*H+12*T+4*w-12*g+14*m+12*yr+y+12*g₁+8*P) (-2)
 have sepOdd223:=oddGap64 (T+4*g₁-2*P) (-2)
 have sepOdd224:=oddGap64 (z+i+2*R-2*g+y+4*g₁-2*P) (0)
 have sepOdd225:=oddGap64 (6*a-1*d-1*o+10*i+10*R+2*H+6*T+2*w-6*g+7*m+6*yr+6*g₁+3*P) (-2)
 have sepOdd226:=oddGap64 (6*s+d+o-6*z-10*i-10*R-2*H-2*w+6*g-7*m-6*yr-3*P) (0)
 have sepOdd227:=oddGap64 (2*o-2*z-2*i-4*R+m+2*y-4*P) (1)
 have sepOdd228:=oddGap64 (z+3*i+4*R-1*m-1*y+4*P) (-2)
 have sepOdd229:=oddGap64 (zz-2*g₁+P) (0)
 have sepOdd230:=oddGap64 (5*d-1*o-3*z-2*i-5*R-4*H-1*w+3*g-2*m-3*yr+3*exc) (-2)
 have sepOdd231:=oddGap64 (R-1*g₁+P) (0)
 have sepOdd232:=oddGap64 (o+z-1*i+e-1*m+4*g₁) (0)
 have sepOdd233:=oddGap64 (g-3*g₁+P) (1)
 have sepOdd234:=oddGap64 (i+H) (0)
 have sepOdd235:=oddGap64 (R-1*g₁+P) (-1)
 have sepOdd236:=oddGap64 (2*o-1*z+i+y) (0)
 have sepOdd237:=oddGap64 (z-1*i-1*y) (-1)
 have sepOdd238:=oddGap64 (4*H-2*T-4*g+m-2*xr+2*uu+y) (2)
 have sepOdd239:=oddGap64 (g-3*g₁+P) (-1)
 have sepOdd240:=oddGap64 (2*d-2*R+T+2*g-1*uu) (0)
 have sepOdd241:=oddGap64 (s-1*e-1*m+uu+g₁) (-1)
 have sepOdd242:=oddGap64 (7*o-2*z+12*i-6*R+8*T+2*w+10*g-8*e+6*yr+8*g₁+4*P+2*exc) (-3)
 have sepOdd243:=oddGap64 (o-2*R+T+2*g-1*uu) (-1)
 have sepOdd244:=oddGap64 (yr+rB) (0)
 have sepOdd245:=oddGap64 (uu+rB) (0)
 have sepOdd246:=oddGap64 (4*s-1*π₀+4*uu+4*g₁) (0)
 have sepOdd247:=oddGap64 (4*e+4*m-1*π₀) (0)
 have sepOdd248:=oddGap64 (8*s-7*o+2*z-12*i+6*R-8*T-2*w-10*g-8*m-6*yr+8*uu-4*P-2*exc) (2)
 have sepOdd249:=oddGap64 (7*o-2*z+12*i-6*R+16*T+2*w+10*g+8*m+6*yr-8*uu+8*g₁+4*P+2*exc) (-3)
 have sepOdd250:=oddGap64 (d+3*o-1*z+6*i-3*R+4*T+w+5*g+4*m-1*π₀+3*yr+4*g₁+2*P+exc) (0)
 have sepOdd251:=oddGap64 (8*R+T+2*w-4*g+12*e+8*m-2*π₀+6*yr+7*uu+8*g₁+4*P+2*exc) (0)
 have sepOdd252:=oddGap64 (s-1*m+uu+g₁) (1)
 have sepOdd253:=oddGap64 (4*a+d-1*o-1*z+6*i+5*R+w-3*g+3*yr+4*uu+4*g₁+2*P+exc) (3)
 have sepOdd254:=oddGap64 (7*o-2*z+12*i-6*R+8*T+2*w+10*g-8*e+6*yr+8*g₁+4*P+2*exc) (-2)
 have sepOdd255:=oddGap64 (5*z+12*i+8*R+T+2*w-4*g+6*yr+7*uu+8*g₁+4*P+2*exc) (6)
 have sepOdd256:=oddGap64 (4*e+4*m-1*π₀) (1)
 have sepOdd257:=oddGap64 (l+o+2*T+2*g+2*yr-2*uu) (-1)
 have sepOdd258:=oddGap64 (k+2*e-1*m) (0)
 have sepOdd259:=oddGap64 (o-1*m+3*yr+4*uu+2*P+exc) (0)
 have sepOdd260:=oddGap64 (z-1*i-1*R+g-1*P-1*rB) (-2)
 have sepOdd261:=oddGap64 (4*d+2*i-4*H+2*T+4*g-1*m+2*xr-2*uu) (-2)
 have sepOdd262:=oddGap64 (2*o-4*H+2*T+4*g+2*e-1*m+2*xr-2*uu) (-1)
 have sepOdd263:=oddGap64 (4*H-4*g+2*e+m-2*xr+4*P) (1)
 have sepOdd264:=oddGap64 (4*k-1*π₀) (-1)
 have sepOdd265:=oddGap64 (3*s+m-1*π₀+3*uu+3*g₁) (0)
 have sepOdd266:=oddGap64 (d) (3)
 have sepOdd267:=oddGap64 (R-1*g₁+P) (2)
 have sepOdd268:=oddGap64 (rB) (1)
 have sepOdd269:=oddGap64 (y) (1)
 have sepOdd270:=oddGap64 (y) (0)
 have sepOdd271:=oddGap64 (d) (1)
 have sepOdd272:=oddGap64 (R-1*g₁+P) (1)
 have sepOdd273:=oddGap64 (g-3*g₁+P) (2)
 have sepOdd274:=oddGap64 (g-3*g₁+P) (5)
 have sepOdd275:=oddGap64 (i-1*e) (-1)
 have sepOdd276:=oddGap64 (yr-1*zz) (0)
 have sepOdd277:=oddGap64 (a-1*o-1*yy+R-1*g+zz) (0)
 have sepOdd278:=oddGap64 (5*a-1*o-1*z+8*i-4*b+8*R+4*T+2*w-4*g+5*m+4*yr+4*g₁+2*P) (-1)
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf z) (.leaf i)))) (.branch 12 (.branch 10 (.branch 9 (.leaf b) (.leaf yy)) (.branch 11 (.leaf R) (.leaf H))) (.branch 14 (.branch 13 (.leaf T) (.leaf w)) (.branch 15 (.leaf g) (.leaf e))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 22 (.branch 21 (.leaf uu) (.leaf zz)) (.branch 23 (.leaf y) (.leaf g₁)))) (.branch 28 (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))) (.branch 30 (.branch 29 (.leaf rC) (.leaf rD)) (.branch 31 (.leaf rE) (.leaf exc))))))
  _IS215_0._t
  _IS215_0._p
  ⟨⟨⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,⟨j,c3⟩⟩⟩,⟨⟨d9,a0⟩,⟨h3,⟨e2,h⟩⟩⟩⟩,⟨⟨⟨p,e7⟩,⟨h9,⟨I,a5⟩⟩⟩,⟨⟨A,a1⟩,⟨G,⟨q,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨b0,b8⟩,⟨a8,⟨c1,c⟩⟩⟩,⟨⟨c0,D⟩,⟨b1,⟨a7,n⟩⟩⟩⟩,⟨⟨⟨b3,E⟩,⟨C,⟨M,Xh⟩⟩⟩,⟨⟨W,⟨U,v⟩⟩,⟨q3,⟨old62,score62⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨plusaug20,plusex0⟩,⟨pluspolar62,⟨xrOdd,first63⟩⟩⟩,⟨⟨B,Q9⟩,⟨U4,⟨bad62,sepOdd0⟩⟩⟩⟩,⟨⟨⟨sepOdd1,sepOdd2⟩,⟨sepOdd3,⟨sepOdd4,sepOdd5⟩⟩⟩,⟨⟨sepOdd6,sepOdd7⟩,⟨sepOdd8,⟨sepOdd9,sepOdd10⟩⟩⟩⟩⟩,⟨⟨⟨⟨sepOdd11,sepOdd12⟩,⟨sepOdd13,⟨sepOdd14,sepOdd15⟩⟩⟩,⟨⟨sepOdd16,sepOdd17⟩,⟨sepOdd18,⟨sepOdd19,sepOdd20⟩⟩⟩⟩,⟨⟨⟨sepOdd21,sepOdd22⟩,⟨sepOdd23,⟨sepOdd24,sepOdd25⟩⟩⟩,⟨⟨sepOdd26,⟨sepOdd27,sepOdd28⟩⟩,⟨sepOdd29,⟨sepOdd30,sepOdd31⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨sepOdd32,sepOdd33⟩,⟨sepOdd34,⟨sepOdd35,sepOdd36⟩⟩⟩,⟨⟨sepOdd37,sepOdd38⟩,⟨sepOdd39,⟨sepOdd40,sepOdd41⟩⟩⟩⟩,⟨⟨⟨sepOdd42,sepOdd43⟩,⟨sepOdd44,⟨sepOdd45,sepOdd46⟩⟩⟩,⟨⟨sepOdd47,sepOdd48⟩,⟨sepOdd49,⟨sepOdd50,sepOdd51⟩⟩⟩⟩⟩,⟨⟨⟨⟨sepOdd52,sepOdd53⟩,⟨sepOdd54,⟨sepOdd55,sepOdd56⟩⟩⟩,⟨⟨sepOdd57,sepOdd58⟩,⟨sepOdd59,⟨sepOdd60,sepOdd61⟩⟩⟩⟩,⟨⟨⟨sepOdd62,sepOdd63⟩,⟨sepOdd64,⟨sepOdd65,sepOdd66⟩⟩⟩,⟨⟨sepOdd67,⟨sepOdd68,sepOdd69⟩⟩,⟨sepOdd70,⟨sepOdd71,sepOdd72⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨sepOdd73,sepOdd74⟩,⟨sepOdd75,⟨sepOdd76,sepOdd77⟩⟩⟩,⟨⟨sepOdd78,sepOdd79⟩,⟨sepOdd80,⟨sepOdd81,sepOdd82⟩⟩⟩⟩,⟨⟨⟨sepOdd83,sepOdd84⟩,⟨sepOdd85,⟨sepOdd86,sepOdd87⟩⟩⟩,⟨⟨sepOdd88,sepOdd89⟩,⟨sepOdd90,⟨sepOdd91,sepOdd92⟩⟩⟩⟩⟩,⟨⟨⟨⟨sepOdd93,sepOdd94⟩,⟨sepOdd95,⟨sepOdd96,sepOdd97⟩⟩⟩,⟨⟨sepOdd98,sepOdd99⟩,⟨sepOdd100,⟨sepOdd101,sepOdd102⟩⟩⟩⟩,⟨⟨⟨sepOdd103,sepOdd104⟩,⟨sepOdd105,⟨sepOdd106,sepOdd107⟩⟩⟩,⟨⟨sepOdd108,⟨sepOdd109,sepOdd110⟩⟩,⟨sepOdd111,⟨sepOdd112,sepOdd113⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨sepOdd114,sepOdd115⟩,⟨sepOdd116,⟨sepOdd117,sepOdd118⟩⟩⟩,⟨⟨sepOdd119,sepOdd120⟩,⟨sepOdd121,⟨sepOdd122,sepOdd123⟩⟩⟩⟩,⟨⟨⟨sepOdd124,sepOdd125⟩,⟨sepOdd126,⟨sepOdd127,sepOdd128⟩⟩⟩,⟨⟨sepOdd129,sepOdd130⟩,⟨sepOdd131,⟨sepOdd132,sepOdd133⟩⟩⟩⟩⟩,⟨⟨⟨⟨sepOdd134,sepOdd135⟩,⟨sepOdd136,⟨sepOdd137,sepOdd138⟩⟩⟩,⟨⟨sepOdd139,sepOdd140⟩,⟨sepOdd141,⟨sepOdd142,sepOdd143⟩⟩⟩⟩,⟨⟨⟨sepOdd144,sepOdd145⟩,⟨sepOdd146,⟨sepOdd147,sepOdd148⟩⟩⟩,⟨⟨sepOdd149,⟨sepOdd150,sepOdd151⟩⟩,⟨sepOdd152,⟨sepOdd153,sepOdd154⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨sepOdd155,sepOdd156⟩,⟨sepOdd157,⟨sepOdd158,sepOdd159⟩⟩⟩,⟨⟨sepOdd160,sepOdd161⟩,⟨sepOdd162,⟨sepOdd163,sepOdd164⟩⟩⟩⟩,⟨⟨⟨sepOdd165,sepOdd166⟩,⟨sepOdd167,⟨sepOdd168,sepOdd169⟩⟩⟩,⟨⟨sepOdd170,sepOdd171⟩,⟨sepOdd172,⟨sepOdd173,sepOdd174⟩⟩⟩⟩⟩,⟨⟨⟨⟨sepOdd175,sepOdd176⟩,⟨sepOdd177,⟨sepOdd178,sepOdd179⟩⟩⟩,⟨⟨sepOdd180,sepOdd181⟩,⟨sepOdd182,⟨sepOdd183,sepOdd184⟩⟩⟩⟩,⟨⟨⟨sepOdd185,sepOdd186⟩,⟨sepOdd187,⟨sepOdd188,sepOdd189⟩⟩⟩,⟨⟨sepOdd190,⟨sepOdd191,sepOdd192⟩⟩,⟨sepOdd193,⟨sepOdd194,sepOdd195⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨sepOdd196,sepOdd197⟩,⟨sepOdd198,⟨sepOdd199,sepOdd200⟩⟩⟩,⟨⟨sepOdd201,sepOdd202⟩,⟨sepOdd203,⟨sepOdd204,sepOdd205⟩⟩⟩⟩,⟨⟨⟨sepOdd206,sepOdd207⟩,⟨sepOdd208,⟨sepOdd209,sepOdd210⟩⟩⟩,⟨⟨sepOdd211,sepOdd212⟩,⟨sepOdd213,⟨sepOdd214,sepOdd215⟩⟩⟩⟩⟩,⟨⟨⟨⟨sepOdd216,sepOdd217⟩,⟨sepOdd218,⟨sepOdd219,sepOdd220⟩⟩⟩,⟨⟨sepOdd221,sepOdd222⟩,⟨sepOdd223,⟨sepOdd224,sepOdd225⟩⟩⟩⟩,⟨⟨⟨sepOdd226,sepOdd227⟩,⟨sepOdd228,⟨sepOdd229,sepOdd230⟩⟩⟩,⟨⟨sepOdd231,⟨sepOdd232,sepOdd233⟩⟩,⟨sepOdd234,⟨sepOdd235,sepOdd236⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨sepOdd237,sepOdd238⟩,⟨sepOdd239,⟨sepOdd240,sepOdd241⟩⟩⟩,⟨⟨sepOdd242,sepOdd243⟩,⟨sepOdd244,⟨sepOdd245,sepOdd246⟩⟩⟩⟩,⟨⟨⟨sepOdd247,sepOdd248⟩,⟨sepOdd249,⟨sepOdd250,sepOdd251⟩⟩⟩,⟨⟨sepOdd252,⟨sepOdd253,sepOdd254⟩⟩,⟨sepOdd255,⟨sepOdd256,sepOdd257⟩⟩⟩⟩⟩,⟨⟨⟨⟨sepOdd258,sepOdd259⟩,⟨sepOdd260,⟨sepOdd261,sepOdd262⟩⟩⟩,⟨⟨sepOdd263,sepOdd264⟩,⟨sepOdd265,⟨sepOdd266,sepOdd267⟩⟩⟩⟩,⟨⟨⟨sepOdd268,sepOdd269⟩,⟨sepOdd270,⟨sepOdd271,sepOdd272⟩⟩⟩,⟨⟨sepOdd273,⟨sepOdd274,sepOdd275⟩⟩,⟨sepOdd276,⟨sepOdd277,sepOdd278⟩⟩⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
