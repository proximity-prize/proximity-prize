import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem quarticCash60 (t n m v b u z i a J τ tags ℓ hG limit l o:ℤ)
  (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<285247000000)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jt:J≤ z) (ln:0≤ l) (lm:l≤ n) (gn:0≤ limit) (hp:0≤ hG)
  (ql:ℓ≤l+9) (qn:ℓ≤ n)
  (cap:12*b+3*u+18*z+18*i+2*a+11*v+5*J+5*hG≤7*t-2097166+8*(n+m))
  (wide:12*b+3*u+18*z+18*i+2*a+10*v+o+5*J+5*hG≤7*t-2097166+8*(n+m))
  (on0:0≤o) (hz0:hG≤z) (rl:limit≤b) (ml:0≤ℓ) (tn:0≤tags) (jm:J≤m) (sh:1000*t+1310*(2*n+m)≤312578000+1197*v)
  (sh41:1000*t+1289*(2*n+m)≤311701000+1210*v)
  (du:u≤ b) (jG:J≤ hG)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<289252000000)
  (dτ:τ+4*z+4*i+a≤ t)
  (bad:820250000*n+1400000000*(z-hG)+5100000000000+12000000000*limit+2580250000*J≤
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
    8100000000*(1521+l+J))
  (gate:(100000000*t+138335700*n+129265986*m+251252546*J+160575523*z+176831448*i+81673*(6262*l)≤
   31188426638301+120384272*v∧b≤36) ∨
   (100000000*t+138335700*n+129265986*m+218885834*J+148448064*z+159130331*i+81673*(6262*l)≤
   31188426638301+120384272*v∧limit=b) ∨
   (236000≤t∧36≤ b∧100000000*t+138335700*n+129265986*m+251252546*J+160575523*z+176831448*i+
   81673*(6262*l+7540*b-6032*limit)≤ 31188426638301+120384272*v+3212444070+456493694*b) ∨
   (t≤236000∧36≤ b∧100000000*t+138335700*n+129265986*m+251252546*J+160575523*z+176831448*i+
   81673*(6262*l+7540*b-6032*limit)≤ 31188426638301+120384272*v+3212444070+456493694*b)):
  218500≤t∧t≤346000∧b≤7100∧z≤3500∧i≤3400∧b+z≤7100∧4*b+17*z+13*i+191500≤t∧
  4374294345+38900*v+4850*o+419875*i+285442*b+54248*u+
    466925*z+63848*hG+212100*ℓ+216596*J<19027*t+17054*m+401784*limit+15758*n∧
  21*(ℓ+J)+8*(u+z)+2*z+4≤94000∧
  21*(ℓ+J)+8*(u+z)+2*z+4+t+4*n+2*m+2*J+4*b+u+z≤428000∧
  7203900+4*n+2*m+2*J+4*b+u+z≤7149380+t:=by
  rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
  all_goals refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
