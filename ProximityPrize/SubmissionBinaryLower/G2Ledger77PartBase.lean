import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ledger77
/-- The arithmetic projection of the two pole ledger bounds. The extra cost is
    zero for the old marks and 18,000,000 per nonpilot for the 44,000 marks. -/
structure Cost (t n m v db dt du ix back j l g boost cut q h ds Y F E extra : ℚ) : Prop where
 sDeg:ds+g<=db
 qDeg:q+cut<=dt
 sl:h<=4*ix
 cut0:0<=cut
 bt:boost<=50*cut
 j0:0<=j
 l0:0<=l
 spend:F+20000000*(back-du-9*dt)+100000000*(20*db+9*du+19*dt+6*q+9*h)
  + 3870250000*n+1420000000*m+2580250000*j<=
  100000000*(4*(t+5242874)+5*(t+4194300)-20*1048575+20*ix)
  + 3870250000*2097152+3229750000*v+extra*(m-j)
 earn:10000*(t+4194300+4*(ds+dt+ix))+40500*Y+9500*v<=
  E+10000*(4*db+du+4*dt+q+h)
/-- The unrounded result of centering the three groups. The third group
    can earn a further square when its two local multiplicities are at most one. -/
def bill (n m v db dt ix j l ds Y F E p a mark gain:ℚ):ℚ:=
 (100+p)^2*F+100000000000000*(1048575+2*ds+dt+ix-db)-20000000*(100+p)*E
 -(2*(100+p)*a*70500-a^2)*(2097152-n-m-v)
 -(2*(100+p)*a*mark-a^2)*(m-j)
 -(2*(100+p)*a*100000-a^2+gain)*v
 +20000000*a*Y+(81000000000000-600000000000*p-20000000*(a-70500*p))*(Y-1476740+l+j)
/-- A strict upper bound on the centered bill is a possible way to settle
    a failed row. This is a conclusion and requires a separate counting argument. -/
def Below (n m v db dt ix j l ds Y F E p a mark gain ce slope:ℚ):Prop:=
 bill n m v db dt ix j l ds Y F E p a mark gain < 1000000000000*ce-1000000000*slope*(n+m+v)
theorem both {A B C:Prop} (x:A\/C) (y:B\/C):A/\B\/C:=by
 rcases x with a | c
 ·exact y.imp_left (And.intro a)
 exact .inr c
/-- A level failure identifies a definite offset and a deficit on that same
    book. The two offsets are precisely the diagonal shifts used in the windows. -/
def Under (n m v db dt ix j l ds Y F E mark ce slope:ℚ) (kind:ℕ):Prop:=
 ∃ p a:ℚ,2 ≤ p/\p ≤ 22/\(a=70500*p\/a=70500*p+8000)/\
  Below n m v db dt ix j l ds Y F E p a mark
   (if kind=0 then 0 else (100000*p-a)^2) ce slope
end ProximityPrize.SubmissionBinaryLower.Ledger77
end
