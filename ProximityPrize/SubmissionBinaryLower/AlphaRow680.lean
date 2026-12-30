import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem LST (p:Rows) (bs:0<=b/\b<=i)
  (g0:0<=g) (gg:g=G) (yy:y=j)
  (AcL:e=1 ->y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->Z=1 ->2<=k):
  0<=15*k-20*Z+3*a+6*d+2*o-a%2+50*i-2*b:=by
 have si:=p.site
 have hm:=p.Sk
 have hu:=p.AD6
 have kd:=p.oA
 have hl:=p.ADp
 have ha:=p.leading
 have hh:=p.middle
 have hy:=p.source
 have hj:=p.ABq
 have ho:=p.Zd
 have hf:=p.factor
 have hθ:=p.tX
 have hq:=p.ADu
 have den:=p.Px
 have OJ:=p.polar
 have pl:=p.AEc
 have ADK:=p.AJY
 have hp:=p.Uu
 have ft:=p.mX
 have zz:=p.AFy
 clear p
 subst G j
 clear hj par rel hl
 rcases (show (i=0/\e=0/\b=0)\/(i=0/\e=1/\b=0)\/(i=1/\e=1/\b=0)\/(i=1/\e=1/\b=1) by clear * - si bs; omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
  (rcases (show y=0\/y=1 by clear * - hy; omega) with rfl|rfl <;> grind (splits:=25) -ring)
end
