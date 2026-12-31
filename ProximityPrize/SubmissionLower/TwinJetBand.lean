import ProximityPrize.SubmissionLower.TwinJetWindows
import ProximityPrize.SubmissionLower.JetFund1091
import ProximityPrize.SubmissionLower.UpperSingleSheet
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
def Sheet.doubleTest(s:Sheet)(k:Info):=
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 s.upperSingleQuadPage k (Affine.lane k.lane) s.fast &&
 s.quadPrice k s.fast 5 6 &&
 (if k.r=3 then s.quadPrice k s.fast 5 7 else true)

def Sheet.doubleCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.doubleTest k && decide (k.u=7∧s.cut=0) &&
 x.doubleQuad (k.tallFund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c

def DoubleCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.doubleCheck k g x=true

def doubleScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.doubleCheck k g x && doubleScan k g (x.upper+1) j rest


theorem DoubleCovered.join(ha:DoubleCovered k g i j)(hb:DoubleCovered k g j l):DoubleCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

end Aster71.Step14
