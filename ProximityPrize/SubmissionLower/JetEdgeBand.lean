import ProximityPrize.SubmissionLower.SingleBand
import ProximityPrize.SubmissionLower.MixedBand
import ProximityPrize.SubmissionLower.TwinJetWitnessBand
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
def Sheet.edgeTailCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 decide (0<s.cut) && s.singleCheck k g x

def EdgeTailCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.edgeTailCheck k g x=true

def edgeTailScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.edgeTailCheck k g x && edgeTailScan k g (x.upper+1) j rest

theorem edgeTailScanned{xs:List (Sheet×Window)}(hx:edgeTailScan k g i j xs=true):
  EdgeTailCovered k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[edgeTailScan,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  obtain⟨s,x⟩:=x
  rw[edgeTailScan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
  exact ih hx.2 (by omega)

theorem EdgeTailCovered.join(ha:EdgeTailCovered k g i j)(hb:EdgeTailCovered k g j l):EdgeTailCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

structure EdgeLine where
 hi:ℕ
 level:ℕ
 stride:ℕ
 charge:ℕ

def edgeList(s:Sheet)(y:ℕ):ℕ→ List EdgeLine→ List (Sheet×Window)
 | _,[]=>[]
 | i,h::xs=>(s,⟨i,h.hi,y,h.level,h.stride,h.charge,0,0,0,0⟩)::edgeList s y (h.hi+1) xs

end Aster71.Step14
