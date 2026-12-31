import ProximityPrize.SubmissionLower.PackedStep14
import ProximityPrize.SubmissionLower.TwinJetAffected
import ProximityPrize.SubmissionLower.TwinJetWindows
import ProximityPrize.SubmissionLower.JetGrant1091
import ProximityPrize.SubmissionLower.SingleDispatch
import ProximityPrize.SubmissionLower.MixedBand
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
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
def Sheet.witnessTest(s:Sheet)(k:Info):=
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 QuotaAffine.pageMix (Affine.lane k.lane) k.b k.u s.a s.w s.l s.d s.fast.origin s.fast.rest &&
 s.quadPrice k s.fast 5 6 &&
 (if k.r=3 then s.quadPrice k s.fast 5 7 else true)

def Sheet.witnessCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.witnessTest k && decide (k.u=7∧s.cut=0) &&
 x.doubleQuad (k.tallFund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c

def WitnessCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.witnessCheck k g x=true

def witnessScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.witnessCheck k g x && witnessScan k g (x.upper+1) j rest

theorem witnessScanned{xs:List (Sheet×Window)}(hx:witnessScan k g i j xs=true):
  WitnessCovered k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[witnessScan,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  obtain⟨s,x⟩:=x
  rw[witnessScan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
  exact ih hx.2 (by omega)

theorem WitnessCovered.join(ha:WitnessCovered k g i j)(hb:WitnessCovered k g j l):WitnessCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

end Aster71.Step14
namespace Aster71.Step14.WitnessRate
open Bevel Swell
section
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
private def valN {A : Sort _} (x:ℕ) (f:ℕ→A) : A :=
 Nat.casesOn (Nat.add x 1) (f 0) f

private def count(a w z p R q t : ℕ) :=
 bif Nat.ble q t && Nat.ble t (q +ₙ 2 *ₙ R) then
   let x:=t -ₙ q
   let j:=max (x %ₙ 2) (x -ₙ 2 *ₙ p)
   let k:=(min (min z (2 *ₙ R -ₙ x)) (x /ₙ 3) +ₙ 2 -ₙ j) /ₙ 2
   (w +ₙ 1 -ₙ x) *ₙ k *ₙ (2 *ₙ a +ₙ 1 +ₙ j +ₙ k -ₙ w) /ₙ 2
 else 0

private def plan(a w z p R b u r q:ℕ):RowPlan where
 eval:=fun t=>valN t fun t=>
   Int.subNatNat (6 *ₙ count a w z p R 0 t) (6 *ₙ count (a -ₙ b) (w -ₙ u) (z -ₙ 2) (p -ₙ r) (R -ₙ 4) q t)
 stride:=6
 valid:=fun i j=>FourthMotion.gate z p R 0 i j && FourthMotion.gate (z-2) (p-r) (R-4) q i j
 breaks:=PairCalc.sorted (FourthMotion.edges z p R 0 ++ FourthMotion.edges (z-2) (p-r) (R-4) q)


private theorem count_eq(a w z p R q t:ℕ):
    count a w z p R q t=FourthMotion.number a w z p R q t:=by
  unfold count FourthMotion.number
  have h:(Nat.ble q t && Nat.ble t (q +ₙ 2 *ₙ R))=true ↔ q≤t∧t≤q+2*R:=by
    rw[Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
    rfl
  simp only [←h]
  cases (Nat.ble q t && Nat.ble t (q +ₙ 2 *ₙ R)) <;> rfl

private theorem plan_eq(a w z p R b u r q:ℕ):
    plan a w z p R b u r q=FourthMotion.plan a w z p R b u r q:=by
  have he:(fun t=>valN t fun t=>
    Int.subNatNat (6 *ₙ count a w z p R 0 t) (6 *ₙ count (a -ₙ b) (w -ₙ u) (z -ₙ 2) (p -ₙ r) (R -ₙ 4) q t))=
    (FourthMotion.plan a w z p R b u r q).eval:=by
    funext t
    change Int.subNatNat (6*count a w z p R 0 t) (6*count (a-b) (w-u) (z-2) (p-r) (R-4) q t)=_
    rw[Int.subNatNat_eq_coe,count_eq,count_eq,Nat.cast_mul,Nat.cast_mul]
    rfl
  unfold plan
  rw[he]
  rfl

def quote(s:Sheet)(k:Info)(q:ℕ):=
 s.fast.test (plan s.a s.w s.z s.p s.R k.b k.u k.r q) s.w 5 q s.c

theorem quote_eq (s:Sheet)(k:Info)(q:ℕ) :
    quote s k q = s.quadPrice k s.fast 5 q := by
  unfold quote
  rw[plan_eq]
  rfl

end
section
variable {k : Info} {g i j : ℕ}
private def quickQuad(x:Window)(T:Stipend)(b u g a w z p R r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=Tilt.Four.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
 x.tallGuard T b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
 edge (x.tallBound 981) c (max x.lower ((131071+981)*b)) 981 && edge x.charge c (max x.lower (132162*b)) 1091 &&
 edge (x.tallBound 981) c x.upper 981 && edge x.charge c x.upper 1091 &&
 FastWindows.qbars Bevel.Rapid.line b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate
private def test(s:Sheet)(k:Info):=
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 QuotaAffine.pageMix (Affine.lane k.lane) k.b k.u s.a s.w s.l s.d s.fast.origin s.fast.rest &&
 quote s k 6 &&
 (if k.r=3 then quote s k 7 else true)

private def interval(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 test s k && decide (k.u=7∧s.cut=0) &&
 quickQuad x (k.tallFund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c

def sweep(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j ≤ i)
 | (s,x)::rest=>
   decide (x.lower ≤ i) && interval s k g x && sweep k g (x.upper+1) j rest


private theorem interval_eq (s:Sheet) (k:Info) (g:ℕ) (x:Window) :
    interval s k g x=s.witnessCheck k g x := by
  simp only [interval,test,quote_eq,quickQuad,FastWindows.bars_eq]
  rfl

private theorem sweep_eq (xs:List (Sheet×Window)) :
    sweep k g i j xs=witnessScan k g i j xs := by
  induction xs generalizing i with
  | nil=>rfl
  | cons t xs ih=>
    obtain ⟨s,x⟩:=t
    rw[sweep,witnessScan,interval_eq,ih]

theorem cover {xs:List (Sheet×Window)} (h:sweep k g i j xs=true) :
    WitnessCovered k g i j :=
  witnessScanned ((sweep_eq xs).symm.trans h)

end
end Aster71.Step14.WitnessRate
end
section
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
end
