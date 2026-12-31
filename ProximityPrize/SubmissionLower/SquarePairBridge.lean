import ProximityPrize.SubmissionLower.PairShift
import ProximityPrize.SubmissionLower.BevelCouple
import ProximityPrize.SubmissionLower.SquareWindow
import ProximityPrize.SubmissionLower.SquareBridge
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
namespace Aster71.Hinge
section
open Finset
variable{a w k p b m j δ P R v:ℕ}
private theorem tail_shift_four(hv:m+P+R≤a+v)(hp:4≤P)
  (hb:b≤a)(hj:j≤ m):
  tail a m P R≤tail (a-b) (m-j) (P-4) R+triangle (R+1)*(v*(j+4-b)):=by
 unfold tail tailLoss
 refine tail_mono _ fun d t _ _=> ?_
 refine(loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
 exact Nat.mul_le_mul (by omega) (by omega)

/-- Decreasing width by eight and the pair cutoff by four preserves every row length. -/
def budgetPairEight(a w p m b j:ℕ):ℕ:=
 rows w p*(peak a w p m*(j+4-b))

theorem pair_correction_eight(hp:4≤p)(hw:2*p≤w)(hb:b≤a)(hj:j≤ m):
  correction a w p m≤correction (a-b) (w-8) (p-4) (m-j)+budgetPairEight a w p m b j:=by
 rw[budgetPairEight,rows_eq hw,correction,correction,tower,
   show(w-8)/2-(p-4)=w/2-p by omega,sum_mul, ←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-8-2*(p-4+1+i)=w-2*(p+1+i) by omega,
   show p-4+1+i=p+1+i-4 by omega]
 exact tail_shift_four (by unfold peak;omega) (by omega) hb hj

def pairApprovedEight(a w k p b m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-8) (k-2) (p-4) (m-j) &&
  decide (b≤a∧j≤ m∧w-8-3*(k-2+1)≤w-3*(k+1)∧4≤p ∧
   value a w k p m+12*(pairFee a w k m b 8 2 j+budgetPairEight a w p m b j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-8) (k-2) (p-4) (m-j))

theorem pairApprovedEight_le(h:pairApprovedEight a w k p b m δ j=true):
  bill a w k p m≤δ+bill (a-b) (w-8) (k-2) (p-4) (m-j):=by
 simp only[pairApprovedEight,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hg⟩:=h
 have hs:=allowed_scope h₁
 have x:=bill_value hs
 have y:=bill_value (allowed_scope h₂)
 have he:=pair_correction_eight hp hs.cut hb hj
 have hf:Trim.errorFix (a-b) (w-8) (k-2) (m-j) ≤
   Trim.errorFix a w k m+pairFee a w k m b 8 2 j:=by
  unfold Trim.errorFix pairFee
  exact Trim.change_bound hk (Nat.sub_le k 2)
 omega

end
section
variable{a w k p b m j δ:ℕ}
def pairApprovedNEight(a w k p b m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-8) (k-2) (p-4) (m-j) &&
  decide (b≤a∧j≤ m∧w-8-3*(k-2+1)≤w-3*(k+1)∧4≤p) &&
  paySide a w k p m (a-b) (w-8) (k-2) (p-4) (m-j)
   (pairFee a w k m b 8 2 j+budgetPairEight a w p m b j) δ

theorem pairApprovedNEight_sound(h:pairApprovedNEight a w k p b m δ j=true):
  pairApprovedEight a w k p b m δ j=true:=by
 simp only[pairApprovedNEight,Bool.and_eq_true,decide_eq_true_eq] at h
 simp only[pairApprovedEight,Bool.and_eq_true,decide_eq_true_eq]
 obtain⟨⟨ha,hb,hj,hk,hp⟩,hf⟩:=h
 exact⟨ha,hb,hj,hk,hp,paySide_sound hf⟩

end
end Aster71.Hinge
namespace Aster71.Bevel
variable{b u a w z p t₀ r₀ m j δ:ℕ}
def bulkTestEight(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 decide (u=8∧t₀=2∧r₀=4∧3*z≤w∧3*(z-2)≤w-8) &&
  Hinge.pairApprovedNEight a w z p b m δ j

theorem bulkTestEight_sound(h:bulkTestEight b u a w z p t₀ r₀ m j δ=true):
  bulk a w z p m≤δ+bulk (a-b) (w-u) (z-t₀) (p-r₀) (m-j):=by
 simp only[bulkTestEight,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨rfl,rfl,rfl,hz,hk⟩,hh⟩:=h
 rw[bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
 exact Hinge.pairApprovedEight_le (Hinge.pairApprovedNEight_sound hh)

end Aster71.Bevel
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Contact Swell Biv
variable{a b c d e g h j l m p r t u w y z L N Hmax G M B C δ L₀ L₁ t₀ r₀ Y₀ Y₁:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def square_pair_anchor(u w θ j:ℕ):ℕ:=
 max θ (max ((3*w+1)/2) ((3*(w-u)+1)/2+j))

def rebatePairTest(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=fastLine (a-b) (w-u) Y₁ (m-j)+shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
 let income:=fastLine a w Y₀ m+δ
 decide (out≤ income) && bulkTestEight b u a w z p t₀ r₀ m j (income-out)

theorem rebatePair_sound(hc:Y₁≤Y₀)(h:Fits a w z p Y₀ m)
  (h':Fits (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
  (he:rebatePairTest b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true):
  bill a w z p (a+w-Y₀) m ≤
  δ+bill (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[rebatePairTest,Bool.and_eq_true,decide_eq_true_eq,fastLine_eq] at he
 have hb:=bulkTestEight_sound he.2
 rw[add_comm δ]
 refine compare_bill (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
  (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
 unfold bulk at hb
 unfold shock at he hb
 omega

def adjustedPairTest(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 let trim:=adjust b u a w z p t₀ r₀ L₁ (a+w-L₀) t j
 let U:=a+w-trim
 let v:=a-b+(w-u)-(U-L₁)
 decide (L₀≤U∧U-L₁≤a-b+(w-u)∧v≤trim) &&
  checksFit a w z p trim t && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v (t-j) &&
  rebatePairTest b u a w z p t₀ r₀ trim v t j c

theorem adjustedPair_sound(ht:adjustedPairTest b u a w z p t₀ r₀ L₀ L₁ m j c=true):
  ∃U,L₀≤U∧bill a w z p U m ≤
   c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j):=by
 unfold adjustedPairTest at ht
 simp only[Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨⟨hu,hv,hy⟩,h₁⟩,h₂⟩,h⟩:=ht
 refine⟨_,hu,?_⟩
 have hm:=rebatePair_sound hy (fit_sound h₁) (fit_sound h₂) h
 rwa[Nat.sub_sub_self hv] at hm

def feeAtPair(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 if a+w≤L₀ then
  decide (a-b+(w-u)≤L₀-L₁) && bulkTestEight b u a w z p t₀ r₀ t j c
 else adjustedPairTest b u a w z p t₀ r₀ L₀ L₁ t j c

theorem feeAtPair_sound
  (hf:feeAtPair b u a w z p t₀ r₀ L₀ L₁ m j c=true):
  ∃U,L₀≤U∧bill a w z p U m ≤
   c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j):=by
 unfold feeAtPair at hf
 split at hf
 next hz=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at hf
  refine⟨L₀,le_rfl,?_⟩
  rw[bill_full hz,bill_full hf.1]
  exact bulkTestEight_sound hf.2
 exact adjustedPair_sound hf


namespace EightRapid
open Contact Swell Biv
section
variable (lineCost : ℕ → ℕ → ℕ → ℕ → ℕ)
local infixl:65 " +ₕ " => Nat.add
local infixl:65 " -ₕ " => Nat.sub
local infixl:70 " *ₕ " => Nat.mul
local infixl:70 " /ₕ " => Nat.div
local infixl:70 " %ₕ " => Nat.mod
private def valN {A : Sort _} (x:ℕ) (f:ℕ→A) : A := Nat.casesOn (Nat.add x 1) (f 0) f
private theorem valN_eq {A : Sort _} (x:ℕ) (f:ℕ→A) : valN x f = f x := rfl


private def qextra(Y₀ X₀ d:ℕ):=
 ((X₀ /ₕ 2 +ₕ 1) *ₕ (X₀ /ₕ 2 +ₕ 2) /ₕ 2) *ₕ ((X₀ +ₕ 1) *ₕ (Y₀ /ₕ 2 +ₕ 1)) *ₕ ((d +ₕ 2) /ₕ 3 +ₕ 1)

private def qshock(a w z Y₀ m a' w' z' Y₁ m':ℕ):=
 qextra Y₀ (m' +ₕ w' +ₕ Y₁ -ₕ (a' +ₕ 4 *ₕ z')) (m' +ₕ w' +ₕ a +ₕ 4 *ₕ z -ₕ (m +ₕ w +ₕ a' +ₕ 4 *ₕ z'))

private def qlocalTrim(a w z p R y m b:ℕ):=
 valN (min y (min (a -ₕ m -ₕ b) ((a +ₕ 4 *ₕ p -ₕ m -ₕ w) /ₕ 3))) fun t=>
 if R=0 then t else min t (min ((a +ₕ 3 *ₕ R -ₕ m -ₕ w) /ₕ 2) ((2 *ₕ a +ₕ 6 *ₕ R -ₕ 2 *ₕ m -ₕ 2 *ₕ w -ₕ 2 *ₕ z) /ₕ 3))

private def qtrimAt(b u a w z p R t r s g y m j:ℕ):=
 if z=w∧p=w then y else
 min (qlocalTrim a w z p R y m b)
  (qlocalTrim (a -ₕ b) (w -ₕ u) (z -ₕ t) (p -ₕ r) (R -ₕ s) (y +ₕ g -ₕ u) (m -ₕ j) 0 +ₕ u -ₕ g)

private def qrebatePairTest(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=lineCost (a -ₕ b) (w -ₕ u) Y₁ (m -ₕ j) +ₕ qshock a w z Y₀ m (a -ₕ b) (w -ₕ u) (z -ₕ t₀) Y₁ (m -ₕ j)
 let income:=lineCost a w Y₀ m +ₕ δ
 decide (out≤ income) && bulkTestEight b u a w z p t₀ r₀ m j (income -ₕ out)

private def qadjustedPairTest(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 let trim:=adjust b u a w z p t₀ r₀ L₁ (a +ₕ w -ₕ L₀) t j
 let U:=a +ₕ w -ₕ trim
 let v:=a -ₕ b +ₕ (w -ₕ u) -ₕ (U -ₕ L₁)
 decide (L₀≤U∧U -ₕ L₁≤a -ₕ b +ₕ (w -ₕ u)∧v≤trim) &&
  checksFit a w z p trim t && checksFit (a -ₕ b) (w -ₕ u) (z -ₕ t₀) (p -ₕ r₀) v (t -ₕ j) &&
  qrebatePairTest lineCost b u a w z p t₀ r₀ trim v t j c

private def qfeeAtPair(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 if a +ₕ w≤L₀ then
  decide (a -ₕ b +ₕ (w -ₕ u)≤L₀ -ₕ L₁) && bulkTestEight b u a w z p t₀ r₀ t j c
 else qadjustedPairTest lineCost b u a w z p t₀ r₀ L₀ L₁ t j c


def test(b u a w z p t r g y m e δ M B C:ℕ):=
 decide (b≤a∧u≤w∧t≤z∧r≤p∧b +ₕ g≤a +ₕ w -ₕ y) &&
 hotTest (a -ₕ b) (w -ₕ u) (z -ₕ t) (p -ₕ r) m &&
 Tests.check (fun j=>
  valN (square_pair_anchor u w (payAt m e 0 j) j) fun θ=>
  valN (a +ₕ w -ₕ qtrimAt b u a w z p 0 t r 0 g y θ j) fun U=>
  decide (payAt m e 0 j≤θ∧θ≤m∧a +ₕ w -ₕ y≤U∧B *ₕ Vault.deficit M j≤δ +ₕ C) &&
  qfeeAtPair lineCost b u a w z p t r U (b +ₕ g) θ j (δ +ₕ C -ₕ B *ₕ Vault.deficit M j)) (b +ₕ u +ₕ 1)
end
end EightRapid

private def squarePairCheckSpec(b u a w z p t r g y m e δ M B C:ℕ):=
 decide (b≤a∧u≤w∧t≤z∧r≤p∧b+g≤a+w-y) &&
 hotTest (a-b) (w-u) (z-t) (p-r) m &&
 Tests.check (fun j=>
  let θ:=square_pair_anchor u w (payAt m e 0 j) j
  let U:=a+w-trimAt b u a w z p 0 t r 0 g y θ j
  decide (payAt m e 0 j≤θ∧θ≤m∧a+w-y≤U∧B*Vault.deficit M j≤δ+C) &&
  feeAtPair b u a w z p t r U (b+g) θ j (δ+C-B*Vault.deficit M j)) (b+u+1)

def squarePairCheck := EightRapid.test Rapid.line

private theorem squarePairCheck_eq : squarePairCheck = squarePairCheckSpec := by
  unfold squarePairCheck
  rw [Aster71.Step14.FastWindows.lineCost_eq]
  rfl

theorem squarePairCheck_sound(h₀:squarePairCheck b u a w z p t r G y m e δ M B C=true)
  (L h:ℕ):
  SquareSlide ⟨M,B,C⟩ 0 b u a w z p (a+w-y) t r (b+G) m e δ L h:=by
 simp only[squarePairCheck_eq,squarePairCheckSpec,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hθ,hm,hU,hB⟩,hf⟩:=hh
 obtain⟨U,hu,hc⟩:=feeAtPair_sound hf
 refine⟨U,_,hU.trans hu,hθ,hm,?_⟩
 dsimp only
 omega

def Window.squarePair(x:Window)(N Hmax:ℕ)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.squareGuard N Hmax b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge x.charge c (max x.lower ((131071+N)*b)) N && edge x.charge c (max x.lower ((131071+Hmax)*b)) Hmax &&
 edge x.charge c x.upper N && edge x.charge c x.upper Hmax &&
 squarePairCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.squarePair_sound{x:Window}
  (hx:x.squarePair N Hmax b u g a w z p t r l d c=true)
  (hMax:Hmax≤1091)(hn:N≤h)(hh:h≤Hmax)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.squareGuard N Hmax b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  SquarePlan x.squareFund 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
   x.level x.stride x.charge c:=by
 simp only[squarePair,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[squareGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+N) x.upper x.level x.stride:=⟨by omega,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+N) by omega)
  unfold limitAt
  omega
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 have hi':x.lower≤(131071+N)*b∨(131071+Hmax)*b≤x.lower:=hi
 have hleft:=corner_soundB hM hN hF hG h₀
 exact⟨he,Tilt.squareDown ha hn hr (hh.trans hMax),squarePairCheck_sound hm _ _,hL,hL₀,hL₁,hw,
  Tilt.square_from hMax hn ha hi' hj hleft
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

end Aster71.Bevel
end
set_option linter.all false
set_option linter.unusedSectionVars false
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Step14
variable{N Hmax χ gap Z₀:ℕ}{x:Bevel.Window}{xs:Nodes}

theorem JetTrace.square_pair_finish(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)
  (hn:N≤D.natDegree)(ht:D.natDegree≤Hmax)(hmax:Hmax≤1042)
  (hu:Raw.index H≤12)
  (hs:Bevel.topSlope H≤H.totalDegree+gap)
  (hsl:Bevel.topSlope H=H.totalDegree+gap∨a-H.totalDegree+(w-Raw.index H)≤a+w-x.trim-(H.totalDegree+gap))
  (hZ:Clipped.endWeight H≤t)
  (hz₀:Clipped.endWeight H=t∨w-Raw.index H≤Z₀-t)
  (hr:Bevel.topPair H=4)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hinc:mid_cost χ<(hits fam jets H).card)
  (hx:floorCash (Raw.index H)≤Affine.squareFuel (Affine.squareLane χ) H.totalDegree (Raw.index H))
  (hsmall:H.totalDegree*a<2130706433)(hl:l<18000000)(hpos:0<e)
  (chain:SquareAffine.lineChain χ H.totalDegree (Raw.index H) a w l e 0 xs.origin xs.rest=true)
  (hwin:x.squarePair N Hmax H.totalDegree (Raw.index H) gap a w Z₀ p t 4 l e c=true)
  (hlo:x.lower≤altitude (131071+D.natDegree) H)
  (hhi:altitude (131071+D.natDegree) H≤x.upper)
  (hout:x.rebate=0∨SufficientOutside ρ fam E H)
  (hready:∀(L:Type)[Field L][Algebra E L](ψ:MvPolynomial Coord E →ₐ[E] L),
   Banner.principal ψ (toE H) →
   SlopeTrim.FrameBounds.allows ⟨a,w,Z₀,p,a+w-x.trim⟩ (toE H) →
   SquareReady ψ (toE H) ⟨a,w,Z₀,p,a+w-x.trim⟩ l c xs):
  False:=by
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.squarePair_sound hwin (hmax.trans (by decide))
  hn ht hlo hhi (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,ψ,hψ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hpay:=Bevel.Window.squareLicensed (μ:=μ) hguard hhi
  (hout.imp_right fun he=>τ.square_floor x.order he hμ)
 have hA:SlopeTrim.FrameBounds.allows ⟨a,w,Z₀,p,a+w-x.trim⟩ (toE H):=by
  unfold SlopeTrim.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope]
  exact⟨plan.meter.size,plan.meter.width,hZ.trans plan.meter.cap,
   hr.le.trans plan.meter.joint,hs.trans plan.meter.sloped⟩
 obtain⟨ω,M,K₀,hω,hK,charge,access⟩:=hready L ψ hψ hA
 obtain⟨n,hn',P,hP,hroof,h₀⟩:=SlopeTrim.weighted_square hh.toAtom τ.positive
  hZ hz₀ hr.le (Or.inl hr) hs hsl le_rfl
  (ω:=ω) (spanMax:=M) (Lmax:=a+w-x.trim) hω
  (bdr:=fun i=>march (K₀ i) 0 xs.origin xs.rest)
  (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv)
  hμ IRSProfile.card_index hpay hψ plan charge
 simp only[Bevel.payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hP
 have hk:=hK n hn'
 rw[base_index] at hk
 obtain⟨table⟩:=g.table
 exact square_reject (a:=a) (w:=w) (l:=l) (xs:=xs) hh.full table hh.raised hgate hinc hx
  hh.band hh.short hψ hff ρ h₀ (access n hn' P h₀ hroof)
  hsmall hl hpos hk chain (ht.trans hmax) hstep
  (fun z hz i j h₁ h₂=>τ.square_further hh.toPrimeCase hu hμ hψ hallow hP hz h₁ h₂)

end Aster71.Swell
end
end
