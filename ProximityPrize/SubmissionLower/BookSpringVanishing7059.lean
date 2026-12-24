import ProximityPrize.SubmissionLower.BookSpringPrice7059

set_option autoImplicit false
set_option Elab.async false

section SpringVanishing7059

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value
namespace Motion
open MvPolynomial
open Koala7000.StaticDiff (pderivX dX dX_eval dX_polyJetPoint_0 dX_polyJetPoint_1
  dX_C dX_zero dX_add dX_mul dX_one pderivX_zero pderivX_C pderivX_X pderivX_mul
  pderivX_add hasCap4_pderivX curve_proper_cut_count jetPoint_injOn)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective)
variable {q q' : Poly4} {g : Poly3Z}



def support4 (c : Cap4) (a : ℕ) := Support4Cap c.1 c.2.1 c.2.2.1 c.2.2.2 a
def plane (c : Cap4) (a : ℕ) : Submodule BaseField Poly4 :=
  restrictSupport BaseField (support4 c a)

lemma plane_rank (hc : Chamber4 c) (a : ℕ) :
    Module.finrank BaseField (plane c a) = (a+1)*Slim.count c := by
  have hf : (support4 c a).Finite := Support4Cap_finite _ _ _ _ _
  unfold plane
  rw [← hf.coe_toFinset,finrank_restrictSupport_finset,←Set.ncard_eq_toFinset_card _ hf]
  exact card_Support4Cap_eq_mul_count4 hc a

lemma through_marks (hc : Chamber4 c) (M : P1.ModelAt 35579 u del)
    {Γ : Finset K} (F : P1.FamilyAt 178818 M Γ) (A : Finset K)
    (h : A.card < (a+1)*Slim.count c) :
    ∃ q : Poly4, HasCap4 q (c,a) ∧ q ≠ 0 ∧
      ∀ γ ∈ A, MvPolynomial.eval (jetPoint M F γ) q = 0 := by
  let l : plane c a →ₗ[BaseField] (A → BaseField) :=
    LinearMap.pi (fun γ => (MvPolynomial.aeval (jetPoint M F γ)).toLinearMap.domRestrict (plane c a))
  have hl : ¬ Function.Injective l := by
    intro hi
    have hu := LinearMap.finrank_le_finrank_of_injective hi
    rw [plane_rank hc,Module.finrank_pi,Fintype.card_coe] at hu
    exact h.not_ge hu
  rw [Function.Injective] at hl
  push Not at hl
  obtain ⟨x,y,hxy,hne⟩ := hl
  have hx : l (x-y) = 0 := by rw [_root_.map_sub l,hxy,sub_self]
  refine ⟨(x-y).val,(x-y).property,fun he => hne (sub_eq_zero.mp (Subtype.ext he)),?_⟩
  intro γ hγ
  have he : MvPolynomial.aeval (jetPoint M F γ) (x-y).val = 0 := congrFun hx ⟨γ,hγ⟩
  rwa [MvPolynomial.aeval_eq_eval] at he

lemma through_curve (hc : Chamber4 c) (h : Several C)
    (hs : Δ ⊆ Γ) (ho : ∀ γ ∈ Δ, C ≤ pointKer4 (jetPoint M F γ))
    (h₁ : curveDeg4 C (c,a) < (Δ.card : ℚ))
    (h₂ : curveDeg4 C (c,a) + 1 < ((a+1)*Slim.count c : ℕ)) :
    ∃ q : Poly4, HasCap4 q (c,a) ∧ q ≠ 0 ∧ q ∈ C := by
  let t := min Δ.card ((a+1)*Slim.count c - 1)
  obtain ⟨A,hA,ht⟩ := Finset.exists_subset_card_eq (show t ≤ Δ.card from min_le_left ..)
  have hw : curveDeg4 C (c,a) < (A.card : ℚ) := by
    rw [ht];unfold t
    rcases min_choice Δ.card ((a+1)*Slim.count c - 1) with h|h
    · rw [h];exact h₁
    · rw [h]
      have hm : (a+1)*Slim.count c ≤ (a+1)*Slim.count c - 1 + 1 := by omega
      have he : (((a+1)*Slim.count c:ℕ):ℚ) ≤ (((a+1)*Slim.count c - 1:ℕ):ℚ)+1 := by exact_mod_cast hm
      linarith
  have hp : 0 ≤ curveDeg4 C (c,a) :=
    mixedDeg4_nonneg _ C {0} (by simpa using h.dim)
  have hne : (0 : ℕ) < (a+1)*Slim.count c := by exact_mod_cast (by linarith : (0:ℚ)<((a+1)*Slim.count c:ℕ))
  obtain ⟨q,hq,hq',hz⟩ := through_marks hc M F A (a:=a) (by
    rw [ht];exact lt_of_le_of_lt (min_le_right ..) (by omega))
  refine ⟨q,hq,hq',?_⟩
  by_contra hx
  exact hw.not_ge (curve_proper_cut_count M F h.hp h.dim hc hq hx (jetPoint M F)
    (jetPoint_injOn M F) (hA.trans hs) (fun γ hγ => ho _ (hA hγ)) hz)

end Motion

end Ladder
end Rect

end
end Koala7054

end SpringVanishing7059

section SpringMore7059

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value
namespace Motion
open MvPolynomial
open Koala7000.StaticDiff (pderivX dX dX_eval dX_polyJetPoint_0 dX_polyJetPoint_1
  dX_C dX_zero dX_add dX_mul dX_one pderivX_zero pderivX_C pderivX_X pderivX_mul
  pderivX_add hasCap4_pderivX curve_proper_cut_count jetPoint_injOn)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective)
variable {q q' : Poly4} {g : Poly3Z}



lemma height (h : Several C) (hc : Chamber4 c) (hv : Chamber4 L)
    (hL : leCap4 c L) (hu : curveDeg4 C UClass4 ≤ (n:ℚ)) (a : ℕ) :
    curveDeg4 C (c,a) ≤ curveDeg4 C (L,0) + (a:ℚ)*n := by
  have he : (c,a) = addClass4 (c,0) (scaleClass4 a UClass4) := by
    simp [addClass4,scaleClass4,addCap4,scaleCap4,UClass4]
  rw [he,curveDeg4_add h.dim hc (chamber4_scale chamber4_U a),curveDeg4_scale h.dim chamber4_U]
  exact add_le_add (curveDeg4_mono h.dim hc hv ⟨hL,le_rfl⟩)
    (mul_le_mul_of_nonneg_left hu (by positivity))

lemma base_nn (h : Several C) (hv : Chamber4 L) : 0 ≤ curveDeg4 C (L,0) := by
  rw [←curveDeg4_zero h.dim]
  exact curveDeg4_mono h.dim chamber4_zero hv
    (by simp [leClass4,zeroClass4,zeroCap4,leCap4])

lemma abundant (h : Several C) (hv : Valid D M κ L) (he : FiniteAt C)
    (hu : curveDeg4 C UClass4 ≤ (n:ℚ))
    (hc : Chamber4 c) (hc' : Chamber4 x)
    (hL : leCap4 c L) (hL' : leCap4 x L) (hs : 2*n ≤ Slim.count c)
    (hΔ : Koala7054.Rect.cost M L * deg4Cap C L < (Δ.card:ℚ)) :
    ∃ a : ℕ, curveDeg4 C (c,a) < (Δ.card:ℚ) ∧
      curveDeg4 C (c,a)+1 < (((a+1)*Slim.count c : ℕ) : ℚ) ∧
      curveDeg4 C (x,a) < (Δ.card:ℚ) := by
  let μ := curveDeg4 C (L,0)
  have hpos : 1 ≤ n := he.positive.trans (Nat.cast_le.mp (he.price.trans hu))
  have hp : (1:ℚ) ≤ n := by exact_mod_cast hpos
  have hn : (0:ℚ) < n := by linarith
  have hμ : 0 ≤ μ := base_nn h hv.ch
  let a := ⌊μ/n⌋₊
  have h₁ : (a:ℚ)*n ≤ μ := (le_div_iff₀ hn).mp (Nat.floor_le (div_nonneg hμ hn.le))
  have h₂ : μ < ((a:ℚ)+1)*n := (div_lt_iff₀ hn).mp (Nat.lt_floor_add_one _)
  have hB : μ+(a:ℚ)*n < (Δ.card:ℚ) := by
    rw [deg4Cap_eq_curveDeg4 h.dim hv.ch] at hΔ
    have hcost : 2 ≤ Koala7054.Rect.cost M L := by
      have hk : 89000 ≤ Kcost1 178818 (131071+M.overhead.toNat) L := le_max_left _ _
      have h₀ : (89000:ℚ) ≤ Kcost1 178818 (131071+M.overhead.toNat) L := by exact_mod_cast hk
      unfold Koala7054.Rect.cost
      linarith
    exact (show μ+(a:ℚ)*n ≤ 2*μ by linarith).trans_lt
      ((mul_le_mul_of_nonneg_right hcost hμ).trans_lt hΔ)
  refine ⟨a,(height h hc hv.ch hL hu a).trans_lt hB,?_,
    (height h hc' hv.ch hL' hu a).trans_lt hB⟩
  apply lt_of_le_of_lt (add_le_add_left (height h hc hv.ch hL hu a) 1)
  have hw : (2:ℚ)*n ≤ Slim.count c := by exact_mod_cast hs
  have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ (a:ℚ)+1 by positivity)
  push_cast
  unfold μ at *
  linarith only [hp,h₂,hw']

end Motion

end Ladder
end Rect

end
end Koala7054

end SpringMore7059
