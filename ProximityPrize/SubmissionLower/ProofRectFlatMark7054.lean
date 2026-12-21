import ProximityPrize.SubmissionLower.ProofRectClosed7054

set_option autoImplicit false
set_option Elab.async false

section RectFlatMark7054

set_option maxHeartbeats 550000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Koala7000.FloorBeforeFrob (proj43 emb34 emb34_injective proj43_emb34)
open Koala7000.StaticDiff (staticJetPoint staticJetPoint_injOn static_curve_count_of_mem
  affineHilbertPolynomial_ext5_direct_eq Cstat)
variable {S : Ideal Poly4} {R : Ideal Tri}

lemma emb_rename : emb34 = rename Fin.castSucc := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [emb34]

lemma flat_ordinary {f : Tri} (hf : f ∈ flatIdeal W) : emb34 f ∈ ordinary W := by
  rw [ordinary.eq]
  have he : (rename Fin.castSucc).comp emb34 = rename front3 := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,emb_rename,rename_X]
    fin_cases i <;> rfl
  change ((rename Fin.castSucc).comp emb34) f ∈ liftIdeal W
  rw [he]
  exact hf

lemma laid_mark {γ} (h : W ≤ mark M F γ) :
    laid (flatIdeal W) ≤ pointKer4 (staticJetPoint M F γ) := by
  have he : (aeval (jetPoint M F γ)).comp (emb34.comp proj43) =
      aeval (staticJetPoint M F γ) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [emb34,proj43] <;> rfl
  intro f hf
  have h1 := RingHom.mem_ker.mp
    (at_ordinary h (flat_ordinary (W:=W) (f:=proj43 f) hf))
  change eval (jetPoint M F γ) (emb34 (proj43 f)) = 0 at h1
  change eval (staticJetPoint M F γ) f = 0
  rw [←aeval_eq_eval,←he,AlgHom.comp_apply,AlgHom.comp_apply,aeval_eq_eval]
  exact h1

lemma cap_emb {f : Tri} {d : ℕ} (hf : f.totalDegree ≤ d) :
    HasCap4 (emb34 f) (scaleClass4 d J0Class4) := by
  intro m hm
  have hz : m 3 = 0 := Koala7000.FloorBeforeFrob.isZFree_emb34 f m hm
  have ha : (emb34 f).totalDegree ≤ d := by
    rw [emb_rename]
    exact (totalDegree_rename_le _ _).trans hf
  have he := (MvPolynomial.le_totalDegree hm).trans ha
  change m.degree ≤ d at he
  rw [Finsupp.degree_eq_sum] at he
  simp only [Fin.sum_univ_four] at he
  change m 3 ≤ d*0 ∧ m 2 ≤ d*1 ∧ m 1 + m 2 ≤ d*1 ∧ m 1 + 2*m 2 ≤ d*2 ∧
      m 0 + m 1 + m 2 ≤ d*1
  omega

end Ladder
end Rect

end
end Koala7054

end RectFlatMark7054

section RectFlatThrough7054

set_option maxHeartbeats 280000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Koala7000.FloorBeforeFrob (proj43 emb34 emb34_injective proj43_emb34)
open Koala7000.StaticDiff (staticJetPoint staticJetPoint_injOn static_curve_count_of_mem
  affineHilbertPolynomial_ext5_direct_eq Cstat)
variable {S : Ideal Poly4} {R : Ideal Tri}

open Koala7000.StaticDiff (curve_proper_cut_count)

lemma interpolate {d : ℕ} (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ)
    (hc : Δ.card < (d+3).choose 3) :
    ∃ f : Poly4, f ≠ 0 ∧ HasCap4 f (scaleClass4 d J0Class4) ∧
       ∀ γ ∈ Δ, eval (staticJetPoint M F γ) f = 0 := by
  let E := restrictTotalDegree (Fin 3) BaseField d
  let ρ : E →ₗ[BaseField] (Δ → BaseField) :=
    LinearMap.pi (fun i : Δ => (((aeval (staticJetPoint M F i.val)).comp emb34).toLinearMap.comp E.subtype))
  have he : ¬Function.Injective ρ := by
    intro hi
    have h0 : affineHilbertFunction (⊥ : Ideal Tri) d ≤ Module.finrank BaseField E :=
      Submodule.finrank_map_le (Ideal.Quotient.mkₐ BaseField (⊥ : Ideal Tri)).toLinearMap E
    have hh := h0.trans (LinearMap.finrank_le_finrank_of_injective hi)
    rw [affineHilbertFunction_bot,Module.finrank_pi] at hh
    exact (not_le_of_gt hc) (by simpa using hh)
  rw [Function.Injective] at he
  push Not at he
  obtain ⟨x,y,hxy,hn⟩ := he
  have hh : ρ (x-y) = 0 := by rw [_root_.map_sub ρ,hxy,sub_self]
  have hd := (mem_restrictTotalDegree _ _ _).mp (x-y).property
  have ht : (x-y).val ≠ (0 : Tri) := fun t => hn (sub_eq_zero.mp (Subtype.ext t))
  have hv : emb34 (x-y).val ≠ 0 := fun t => ht (emb34_injective (t.trans (_root_.map_zero emb34).symm))
  refine ⟨emb34 (x-y).val,hv,cap_emb hd,?_⟩
  intro γ hγ
  have h1 := congrFun hh ⟨γ,hγ⟩
  simp only [ρ,LinearMap.pi_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,Submodule.subtype_apply,
    AlgHom.comp_apply,aeval_eq_eval,Pi.zero_apply] at h1
  exact h1

end Ladder
end Rect

end
end Koala7054

end RectFlatThrough7054
