import ProximityPrize.SubmissionLower.BookRectClosed7054
import ProximityPrize.SubmissionLower.BookRectFlatMark7054

set_option autoImplicit false
set_option Elab.async false

section RectFlatCost7054

set_option maxHeartbeats 430000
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
variable {u del} {M : P1.ModelAt 35503 u del} {Γ : Finset K} {F : P1.FamilyAt 178856 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Koala7000.FloorBeforeFrob (proj43 emb34 emb34_injective proj43_emb34)
open Koala7000.StaticDiff (staticJetPoint staticJetPoint_injOn static_curve_count_of_mem
  affineHilbertPolynomial_ext5_direct_eq Cstat)
variable {S : Ideal Poly4} {R : Ideal Tri}

open Koala7000.StaticDiff (curve_proper_cut_count one_le_curveDeg4_J0_of_vertical)

lemma scaleJ (d : ℕ) : scaleClass4 d J0Class4 = (scaleCap4 d J0Class4.1,0) := by
  simp [scaleClass4,J0Class4]

lemma laid_dim (hp : R.IsPrime) (hr : (affineHilbertPolynomial R).natDegree = 1) :
    DimLE4 (laid R) 1 ∧ ¬DimLE4 (laid R) 0 := by
  rw [dimLE4_iff_hilbert_le (laid_prime hp).ne_top,dimLE4_iff_hilbert_le (laid_prime hp).ne_top,
    affineHilbertPolynomial_ext5_direct_eq,laid_hilbert,hr]
  decide

lemma laid_one (hp : R.IsPrime) (hr : (affineHilbertPolynomial R).natDegree = 1)
    {γ : K} (hg : laid R ≤ pointKer4 (staticJetPoint M F γ)) :
    1 ≤ curveDeg4 (laid R) J0Class4 := by
  obtain ⟨hd,hn⟩ := laid_dim hp hr
  apply one_le_curveDeg4_J0_of_vertical (laid_prime hp) hd hn hg
  change proj43 (MvPolynomial.X 3 - MvPolynomial.C (0:BaseField)) ∈ R
  simp [proj43]

lemma laid_cost (hp : R.IsPrime) (hr : (affineHilbertPolynomial R).natDegree = 1) :
    curveDeg4 (laid R) J0Class4 ≤ affineDegree R := by
  have he : affineDegree (laid R) = affineDegree R := by unfold affineDegree; rw [laid_hilbert]
  exact (cost_curve (laid_dim hp hr).1 (by rw [laid_hilbert,hr])).trans_eq he

end Ladder
end Rect

end
end Koala7054

end RectFlatCost7054

section RectFlatFit7054

set_option maxHeartbeats 500000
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
variable {u del} {M : P1.ModelAt 35503 u del} {Γ : Finset K} {F : P1.FamilyAt 178856 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Koala7000.FloorBeforeFrob (proj43 emb34 emb34_injective proj43_emb34)
open Koala7000.StaticDiff (staticJetPoint staticJetPoint_injOn static_curve_count_of_mem
  affineHilbertPolynomial_ext5_direct_eq Cstat)
variable {S : Ideal Poly4} {R : Ideal Tri}

open Koala7000.StaticDiff (curve_proper_cut_count)
variable {d : ℕ}


lemma fit_laid (hp : R.IsPrime) (hr : (affineHilbertPolynomial R).natDegree = 1)
    (hsub : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, laid R ≤ pointKer4 (staticJetPoint M F γ))
    (hbudget : (d:ℚ) * affineDegree R + 1 < ((d+3).choose 3 : ℚ))
    (hmany : (d:ℚ) * affineDegree R < Δ.card) :
    ∃ f : Poly4, f ≠ 0 ∧ HasCap4 f (scaleClass4 d J0Class4) ∧ f ∈ laid R := by
  have h0 : 0 ≤ (d:ℚ) * affineDegree R :=
    mul_nonneg (by positivity) (affineDegree_nonneg _)
  let t := ⌊(d:ℚ) * affineDegree R⌋₊ + 1
  have hl : t ≤ Δ.card := by
    apply Nat.succ_le_of_lt
    exact Nat.floor_lt h0 |>.mpr hmany
  have ht : t < (d+3).choose 3 := by
    have : (t:ℚ) < ((d+3).choose 3 : ℚ) := by
      dsimp only [t]
      rw [Nat.cast_add,Nat.cast_one]
      exact (add_le_add_left (Nat.floor_le h0) _).trans_lt hbudget
    exact_mod_cast this
  obtain ⟨A,ha,he⟩ := Finset.exists_subset_card_eq hl
  obtain ⟨f,hf,hc,hA⟩ := interpolate M F (he.trans_lt ht)
  refine ⟨f,hf,hc,?_⟩
  by_contra hbad
  have hd := (laid_dim hp hr).1
  have hh := curve_proper_cut_count M F (laid_prime hp) hd (chamber4_scale chamber4_J0 d)
    hc hbad (staticJetPoint M F) (staticJetPoint_injOn M F) (ha.trans hsub)
    (fun γ hγ => hon γ (ha hγ)) hA
  rw [he,curveDeg4_scale hd chamber4_J0] at hh
  have hu := Nat.le_floor (hh.trans (mul_le_mul_of_nonneg_left (laid_cost hp hr) (by positivity)))
  unfold t at hu
  omega

end Ladder
end Rect

end
end Koala7054

end RectFlatFit7054

section RectFlatCount7054

set_option maxHeartbeats 630000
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
variable {u del} {M : P1.ModelAt 35503 u del} {Γ : Finset K} {F : P1.FamilyAt 178856 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Koala7000.FloorBeforeFrob (proj43 emb34 emb34_injective proj43_emb34)
open Koala7000.StaticDiff (staticJetPoint staticJetPoint_injOn static_curve_count_of_mem
  affineHilbertPolynomial_ext5_direct_eq Cstat)
variable {S : Ideal Poly4} {R : Ideal Tri}

open Koala7000.StaticDiff (curve_proper_cut_count)
variable {d : ℕ}


theorem count_laid (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4351)
    (hp : R.IsPrime) (hr : (affineHilbertPolynomial R).natDegree = 1)
    (hsub : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, laid R ≤ pointKer4 (staticJetPoint M F γ))
    (hd : 0 < d) (hdp : d < p7000)
    (hbudget : (d:ℚ) * affineDegree R + 1 < ((d+3).choose 3 : ℚ)) :
    (Δ.card:ℚ) ≤ Cstat (b7000 + M.overhead.toNat) * ((d:ℚ) * affineDegree R) := by
  have h0 : 0 ≤ (d:ℚ) * affineDegree R :=
    mul_nonneg (by positivity) (affineDegree_nonneg _)
  rcases le_or_gt (Δ.card:ℚ) ((d:ℚ) * affineDegree R) with h|h
  · apply h.trans
    have h1 : 1 ≤ Cstat (b7000 + M.overhead.toNat) :=
      le_trans (by dsimp only [b7000]; omega : 1 ≤ 4 * (b7000 + M.overhead.toNat)) (le_max_left _ _)
    exact le_mul_of_one_le_left h0 (by exact_mod_cast h1)
  obtain ⟨f,hf,hc,he⟩ := fit_laid hp hr hsub hon hbudget h
  rw [scaleJ] at hc
  obtain ⟨γ,hγ⟩ := Finset.card_pos.mp (show 0 < Δ.card by exact_mod_cast h0.trans_lt h)
  have hdim := (laid_dim hp hr).1
  have hs : curveDeg4 (laid R) (scaleCap4 d J0Class4.1,0) =
      (d:ℚ) * curveDeg4 (laid R) J0Class4 := by
    rw [←scaleJ,curveDeg4_scale hdim chamber4_J0]
  have hpos : 1 ≤ curveDeg4 (laid R) (scaleCap4 d J0Class4.1,0) := by
    rw [hs]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (laid_one hp hr (hon γ hγ))
  have hlt : (scaleCap4 d J0Class4.1).1 < p7000 := by simpa [scaleCap4,J0Class4] using hdp
  have hh := static_curve_count_of_mem M F hlo (hhi.trans (by decide)) (laid_prime hp) hdim (chamber4_scale chamber4_J0 d)
    hlt hpos hf hc he hsub hon
  rw [hs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (laid_cost hp hr)
    (by positivity)) (by positivity))

theorem count_flat (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4351)
    (hp : W.IsPrime) (hr : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1)
    (hsub : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (hd : 0 < d) (hdp : d < p7000)
    (hbudget : (d:ℚ) * affineDegree (flatIdeal W) + 1 < ((d+3).choose 3 : ℚ)) :
    (Δ.card:ℚ) ≤ Cstat (b7000 + M.overhead.toNat) * ((d:ℚ) * affineDegree (flatIdeal W)) :=
  count_laid hlo hhi (flat_prime hp) hr hsub (fun γ hγ => laid_mark (hon γ hγ)) hd hdp hbudget

end Ladder
end Rect

end
end Koala7054

end RectFlatCount7054

section RectFreeze7054

set_option maxHeartbeats 430000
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
variable {u del} {M : P1.ModelAt 35503 u del} {Γ : Finset K} {F : P1.FamilyAt 178856 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

variable {t j : Fin 5} {N k : ℕ} {P : Ideal Jets5}

abbrev Extraneous (W : Ideal Poly5) (j : Fin 5) :=
  ∀ m, Separate (flatIdeal W) (liftIdeal W) (rename front3)
    (fun i : Fin m => MvPolynomial.X j ^ (i:ℕ))

theorem freeze (hP : P.IsPrime) (hs : ¬movingAt P t) (hN : N ≤ p7000)
    (f : Fin N → Jets5) (hc : ∀ i, pderiv t (f i) = 0)
    (hf : ∑ i : Fin N, MvPolynomial.X t ^ (i:ℕ) * f i ∈ P) :
    ∀ i, f i ∈ P := by
  induction N with
  | zero => exact fun i => Fin.elim0 i
  | succ N ih =>
    have hd : pderiv t (∑ i : Fin (N+1), MvPolynomial.X t ^ (i:ℕ) * f i) ∈ P :=
      Classical.byContradiction fun hz => hs ⟨_,hf,hz⟩
    let g := fun i : Fin N => (i.succ.val:Jets5) * f i.succ
    have hg (i : Fin N) : pderiv t (g i) = 0 := by
      simp [g,Derivation.leibniz,hc]
    have he : ∑ i : Fin N, MvPolynomial.X t ^ (i:ℕ) * g i ∈ P := by
      rw [Fin.sum_univ_succ,map_add,map_sum] at hd
      simp only [Fin.val_zero,pow_zero,one_mul,hc,zero_add] at hd
      refine (show (∑ i : Fin N, pderiv t (MvPolynomial.X t ^ i.succ.val * f i.succ)) =
          ∑ i : Fin N, MvPolynomial.X t ^ (i:ℕ) * g i from ?_) ▸ hd
      apply Finset.sum_congr rfl
      intro i _
      rw [Derivation.leibniz,pderiv_pow,pderiv_X_self,hc]
      simp only [g,Fin.val_succ,Nat.add_sub_cancel,smul_eq_mul]
      ring
    have hv (i : Fin N) : f i.succ ∈ P := by
      have hm := ih (by omega) g hg he i
      exact (hP.mem_or_mem hm).resolve_left (small_cast5 P (by simp) (by simp;omega))
    intro i
    refine Fin.cases ?_ hv i
    simp only [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul] at hf
    exact (P.add_mem_iff_left (P.sum_mem fun i _ => P.mul_mem_left _ (hv i))).mp hf

end Ladder
end Rect

end
end Koala7054

end RectFreeze7054

section RectArrays7054

set_option maxHeartbeats 500000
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
variable {u del} {M : P1.ModelAt 35503 u del} {Γ : Finset K} {F : P1.FamilyAt 178856 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

variable {t j : Fin 5} {N k : ℕ} {P : Ideal Jets5}


def lines (t j : Fin 5) (N k : ℕ) (a : Fin (N*k)) : Jets5 :=
  let i : Fin N × Fin k := finProdFinEquiv.symm a
  MvPolynomial.X t ^ i.1.val * MvPolynomial.X j ^ i.2.val

lemma Extraneous.lines (he : Extraneous W j) (hp : W.IsPrime) (hs : ¬movingAt (liftIdeal W) t)
    (ht : 3 ≤ t.val) (hn : j ≠ t) (hN : N ≤ p7000) (k : ℕ) :
    Separate (flatIdeal W) (liftIdeal W) (rename front3) (Ladder.lines t j N k) := by
  intro f hf
  let φ : Fin N × Fin k ≃ Fin (N*k) := finProdFinEquiv
  let g := fun a : Fin N =>
    ∑ i : Fin k, (MvPolynomial.X j ^ i.val : Jets5) * rename front3 (f (φ (a,i)))
  have h0 : ∀ i, front3 i ≠ t := by
    intro i h
    have hi : (front3 i).val < 3 := by fin_cases i <;> decide
    rw [h] at hi
    omega
  have hd (a) : pderiv t (g a) = 0 :=
    flat_sum (free_deriv h0) hn (fun i => f (φ (a,i)))
  have hh : ∑ a : Fin N, MvPolynomial.X t ^ a.val * g a ∈ liftIdeal W := by
    rw [←Equiv.sum_comp φ,Fintype.sum_prod_type] at hf
    simpa only [g,Finset.mul_sum,Ladder.lines,φ,Equiv.symm_apply_apply,mul_assoc] using hf
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  intro a
  obtain ⟨⟨i,l⟩,rfl⟩ := φ.surjective a
  exact he k (fun b => f (φ (i,b))) (freeze hP hs hN g hd hh i) l

lemma extraneous_single (he : Extraneous W j) (k : ℕ) :
    Separate (flatIdeal W) (liftIdeal W) (rename front3) (Ladder.lines t j 1 k) := by
  rw [show lines t j 1 k = (fun a =>
       MvPolynomial.X j ^ ((finProdFinEquiv.symm a : Fin 1 × Fin k).2:ℕ)) from ?_]
  · intro f hf
    let φ : Fin 1 × Fin k ≃ Fin (1*k) := finProdFinEquiv
    rw [←Equiv.sum_comp φ,Fintype.sum_prod_type,Fin.sum_univ_one] at hf
    simp only [φ,Equiv.symm_apply_apply] at hf
    intro a
    obtain ⟨⟨i,l⟩,rfl⟩ := φ.surjective a
    fin_cases i
    exact he k (fun b => f (φ (0,b))) hf l
  · funext a
    simp [lines]

end Ladder
end Rect

end
end Koala7054

end RectArrays7054

section RectGroupSpan7054

set_option maxHeartbeats 430000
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
variable {u del} {M : P1.ModelAt 35503 u del} {Γ : Finset K} {F : P1.FamilyAt 178856 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

variable {t j : Fin 5} {N k : ℕ} {P : Ideal Jets5}


lemma group_span {n : ℕ} {U : Set Exponent} [Finite U]
    (h : Separate (flatIdeal W) (liftIdeal W) (rename front3) (lines t j N (m+1)))
    (hh : ∀ i : Fin N, MvPolynomial.X t ^ i.val ∈ restrictSupport BaseField U) :
    N * (m+1) * affineHilbertFunction (flatIdeal W) n ≤
      rankQ (U + (m • segment j + n • slab J0Class4 0)) (geo W) := by
  rw [←add_assoc]
  have fm : Finite ↥(m • segment j) := by
    clear h
    induction m with
    | zero => rw [zero_smul];infer_instance
    | succ m ih =>
      have hf : (segment j).Finite := by unfold segment;exact (Set.finite_singleton _).insert _
      rw [succ_nsmul]
      exact ((Set.toFinite _).add hf).to_subtype
  have fn : Finite ↥(n • slab J0Class4 0) := by
    rw [slab,zero_smul,add_zero,support4Cap5_nsmul chamber4_J0]
    infer_instance
  have : Finite ↥(U + m • segment j + n • slab J0Class4 0) :=
    (((Set.toFinite _).add (Set.toFinite _)).add (Set.toFinite _)).to_subtype
  rw [rank_spread]
  have hs (i : Fin (N*(m+1))) : lines t j N (m+1) i ∈ restrictSupport BaseField (U + m • segment j) := by
    let a : Fin N × Fin (m+1) := finProdFinEquiv.symm i
    exact spread_product (hh a.1) (pow_fit j (Nat.le_of_lt_succ a.2.isLt))
  apply h.lower hs
  intro f hf
  rw [mem_restrictSupport_iff,support_rename_of_injective (show Function.Injective front3 by decide)]
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  have h0 : 0 ∈ slab J0Class4 0 := ⟨_,zero_mem_support4Cap5 _,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
  refine Set.nsmul_subset_nsmul_right h0 ((le_totalDegree hx).trans hf) ?_
  change (∑ i ∈ x.support, Finsupp.single (front3 i) (x i)) ∈ (∑ i ∈ x.support, x i) • slab J0Class4 0
  rw [←Finset.sum_nsmul_assoc]
  apply Set.finsetSum_mem_finsetSum
  intro i _
  simpa [←Finsupp.single_smul] using Set.nsmul_mem_nsmul (n:=x i) (spatial_unit (front3 i) (by fin_cases i <;> decide))

end Ladder
end Rect

end
end Koala7054

end RectGroupSpan7054

section RectGroupDegree7054

set_option maxHeartbeats 430000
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
variable {u del} {M : P1.ModelAt 35503 u del} {Γ : Finset K} {F : P1.FamilyAt 178856 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

variable {t j : Fin 5} {N k : ℕ} {P : Ideal Jets5}


attribute [local instance] Shape.finite

lemma group_degree {b : ℕ} {B : Shape} (hw : Bound W 2)
    (hc : ∀ i ∈ ({3,4} : Finset (Fin 5)), B.B i = extraBox j b)
    (hs : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1)
    (h : ∀ k, Separate (flatIdeal W) (liftIdeal W) (rename front3) (lines t j N k)) :
    N * (2 * b * affineDegree (flatIdeal W)) ≤ mass B W {3,4} := by
  let I : Finset (Fin 5) := {3,4}
  have hi : I.card = 2 := by decide
  obtain ⟨M,hM⟩ := top (I:=I) B.zero hw (by decide) hc
  obtain ⟨v,hv,ha⟩ := patch B (fun i : Fin N => MvPolynomial.X t ^ i.val) M
  have hstep := hM v hv
  rw [hi] at hstep
  obtain ⟨K,hL⟩ := line_lead hs b
  let A (n : ℕ) : ℚ := (N * (2*n*b+1) * affineHilbertFunction (flatIdeal W) (2*n) : ℕ)
  have h' (n : ℕ) (hn : K ≤ n) :
      (shiftD^[2] A) n = N * (2 * b * affineDegree (flatIdeal W)) * 2^2 := by
    rw [mul_assoc (N:ℚ),←hL _ hn]
    rw [Function.iterate_succ_apply',Function.iterate_one,Function.iterate_succ_apply',Function.iterate_one]
    simp only [shiftD,A,Nat.cast_mul,mul_sub,mul_assoc]
  suffices h1 : (N:ℚ) * (2 * b * affineDegree (flatIdeal W)) * 2^2 ≤ mass B W I * 2^2 from
    le_of_mul_le_mul_right h1 (by norm_num)
  refine limit 2 h' (fun n _ => hstep n) ?_
  intro n _
  rw [sequence,scaled]
  exact Nat.cast_le.mpr (group_span (h _) ha)

end Ladder
end Rect

end
end Koala7054

end RectGroupDegree7054

section RectFlatCharge7054

set_option maxHeartbeats 430000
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
variable {u del} {M : P1.ModelAt 35503 u del} {Γ : Finset K} {F : P1.FamilyAt 178856 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

variable {t j : Fin 5} {N k : ℕ} {P : Ideal Jets5}


lemma charge_axis {b : ℕ} {B : Shape} (hp : W.IsPrime) (hw : Bound W 2)
    (hc : ∀ i ∈ ({3,4} : Finset (Fin 5)), B.B i = extraBox j b)
    (hs : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1)
    (he : Extraneous W j) (ht : 3 ≤ t.val) (hn : j ≠ t)
    (hk : 1 ≤ k) (hN : N ≤ p7000) (h : movingAt (liftIdeal W) t → N ≤ k) :
    N * (2 * b * affineDegree (flatIdeal W)) ≤ (k:ℚ) * mass B W {3,4} := by
  have h0 : 0 ≤ 2 * (b:ℚ) * affineDegree (flatIdeal W) :=
    mul_nonneg (by positivity) (affineDegree_nonneg _)
  have hv := surface_degree hw hc hs he
  by_cases ha : movingAt (liftIdeal W) t
  · exact mul_le_mul (Nat.cast_le.mpr (h ha)) hv h0 (by positivity)
  · apply (group_degree hw hc hs (he.lines hp ha ht hn hN)).trans
    exact le_mul_of_one_le_left (h0.trans hv) (by exact_mod_cast hk)

lemma flat_charge {b : ℕ} {D₁ D₂ : Bounds} {u v : ℕ} (hp : W.IsPrime)
    (hw : Bound W 2) (hd : d5 W = 2)
    (hs : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1)
    (hZ : ∀ i ∈ ({3,4} : Finset (Fin 5)), D₁.c i = (ray3,b) ∧ D₁.b i = 0)
    (hV : ∀ i ∈ ({3,4} : Finset (Fin 5)), D₂.c i = J0Class4 ∧ D₂.b i = b)
    (hk : 1 ≤ k) (hu : u ≤ p7000) (hv : v ≤ p7000)
    (h₁ : movingAt (liftIdeal W) 4 → u ≤ k) (h₂ : movingAt (liftIdeal W) 3 → v ≤ k) :
    u * (2 * b * affineDegree (flatIdeal W)) ≤ (k:ℚ) * mass D₁.shape W {3,4} ∨
    v * (2 * b * affineDegree (flatIdeal W)) ≤ (k:ℚ) * mass D₂.shape W {3,4} := by
  obtain ⟨j,hj,h⟩ := free_slot hp hd hs
  rcases hj with rfl|rfl
  · left
    refine charge_axis hp hw ?_ hs h (by decide) (by decide) hk hu h₁
    intro i hi
    rw [columnZ]
    change slab (scaleClass4 2 (D₁.c i)) (2 * D₁.b i) = _
    rw [(hZ i hi).1,(hZ i hi).2,mul_zero]
  · right
    refine charge_axis hp hw ?_ hs h (by decide) (by decide) hk hv h₂
    intro i hi
    rw [columnV]
    change slab (scaleClass4 2 (D₂.c i)) (2 * D₂.b i) = _
    rw [(hV i hi).1,(hV i hi).2]

end Ladder
end Rect

end
end Koala7054

end RectFlatCharge7054
