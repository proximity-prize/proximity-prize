import ProximityPrize.SubmissionLower.ProofRectNet7054

set_option autoImplicit false
set_option Elab.async false

section RectDispatch7054

set_option maxHeartbeats 580000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtDispatch : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

structure Prices (B : Bills) (M : P1.ModelAt 35387 u del) (f r s : Poly5) where
  base : B.cover f r s
  full : uniform B.one.D
  low : B.one.w = 1
  one : 1 ≤ B.one.rate
  d : ℕ
  b : ℕ
  flat : FlatRate M B.flat b d
  core : CurveRate M B.column f r s
  coreLive : core.openSlot
  col : B.column.w = 1
  high : CurveRate M B.surface f r s
  highLive : high.graphSlot
  spatial : Bounds
  sch : Scheme spatial f r s
  j : coversSpatial spatial
  small : area spatial < p7000
  deg : ∀ a ∈ [f,r,s], a.natDegree < p7000

lemma Prices.column (h : Prices B M f r s) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (ha : A ⊆ Γ) (hh : Seen f r s W) (hd : d5 W = 2)
    (he : ¬movingAt (liftIdeal W) 4) : pays B.column M F A f r s W := by
  have hp := pillar_of_frozen (W:=W) (by rw [of_three];exact hh.2) h.deg he
  exact h.core.column h.coreLive rule hm ha h.base.2.2.1 (by rw [h.col];exact heavy.one hh) hd hp

lemma Prices.ordinary (h : Prices B M f r s) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (ha : A ⊆ Γ) (hh : Seen f r s W) (hd : d5 W = 2)
    (ht : ∀ γ ∈ A, localBound (triple f r s) (mark M F γ) 2)
    (hcl : clear M F A f r s)
    (hw : movingAt (liftIdeal W) 4 → heavy B.flat.w f r s W)
    (hg : transverse3 W → heavy B.surface.w f r s W) : B.paid M F A f r s W := by
  by_cases h0 : ∀ E : Finset K, E ⊆ A → (∀ γ ∈ E, W ≤ mark M F γ) → E.card ≤ 1
  · exact .inl (low_charge h.full h.low h.one h.base.1 hh hd h0)
  by_cases he : movingAt (liftIdeal W) 4
  · have hp : graph parameter ∉ W := fun hz => h0 (hcl W hh hd hz)
    push Not at h0
    obtain ⟨E,hE,hmark,hcard⟩ := h0
    have hy := y_varies hh.2.isPrime hmark hcard (hE.trans ha)
    rcases spatial_alternative hh.2.isPrime (hh.bounded h.sch) h.j
        ((hh.cost h.sch).trans_lt h.small) hy with hx|hx
    · exact .inr (.inr (.inr (h.high.graph h.highLive rule hm ha h.base.2.2.2 (hg hx) hd hp hcl ht)))
    exact .inr (.inl (h.flat.use hm ha h.base.2.1 (hw he) hd he hx))
  exact .inr (.inr (.inl (h.column rule hm ha hh hd he)))

end Ladder
end Rect

end
end Koala7054

end RectDispatch7054

section RectSummary7054

set_option maxHeartbeats 540000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtSummary : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

def fullAt (W : Ideal Poly5) (f r s : Poly5) (m g : ℕ) :=
  orderAt W m g f ∧ orderAt W m g r ∧ orderAt W m g s

theorem Prices.charge (h : Prices B M f r s) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (ha : A ⊆ Γ)
    (ht : ∀ γ ∈ A, localBound (triple f r s) (mark M F γ) 2)
    (hcl : clear M F A f r s)
    (hsub : Δ ⊆ A)
    (ho : ∀ γ ∈ Δ, ∃ W, (triple f r s).IsMinimalPrime W ∧ W ≤ mark M F γ ∧
      (movingAt (liftIdeal W) 4 → heavy B.flat.w f r s W) ∧
      (transverse3 W → heavy B.surface.w f r s W)) :
    (Δ.card:ℚ) ≤ B.total := by
  apply Bills.sum h.base hsub (M:=M) (F:=F)
  intro γ hγ
  obtain ⟨W,hw,hW,h1,h2⟩ := ho γ hγ
  have hb := ht γ (hsub hγ)
  have hv := hb.three (point_prime _ _) (hw.le.trans hW)
  have hh := hb.dimension (Rect.below.triple_bound f r s) (dim_point _ _) hw hW
  exact ⟨W,h.ordinary rule hm ha ⟨⟨_,_,hv,hW⟩,hw⟩ hh ht hcl h1 h2,hW⟩

theorem Prices.rect (h : Prices B M f r s) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (ha : A ⊆ Γ)
    (ht : ∀ γ ∈ A, localBound (triple f r s) (mark M F γ) 2)
    (hcl : clear M F A f r s) (hsub : Δ ⊆ A)
    (hv : B.flat.w = g+1) (hw : B.surface.w = (m+1)*(g+1))
    (hm₁ : m < p7000) (hg₁ : g < p7000)
    (ho : ∀ γ ∈ Δ, ∃ W, (triple f r s).IsMinimalPrime W ∧ W ≤ mark M F γ ∧
      fullAt W f r s m g) : (Δ.card:ℚ) ≤ B.total := by
  refine h.charge rule hm ha ht hcl hsub ?_
  intro γ hγ
  obtain ⟨W,h₁,h₂,hf,hr,hs⟩ := ho γ hγ
  have h₃ : Seen f r s W :=
    ⟨⟨_,_,(ht γ (hsub hγ)).three (point_prime _ _) (h₁.le.trans h₂),h₂⟩,h₁⟩
  refine ⟨W,h₁,h₂,fun he => ?_,fun he => ?_⟩
  · rw [hv]
    exact heavy.mobile h₃ he hg₁ hf hr hs
  · rw [hw]
    exact heavy.main h₃ he hm₁ hg₁ hf hr hs

end Ladder
end Rect

end
end Koala7054

end RectSummary7054

section RectRankOne7054

set_option maxHeartbeats 520000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtRankOne : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

lemma rank_one (hd : d5 W = 1) (hy : Transcendental BaseField (gen (liftIdeal W) 0)) :
    (affineHilbertPolynomial (flatIdeal W)).natDegree = 1 := by
  have hu := natDegree_affineHilbertPolynomial_le_of_injective (liftFlat W)
    Ideal.quotientMap_injective
  change (affineHilbertPolynomial (flatIdeal W)).natDegree ≤ (affineHilbertPolynomial (liftIdeal W)).natDegree at hu
  have ht := y_flat hy
  have h0 : (affineHilbertPolynomial (flatIdeal W)).natDegree ≠ 0 := by
    intro hh
    have := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hh
    exact ht ((Algebra.IsAlgebraic.of_finite _ _).isAlgebraic _)
  change (affineHilbertPolynomial (liftIdeal W)).natDegree = 1 at hd
  omega

lemma lower_missing (hp : W.IsPrime) (hw : Bound W 1)
    (hd : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1)
    (he : ¬∃ x y, Axes (liftIdeal W) x y) (hc : D.c 4 = J0Class4) (hb : D.b 4 = 0) :
    (p7000:ℚ) * affineDegree (flatIdeal W) ≤ mass D.shape W {4} := by
  have hs : ∀ i, (front3 i).val < 3 := by decide
  have hf : FitsProjection D.shape {4} front3 :=
    .spatial (by simp) (by decide) hs (by
      intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨hc,hb⟩)
  apply le_of_not_gt
  exact fun ht => he (independent_axes (Ideal.map_isPrime_of_equiv _) (by simpa using hw)
    hf hd (fun _ => Iff.rfl) hs ht)

end Ladder
end Rect

end
end Koala7054

end RectRankOne7054

section RectNarrow7054

set_option maxHeartbeats 495000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtNarrow : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

def Survey (D : Bounds) := D.c 4 = unitClass4 ∧ D.b 4 = 1

lemma survey_unit (i : Fin 5) : Finsupp.single i 1 ∈ slab unitClass4 1 := by
  by_cases he : i = 4
  · subst i
    refine ⟨_,zero_mem_support4Cap5 _,_,?_,zero_add _⟩
    exact (last_interval 1 _).mpr ⟨1,le_rfl,rfl⟩
  refine ⟨_,?_,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
  fin_cases i <;> simp [Support4Cap5,unitClass4,unitCap4] at he ⊢

lemma Survey.fits {σ : Type} {φ : σ → Fin 5} (h : Survey D) (hi : Function.Injective φ) :
    FitsProjection D.shape {4} φ := by
  apply FitsProjection.of_slab (by simp) hi (fun i => survey_unit (φ i))
  intro i hh
  obtain rfl := mem_singleton.mp hh
  exact h

lemma Survey.minimum (hu : Survey D) (hp : W.IsPrime) (hw : Bound W 1) (hd : d5 W = 1) :
    1 ≤ mass D.shape W {4} := by
  have ht : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  refine le_trans (Koala7000.StaticSurface.one_le_affineDegree_of_natDegree_le_one ht.ne_top hd.le)
    (projection (by simpa using hw) (hu.fits Function.injective_id) hd ?_)
  ext x
  change rename id x ∈ liftIdeal W ↔ x ∈ liftIdeal W
  simp

lemma Survey.lower (hu : Survey D) (hp : W.IsPrime) (hw : Bound W 1)
    (hd : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1)
    (he : ¬∃ x y, Axes (liftIdeal W) x y) :
    (p7000:ℚ) * affineDegree (flatIdeal W) ≤ mass D.shape W {4} := by
  apply le_of_not_gt
  exact fun ht => he (independent_axes (Ideal.map_isPrime_of_equiv _) (by simpa using hw)
    (hu.fits (show Function.Injective front3 by decide)) hd (fun _ => Iff.rfl) (by decide) ht)

end Ladder
end Rect

end
end Koala7054

end RectNarrow7054

section RectOneFee7054

set_option maxHeartbeats 535000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtOneFee : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

structure Ceiling (D : Bounds) (M : P1.ModelAt 35387 u del) (d : ℕ) : Prop where
  survey : Survey D
  low : 0 < d
  high : d < p7000
  ample : d * area D + p7000 < ((d+3).choose 3 : ℚ) * p7000
  limit : (Cstat (b7000+M.overhead.toNat):ℚ) * d ≤ p7000

theorem Ceiling.pass (h : Ceiling D M d) (hm : RangeOK M)
    (hp : W.IsPrime) (hw : Bound W 1) (hd : d5 W = 1)
    (hD : mass D.shape W {4} ≤ area D) (hs : Δ ⊆ Γ)
    (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (he : 1 < Δ.card → ¬∃ x y, Axes (liftIdeal W) x y) :
    (Δ.card:ℚ) ≤ mass D.shape W {4} := by
  by_cases hh : 1 < Δ.card
  · have hy := y_varies hp hon hh hs
    have h1 := rank_one hd hy
    have hx := h.survey.lower hp hw h1 (he hh)
    have hl : (d:ℚ) * affineDegree (flatIdeal W) + 1 < ((d+3).choose 3 : ℚ) := by
      apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg p7000)
      calc
        _ = d * (p7000 * affineDegree (flatIdeal W)) + p7000 := by ring
        _ ≤ d * area D + p7000 := add_le_add_left (mul_le_mul_of_nonneg_left (hx.trans hD) (by positivity)) _
        _ < _ := h.ample
    have hu := count_flat hm.lo hm.hi hp h1 hs hon h.low h.high hl
    refine hu.trans ?_
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right h.limit (affineDegree_nonneg _)).trans hx
  exact le_trans (by exact_mod_cast le_of_not_gt hh : (Δ.card:ℚ) ≤ 1) (h.survey.minimum hp hw hd)

end Ladder
end Rect

end
end Koala7054

end RectOneFee7054

section RectTrack7054

set_option maxHeartbeats 540000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtTrack : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

def Passes (D : Bounds) (l : List Poly5) (g₀ : Ideal Poly5 → Poly5) :=
  allot D l 3 {4} ∧ ∀ V, Size (g₀ V) (D.c 3) (D.b 3)

lemma Passes.price (h : Passes D l g₀) (hm : Meets l g₀ w W) :
    (w:ℚ) * mass D.shape W {4} ≤ area D := by
  have he := Routed.sum (D:=D) (by decide : (3:Fin 5) ∉ ({4}:Finset (Fin 5))) h.1
    (fun V => D.fits _ (h.2 V)) {W} (fun V hV => by
      obtain rfl := mem_singleton.mp hV
      exact hm.1)
  rw [sum_singleton] at he
  have hb : Bound W 1 := hm.1.bound (by simpa using h.1.1)
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.2)
    (mass_nonneg _ _ _ (by simpa using hb))) he

lemma Meets.one (hm : Routed l g₀ W) : Meets l g₀ 1 W := by
  have := hm.prime
  obtain ⟨V,hv,he⟩ := Ideal.exists_minimalPrimes_le hm.below
  refine ⟨hm,hm.single (Koala6979.Solve15.branch_mem.mpr ⟨hv,he⟩) ?_⟩
  apply ENat.natCast_le_natCast.mp
  rw [cycles hv,Nat.cast_one]
  exact one_le_localLength hv

lemma Passes.bound (h : Passes D l g₀) (hm : Routed l g₀ W) : Bound W 1 :=
  hm.bound (by simpa using h.1.1)

lemma Passes.scale (h : Passes D l g₀) (hm : Routed l g₀ W) :
    mass D.shape W {4} ≤ area D := by
  simpa using h.price (Meets.one hm)

end Ladder
end Rect

end
end Koala7054

end RectTrack7054

section RectSmallOne7054

set_option maxHeartbeats 470000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtSmallOne : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

def missing (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ)
    (A : Finset K) (W : Ideal Poly5) :=
  d5 W = 1 ∧ (∀ E : Finset K, E ⊆ A → (∀ γ ∈ E, W ≤ mark M F γ) →
    1 < E.card → ¬∃ x y, Axes (liftIdeal W) x y)

lemma Passes.sparse (h : Passes D l g₀) (p : Ceiling D M d) (hm : RangeOK M)
    (ha : A ⊆ Γ) (hs : Δ ⊆ A)
    (ho : ∀ γ ∈ Δ, ∃ W, Routed l g₀ W ∧ missing M F A W ∧ W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ area D := by
  let H := fun W => Routed l g₀ W ∧ missing M F A W
  have hh (γ) (hγ : γ ∈ Δ) : ∃ W, Meets l g₀ 1 W ∧ H W ∧ W ≤ mark M F γ := by
    obtain ⟨W,hW,h₁,h₂⟩ := ho γ hγ
    exact ⟨W,Meets.one hW,⟨hW,h₁⟩,h₂⟩
  have he := routed_count (D:=D) (by decide : (3:Fin 5) ∉ ({4}:Finset (Fin 5)))
    h.1 h.2 (zero_le_one : (0:ℚ) ≤ 1) H hh (by
      intro W hp hw hW E hE hh'
      rw [one_mul]
      exact p.pass hm hp hw hW.2.1 (h.scale hW.1) ((hE.trans hs).trans ha)
        hh' (hW.2.2 E (hE.trans hs) hh'))
  simpa using he

end Ladder
end Rect

end
end Koala7054

end RectSmallOne7054

section RectLeaf7054

set_option maxHeartbeats 580000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtLeaf : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

lemma Passes.pierce (h : Passes D l g₀) (hw : 0 < w) (hs : Δ ⊆ Γ)
    (hf : Size (graph parameter) (D.c 4) (D.b 4))
    (ho : ∀ γ ∈ Δ, ∃ W, Meets l g₀ w W ∧ d5 W = 1 ∧ graph parameter ∉ W ∧ W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ area D / w := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hw : (0:ℚ) < w),mul_comm]
  let H := fun W => d5 W = 1 ∧ graph parameter ∉ W
  have hh (γ) (hγ : γ ∈ Δ) : ∃ W, Meets l g₀ w W ∧ H W ∧ W ≤ mark M F γ := by
    obtain ⟨W,hW,h₁,h₂,h₃⟩ := ho γ hγ
    exact ⟨W,hW,⟨h₁,h₂⟩,h₃⟩
  have he := routed_count (D:=D) (by decide : (3:Fin 5) ∉ ({4}:Finset (Fin 5)))
    h.1 h.2 (zero_le_one : (0:ℚ) ≤ 1) H hh (by
      intro W hp hW h₁ E hE hmap
      rw [one_mul]
      have hx : Proper D M F E W := ⟨_,hf,h₁.2,fun _ _ => graph_mem _ _⟩
      exact hx.count hp h₁.1 hW (hE.trans hs) hmap)
  simpa using he

lemma Passes.degree (h : Passes D l g₀) (hw : 0 < w) (ha : area D ≤ (w:ℚ)*n)
    (hc : leClass4 unitClass4 (D.c 0)) (he : D.c 4 = UClass4)
    (hr : Meets l g₀ w W) (hd : d5 W = 1) (hp : graph parameter ∈ W) :
    curveDeg4 (ordinary W) UClass4 ≤ (n:ℚ) := by
  have hh : W = locus parameter (ordinary W) := on_graph hp
  have hu : d4 (ordinary W) = 1 := (locus_dim _ _).symm.trans ((congrArg d5 hh.symm).trans hd)
  have hb := h.bound hr.1
  have hx := mass_curve D hc parameter (small_curve (C:=ordinary W) (hr.1.prime.comap _) hu).1
    (show Bound (locus parameter (ordinary W)) 1 by rwa [←hh])
  rw [←hh,he] at hx
  exact hx.trans (le_of_mul_le_mul_left ((h.price hr).trans ha) (Nat.cast_pos.mpr hw))

end Ladder
end Rect

end
end Koala7054

end RectLeaf7054

section RectSeedFee7054

set_option maxHeartbeats 560000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtSeedFee : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

def alone (c : Cap4) (W : Ideal Poly5) := ∃ l, apart l (ordinary W) ∧ Spaced c l

structure CurveEnd (M : P1.ModelAt 35387 u del) (R : Ledger) (l : List Poly5)
    (g₀ : Ideal Poly5 → Poly5) where
  limit : Bounds
  n : ℕ
  c : Cap4
  L : Cap4
  rate : RateOK R.D R.rate
  valid : Valid R.D M R.rate L
  fit : Fit c L n
  first : Passes R.D l g₀
  last : Passes limit l g₀
  lead : leClass4 unitClass4 (limit.c 0)
  tail : limit.c 4 = UClass4
  area_bound : area limit ≤ (R.w:ℚ)*n
  small : n < p7000

lemma CurveEnd.bill (h : CurveEnd M R l g₀) (hm : RangeOK M) (rule : IsolatedJet22JSpec7014)
    (hs : Δ ⊆ Γ) (hr : Meets l g₀ R.w W) (hd : d5 W = 1) (hp : graph parameter ∈ W)
    (hc : alone h.c W) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {4} := by
  have hh : W = locus parameter (ordinary W) := on_graph hp
  have hu : d4 (ordinary W) = 1 := (locus_dim _ _).symm.trans ((congrArg d5 hh.symm).trans hd)
  have hb := h.first.bound hr.1
  have ht : (ordinary W).IsPrime := hr.1.prime.comap _
  have hx := mass_curve R.D h.rate.lead parameter (small_curve ht hu).1
    (show Bound (locus parameter (ordinary W)) 1 by rwa [←hh])
  rw [←hh] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx R.nn)
  refine h.rate.use rule hm ht hu hs (fun γ hγ => at_ordinary (hon γ hγ)) ?_
  intro hq _
  obtain ⟨l',h₀,h₁⟩ := hc
  exact hq.fit h.valid h.small (h.last.degree R.pos h.area_bound h.lead h.tail hr hd hp)
    (h₀.cover hq h₁) h.fit

end Ladder
end Rect

end
end Koala7054

end RectSeedFee7054

section RectOrigin7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtOrigin : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

lemma CurveEnd.total (h : CurveEnd M R l g₀) (hm : RangeOK M) (rule : IsolatedJet22JSpec7014)
    (hs : Δ ⊆ Γ) (ho : ∀ γ ∈ Δ, ∃ W, Meets l g₀ R.w W ∧ d5 W = 1 ∧
      graph parameter ∈ W ∧ alone h.c W ∧ W ≤ mark M F γ) : (Δ.card:ℚ) ≤ R.total := by
  rw [Ledger.total,le_div_iff₀ (Nat.cast_pos.mpr R.pos : (0:ℚ) < R.w),mul_comm]
  let H := fun W => Meets l g₀ R.w W ∧ d5 W = 1 ∧ graph parameter ∈ W ∧ alone h.c W
  have hh (γ) (hγ : γ ∈ Δ) : ∃ W, Meets l g₀ R.w W ∧ H W ∧ W ≤ mark M F γ := by
    obtain ⟨W,hW,h₁,h₂,h₃,h₄⟩ := ho γ hγ
    exact ⟨W,hW,⟨hW,h₁,h₂,h₃⟩,h₄⟩
  exact routed_count (D:=R.D) (by decide : (3:Fin 5) ∉ ({4}:Finset (Fin 5)))
    h.first.1 h.first.2 R.nn H hh (by
      rintro W _ _ ⟨hW,h₁,h₂,h₃⟩ E hE hmap
      exact h.bill hm rule (hE.trans hs) hW h₁ h₂ h₃ hmap)

structure EndFees (M : P1.ModelAt 35387 u del) (l : List Poly5)
    (g₀ : Ideal Poly5 → Poly5) where
  D₁ : Bounds
  D₂ : Bounds
  R : Ledger
  d : ℕ
  first : Passes D₁ l g₀
  next : Passes D₂ l g₀
  ceiling : Ceiling D₁ M d
  graphable : Size (graph parameter) (D₂.c 4) (D₂.b 4)
  last : CurveEnd M R l g₀

def EndFees.total (h : EndFees M l g₀) := area h.D₁ + (area h.D₂ / h.R.w + h.R.total)

end Ladder
end Rect

end
end Koala7054

end RectOrigin7054
