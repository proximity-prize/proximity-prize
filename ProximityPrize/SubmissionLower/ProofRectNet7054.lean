import ProximityPrize.SubmissionLower.ProofRectRankAt7054

set_option autoImplicit false
set_option Elab.async false

section RectNet7054

set_option maxHeartbeats 730000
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
local instance rtNet : CommRing Poly5 := inferInstance


def ready (D : Bounds) (M : P1.ModelAt 35387 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178914 M Γ) (A : Finset K) (κ : ℚ) (W : Ideal Poly5) :=
  ∀ V, trait W (graph parameter) V → Several (ordinary V) →
    ∀ Δ : Finset K, Δ ⊆ A → 1 < Δ.card → (∀ γ ∈ Δ, V ≤ mark M F γ) →
      Eligible D M κ (locus parameter (ordinary V))

lemma surface_price (ho : RateOK D κ) (hp : W.IsPrime) (hw : Bound W 2)
    (ha : graph parameter ∉ W) (hd : d5 W = 2)
    (hg : Size (graph parameter) (D.c 3) (D.b 3)) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hh : ready D M F A κ W) (hs : Δ ⊆ Γ) (hA : Δ ⊆ A)
    (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ κ * mass D.shape W {3,4} := by
  let P := trait W (graph parameter)
  let Q := fun V γ => V ≤ mark M F γ
  have hall (γ) (hγ : γ ∈ Δ) : ∃ V, P V ∧ Q V γ := by
    have := point_prime parameter (jetPoint M F γ)
    exact Ideal.exists_minimalPrimes_le (show W ⊔ Ideal.span {graph parameter} ≤ mark M F γ from
      sup_le (hon γ hγ) ((Ideal.span_singleton_le_iff_mem _).mpr (graph_mem _ _)))
  have h0 := zero_le_one.trans ho.rate
  rw [←one_mul (Δ.card : ℚ)]
  apply fiber_charge Δ P Q 1 (fun V => κ * mass D.shape V {4}) _ hall
  · intro V hv E he hq
    change trait W (graph parameter) V at hv
    obtain ⟨ee,dv,_⟩ := on_parameter hv hp hd ha
    have bv := after_prime hp (d:=1) hw ha hv.le
    have pp : (ordinary V).IsPrime := hv.isPrime.comap _
    have hx := mass_curve D ho.lead parameter (small_curve pp dv).1
      (show Bound (locus parameter (ordinary V)) 1 by rwa [←ee])
    rw [←ee] at hx
    rw [one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx h0)
    exact ho.use rule hm pp dv (he.trans hs) (fun γ hγ => at_ordinary (hq γ hγ))
      (fun hc hE => hh V hv hc E (he.trans hA) hE hq)
  · intro T ht
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ h0
    have hv := divisor D.shape W {4} 3 hp (by decide) hw _ (D.fits _ hg) ha T id
      (fun _ => 1) (Set.injOn_id _) (fun V hV => ⟨ht V hV,by simpa using one_le_localLength (ht V hV)⟩)
    simpa using hv

end Ladder
end Rect

end
end Koala7054

end RectNet7054

section RectBridge7054

set_option maxHeartbeats 480000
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
local instance rtBridge : CommRing Poly5 := inferInstance


def clear (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ)
    (A : Finset K) (f r s : Poly5) :=
  ∀ W, Seen f r s W → d5 W = 2 → graph parameter ∈ W →
    ∀ E : Finset K, E ⊆ A → (∀ γ ∈ E, W ≤ mark M F γ) → E.card ≤ 1

lemma clear.of_area (hh : Scheme D f r s)
    (hc : ∀ i ∈ ({3,4} : Finset (Fin 5)), D.c i = unitClass4 ∧ D.b i = 1)
    (ht : area D < p7000) : clear M F A f r s := by
  intro W hw hd hp E he hm
  exact gate_small hw.2.isPrime (hw.bounded hh) hd hc
    ((hw.cost hh).trans_lt ht) hm hp

lemma clear.proper (h : clear M F A f r s)
    (ht : ∀ γ ∈ A, localBound (triple f r s) (mark M F γ) 2)
    (hc : C.IsPrime) (hd : d4 C = 1) (hi : triple f r s ≤ locus parameter C)
    (he : Δ ⊆ A) (hn : 1 < Δ.card) (hm : ∀ γ ∈ Δ, locus parameter C ≤ mark M F γ) :
    apart [f,r,s] C := by
  refine apart.of_proper hc hd (by rw [of_three];exact hi) ?_
  intro W hw hle
  rw [of_three] at hw
  obtain ⟨γ,hγ⟩ := card_pos.mp (show 0 < Δ.card by omega)
  have hb := ht γ (he hγ)
  have hx := hle.trans (hm γ hγ)
  have hh := hb.dimension (Rect.below.triple_bound f r s) (dim_point _ _) hw hx
  have hu := hb.three (point_prime _ _) (hw.le.trans hx)
  refine ⟨hh,fun hg => hn.not_ge ?_⟩
  exact h W ⟨⟨_,_,hu,hx⟩,hw⟩ hh hg Δ he (fun δ hδ => hle.trans (hm δ hδ))

end Ladder
end Rect

end
end Koala7054

end RectBridge7054

section RectNormalPrice7054

set_option maxHeartbeats 480000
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
local instance rtNormalPrice : CommRing Poly5 := inferInstance


theorem graph_price (hh : Seen f r s W) (hd : d5 W = 2)
    (hp : graph parameter ∉ W) (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (ho : RateOK D κ) (hD : Scheme D f r s)
    (hg : Size (graph parameter) (D.c 3) (D.b 3))
    (hD' : Ceil D' f r s w n) (hg' : Size (graph parameter) (D'.c 3) (D'.b 3))
    (hw : (w : ℕ∞) ≤ localLength (triple f r s) W hh.2.isPrime)
    (hc : Spaced c [f,r,s]) (hv : Valid D M κ L) (ρ : Fit c L n)
    (hcl : clear M F A f r s)
    (ht : ∀ γ ∈ A, localBound (triple f r s) (mark M F γ) 2)
    (hs : Δ ⊆ Γ) (hb : Δ ⊆ A) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ κ * mass D.shape W {3,4} := by
  refine surface_price ho hh.2.isPrime (hh.bounded hD) hp hd hg rule hm ?_ hs hb hon
  intro V he hs' E he' hn hmem
  obtain ⟨ee,dv,hWV⟩ := on_parameter he hh.2.isPrime hd hp
  have hi := hh.2.le.trans hWV
  have h₁ := hD'.fiber hh hw hp hd hg' he
  refine hs'.fit hv hD'.small h₁ (apart.cover ?_ hs' hc) ρ
  exact hcl.proper ht hs'.hp dv (by rwa [←ee]) he' hn (by rwa [←ee])

end Ladder
end Rect

end
end Koala7054

end RectNormalPrice7054

section RectSolo7054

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


lemma degree_two {P : Ideal Jets5} (hp : P ≠ ⊤)
    (hd : (affineHilbertPolynomial P).natDegree = 2) : 1 ≤ affineDegree P := by
  set H := affineHilbertPolynomial P
  obtain ⟨N,h⟩ := exists_eval_affineHilbertPolynomial P
  have hx (x : ℚ) : H.eval x = H.coeff 0 + H.coeff 1 * x + H.coeff 2 * x^2 := by
    conv_lhs => rw [H.as_sum_range_C_mul_X_pow,hd]
    simp [Finset.sum_range_succ]
  have he : affineDegree P = (affineHilbertFunction P (N+2) : ℚ) + affineHilbertFunction P N -
      2 * affineHilbertFunction P (N+1) := by
    rw [←h _ (by omega : N ≤ N+2),← h N le_rfl,←h _ (by omega : N ≤ N+1),hx,hx,hx,
      affineDegree,Polynomial.leadingCoeff,hd]
    push_cast
    norm_num [Nat.factorial]
    ring
  have hz := affineDegree_pos hp
  rw [he] at hz ⊢
  suffices hlt : 2 * affineHilbertFunction P (N+1) < affineHilbertFunction P (N+2) +
      affineHilbertFunction P N by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hlt
  rw [sub_pos] at hz
  exact_mod_cast hz

end Ladder
end Rect

end
end Koala7054

end RectSolo7054

section RectSmallMass7054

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
local instance rtSmallMass : CommRing Poly5 := inferInstance


def uniform (D : Bounds) :=
  ∀ i ∈ ({3,4} : Finset (Fin 5)), D.c i = unitClass4 ∧ D.b i = 1

lemma FitsProjection.all (hu : uniform D) :
    FitsProjection D.shape {3,4} (id : Fin 5 → Fin 5) := by
  apply FitsProjection.of_slab (show ({3,4}:Finset (Fin 5)).Nonempty by decide) Function.injective_id _ hu
  intro i
  by_cases he : i = 4
  · subst i
    refine ⟨_,zero_mem_support4Cap5 _,_,?_,zero_add _⟩
    exact (last_interval 1 _).mpr ⟨1,le_rfl,rfl⟩
  refine ⟨_,?_,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
  fin_cases i <;> simp [Support4Cap5,unitClass4,unitCap4] at he ⊢

lemma mass_minimum (hu : uniform D) (hp : W.IsPrime) (hw : Bound W 2) (hd : d5 W = 2) :
    1 ≤ mass D.shape W {3,4} := by
  have ht : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  refine le_trans (degree_two ht.ne_top hd)
    (projection (by simpa using hw) (FitsProjection.all hu) hd ?_)
  ext x
  change rename id x ∈ liftIdeal W ↔ x ∈ liftIdeal W
  simp

end Ladder
end Rect

end
end Koala7054

end RectSmallMass7054

section RectAccount7054

set_option maxHeartbeats 525000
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
local instance rtAccount : CommRing Poly5 := inferInstance


structure Ledger where
  D : Bounds
  w : ℕ
  rate : ℚ
  pos : 0 < w
  nn : 0 ≤ rate

variable {R : Ledger}

def Ledger.total (R : Ledger) := R.rate * area R.D / R.w

def Ledger.covers (R : Ledger) (f r s : Poly5) := Scheme R.D f r s
def heavy (w : ℕ) (f r s : Poly5) (W : Ideal Poly5) :=
  ∃ h : Seen f r s W, (w:ℕ∞) ≤ localLength (triple f r s) W h.2.isPrime

def pays (R : Ledger) (M : P1.ModelAt 35387 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178914 M Γ) (A : Finset K) (f r s : Poly5) (W : Ideal Poly5) :=
  heavy R.w f r s W ∧ ∀ E : Finset K, E ⊆ A → (∀ γ ∈ E, W ≤ mark M F γ) →
    (E.card:ℚ) ≤ R.rate * mass R.D.shape W {3,4}

lemma heavy.sum (hD : Scheme D f r s) (T : Finset (Ideal Poly5))
    (ht : ∀ W ∈ T, heavy w f r s W) :
    (w:ℚ) * ∑ W ∈ T, mass D.shape W {3,4} ≤ area D := by
  rw [mul_sum]
  exact hD.charge T (fun _ => w) (fun W hW =>
    let ⟨h,h₁⟩ := ht W hW
    ⟨h.1,h.2,h₁⟩)

lemma heavy.le (hD : Scheme D f r s) (hh : heavy w f r s W) :
    (w:ℚ) * mass D.shape W {3,4} ≤ area D := by
  obtain ⟨h,h₁⟩ := hh
  exact h.weight hD h₁

def liveMark (R : Ledger) (M : P1.ModelAt 35387 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178914 M Γ) (A : Finset K) (f r s : Poly5) (γ : K) :=
  ∃ W, pays R M F A f r s W ∧ W ≤ mark M F γ

theorem Ledger.sum (hr : R.covers f r s) (hs : Δ ⊆ A)
    (h : ∀ γ ∈ Δ, liveMark R M F A f r s γ) : (Δ.card:ℚ) ≤ R.total := by
  have hw := Nat.cast_pos (α:=ℚ) |>.mpr R.pos
  rw [Ledger.total,le_div_iff₀ hw,mul_comm]
  apply fiber_charge Δ (pays R M F A f r s) (fun W γ => W ≤ mark M F γ) R.w
    (fun W => R.rate * (R.w * mass R.D.shape W {3,4})) _ h
  · intro W hh E he hm
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hh.2 _ (he.trans hs) hm) hw.le
  · intro T ht
    rw [←mul_sum,←mul_sum]
    exact mul_le_mul_of_nonneg_left (heavy.sum hr T (fun W hW => (ht W hW).1)) R.nn

end Ladder
end Rect

end
end Koala7054

end RectAccount7054

section RectTax7054

set_option maxHeartbeats 530000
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
local instance rtTax : CommRing Poly5 := inferInstance


variable {R : Ledger}

open Koala7000.StaticDiff (Cstat)
variable {b d : ℕ}

structure FlatRate (M : P1.ModelAt 35387 u del) (R : Ledger) (b d : ℕ) : Prop where
  ok : fitsFlat d b R.w R.D
  limit : d < p7000
  pos : 0 < d ∧ 0 < b
  offer : (Cstat (b7000 + M.overhead.toNat) : ℚ) * d ≤ R.rate * (2 * b)
  slots : ∀ i ∈ ({3,4} : Finset (Fin 5)), R.D.c i = (ray3,b) ∧ R.D.b i = 0

lemma FlatRate.use (h : FlatRate M R b d) (hm : RangeOK M) (ha : A ⊆ Γ)
    (hr : R.covers f r s) (hw : heavy R.w f r s W) (hd : d5 W = 2)
    (he : movingAt (liftIdeal W) 4)
    (hs : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1) :
    pays R M F A f r s W := by
  refine ⟨hw,?_⟩
  intro E hE hAll
  obtain ⟨hh,hv⟩ := hw
  have hp := hh.2.isPrime
  have hx : 2 * (b:ℚ) * affineDegree (flatIdeal W) ≤ mass R.D.shape W {3,4} := by
    refine surface_degree (hh.bounded hr) ?_ hs (mobile_columns hp hd he hs)
    intro i hi
    rw [columnZ]
    change slab (scaleClass4 2 (R.D.c i)) (2 * R.D.b i) = _
    rw [(h.slots i hi).1,(h.slots i hi).2,mul_zero]
  have hw : 0 < weight b R.w := by
    have := R.pos
    have := h.pos.2
    unfold weight
    positivity
  have hy : weight b R.w * affineDegree (flatIdeal W) ≤ area R.D := by
    rw [weight,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (hh.weight hr hv)
  have hl : (d:ℚ) * affineDegree (flatIdeal W) + 1 < ((d+3).choose 3 : ℚ) := by
    apply lt_of_mul_lt_mul_right _ hw.le
    calc
      _ = d * (weight b R.w * affineDegree (flatIdeal W)) + weight b R.w := by ring
      _ ≤ d * area R.D + weight b R.w := add_le_add_left (mul_le_mul_of_nonneg_left hy (by positivity)) _
      _ < _ := h.ok
  have hu := count_flat hm.lo hm.hi hp hs (hE.trans ha) hAll h.pos.1 h.limit hl
  refine hu.trans ?_
  rw [←mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right h.offer (affineDegree_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx R.nn

end Ladder
end Rect

end
end Koala7054

end RectTax7054

section RectBundle7054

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
local instance rtBundle : CommRing Poly5 := inferInstance


variable {R : Ledger}

structure CurveRate (M : P1.ModelAt 35387 u del) (R : Ledger) (f r s : Poly5) where
  limit : Bounds
  n : ℕ
  c : Cap4
  L : Cap4
  rate : RateOK R.D R.rate
  ceil : Ceil limit f r s R.w n
  rows : Spaced c [f,r,s]
  valid : Valid R.D M R.rate L
  fit : Fit c L n

def CurveRate.openSlot (h : CurveRate M R f r s) := 1 ≤ R.D.b 3 ∧ 1 ≤ h.limit.b 3
def CurveRate.graphSlot (h : CurveRate M R f r s) :=
  Size (graph parameter) (R.D.c 3) (R.D.b 3) ∧
  Size (graph parameter) (h.limit.c 3) (h.limit.b 3)

lemma CurveRate.column (h : CurveRate M R f r s) (hs : h.openSlot)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (ha : A ⊆ Γ)
    (hr : R.covers f r s) (hw : heavy R.w f r s W) (hd : d5 W = 2)
    (hp : pillar W) : pays R M F A f r s W := by
  refine ⟨hw,?_⟩
  intro E hE hAll
  obtain ⟨hh,hv⟩ := hw
  exact hp.price hh hd rule hm h.rate hr hs.1 h.ceil hs.2 hv h.rows h.valid h.fit
    (hE.trans ha) hAll

lemma CurveRate.graph (h : CurveRate M R f r s) (hs : h.graphSlot)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (ha : A ⊆ Γ)
    (hr : R.covers f r s) (hw : heavy R.w f r s W) (hd : d5 W = 2)
    (hp : Koala7044.Five.graph parameter ∉ W)
    (hcl : clear M F A f r s)
    (ht : ∀ γ ∈ A, localBound (triple f r s) (mark M F γ) 2) :
    pays R M F A f r s W := by
  refine ⟨hw,?_⟩
  intro E hE hAll
  obtain ⟨hh,hv⟩ := hw
  exact graph_price hh hd hp rule hm h.rate hr hs.1 h.ceil hs.2 hv h.rows h.valid h.fit
    hcl ht (hE.trans ha) hE hAll

end Ladder
end Rect

end
end Koala7054

end RectBundle7054

section RectFlux7054

set_option maxHeartbeats 530000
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
local instance rtFlux : CommRing Poly5 := inferInstance


variable {R : Ledger}

lemma heavy.one (h : Seen f r s W) : heavy 1 f r s W :=
  ⟨h,by simpa using one_le_localLength h.2⟩

lemma heavy.mobile (hh : Seen f r s W) (hv : movingAt (liftIdeal W) 4)
    (hg : g < p7000) (hf : orderAt W m g f) (hr : orderAt W m g r) (hs : orderAt W m g s) :
    heavy (g+1) f r s W := by
  refine ⟨hh,?_⟩
  rw [trio_span,pack_length _ hh.2.isPrime,liftIdeal,Ideal.map_span]
  apply length_v _ hv _ hg
  rintro _ ⟨a,ha,rfl⟩ i hi j hj
  have hi' : i ≤ m := by omega
  rcases (show a = f ∨ a = r ∨ a = s from ha) with rfl|rfl|rfl
  · exact hf i hi' j hj
  · exact hr i hi' j hj
  · exact hs i hi' j hj

lemma heavy.main (hh : Seen f r s W) (ht : transverse3 W)
    (hm : m < p7000) (hg : g < p7000) (hf : orderAt W m g f)
    (hr : orderAt W m g r) (hs : orderAt W m g s) :
    heavy ((m+1)*(g+1)) f r s W := by
  obtain ⟨x,y,hxy⟩ := ht.1
  exact ⟨hh,length3 hh.2.isPrime hxy hm hg hf hr hs⟩

lemma low_charge (hu : uniform R.D) (hw : R.w = 1) (hk : 1 ≤ R.rate)
    (hr : R.covers f r s) (hh : Seen f r s W) (hd : d5 W = 2)
    (he : ∀ E : Finset K, E ⊆ A → (∀ γ ∈ E, W ≤ mark M F γ) → E.card ≤ 1) :
    pays R M F A f r s W := by
  refine ⟨by rw [hw];exact heavy.one hh,fun E hE hm => ?_⟩
  exact le_trans (by exact_mod_cast he E hE hm : (E.card:ℚ) ≤ 1)
    (one_le_mul_of_one_le_of_one_le hk (mass_minimum hu hh.2.isPrime (hh.bounded hr) hd))

end Ladder
end Rect

end
end Koala7054

end RectFlux7054

section RectBills7054

set_option maxHeartbeats 490000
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
local instance rtBills : CommRing Poly5 := inferInstance


variable {R : Ledger}

structure Bills where
  one : Ledger
  flat : Ledger
  column : Ledger
  surface : Ledger

def Bills.total (B : Bills) := B.one.total + (B.flat.total + (B.column.total + B.surface.total))

def Bills.cover (B : Bills) (f r s : Poly5) :=
  B.one.covers f r s ∧ B.flat.covers f r s ∧ B.column.covers f r s ∧ B.surface.covers f r s

def Bills.paid (B : Bills) (M : P1.ModelAt 35387 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178914 M Γ) (A : Finset K) (f r s : Poly5) (W : Ideal Poly5) :=
  pays B.one M F A f r s W ∨ pays B.flat M F A f r s W ∨
    pays B.column M F A f r s W ∨ pays B.surface M F A f r s W

variable {B : Bills}

lemma Ledger.split {x : ℚ} {P : K → Prop} (hr : R.covers f r s)
    (hs : Δ ⊆ A) (ho : ∀ γ ∈ Δ, liveMark R M F A f r s γ ∨ P γ)
    (hc : ∀ E : Finset K, E ⊆ A → (∀ γ ∈ E, P γ) → (E.card:ℚ) ≤ x) :
    (Δ.card:ℚ) ≤ R.total + x := by
  let T := liveMark R M F A f r s
  rw [←card_filter_add_card_filter_not T,Nat.cast_add]
  exact add_le_add (Ledger.sum hr ((filter_subset T Δ).trans hs) (fun _ h => (mem_filter.mp h).2))
    (hc _ ((filter_subset _ Δ).trans hs) (fun γ h =>
      (ho _ (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2))

lemma Bills.sum (hc : B.cover f r s) (hs : Δ ⊆ A)
    (ho : ∀ γ ∈ Δ, ∃ W, B.paid M F A f r s W ∧ W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ B.total := by
  let T := fun R => liveMark R M F A f r s
  have hh (γ) (hγ : γ ∈ Δ) : T B.one γ ∨ T B.flat γ ∨ T B.column γ ∨ T B.surface γ := by
    obtain ⟨W,h,hW⟩ := ho γ hγ
    rcases h with h|h|h|h
    · exact .inl ⟨W,h,hW⟩
    · exact .inr (.inl ⟨W,h,hW⟩)
    · exact .inr (.inr (.inl ⟨W,h,hW⟩))
    · exact .inr (.inr (.inr ⟨W,h,hW⟩))
  exact Ledger.split hc.1 hs hh (fun _ h₀ h₁ =>
    Ledger.split hc.2.1 h₀ h₁ (fun _ h₂ h₃ =>
      Ledger.split hc.2.2.1 h₂ h₃ (fun _ h₄ h₅ => Ledger.sum hc.2.2.2 h₄ h₅)))

end Ladder
end Rect

end
end Koala7054

end RectBills7054
