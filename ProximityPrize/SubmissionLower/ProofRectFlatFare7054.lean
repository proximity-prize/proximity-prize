import ProximityPrize.SubmissionLower.ProofRectAnchor7054
import ProximityPrize.SubmissionLower.ProofRectBalance7054

set_option autoImplicit false
set_option Elab.async false

section RectFlatFare7054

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
local instance stemFlatFare : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


lemma Port.scaled (h : Port π m W) (hr : threeRows R₀ D) (hv : w ≤ times3 π W) :
    (w:ℚ) * mass D.shape W {3,4} ≤ area D :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (mass_nonneg D.shape W {3,4} h.bound)).trans
    ((hr.fund π).bound h.pass)

lemma Port.spatial (h : Port π m W) (hr : threeRows R₀ D) (hv : w ≤ times3 π W)
    (hc : coversSpatial D) (hw : 0 < w) (hl : area D < (w:ℚ) * p7000)
    (hy : Transcendental BaseField (gen (liftIdeal W) 0)) :
    transverse3 W ∨ (affineHilbertPolynomial (flatIdeal W)).natDegree = 1 :=
  spatial_alternative h.prime h.bound hc
    (lt_of_mul_lt_mul_left ((h.scaled hr hv).trans_lt hl) (Nat.cast_nonneg _)) hy

lemma FlatRate.adaptive (h : FlatRate M R b d) (hm : RangeOK M) (hE : Δ ⊆ Γ)
    (hh : Port π m W) (hr : threeRows R₀ R.D) (hv : R.w ≤ times3 π W)
    (he : movingAt (liftIdeal W) 4)
    (hs : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1)
    (hAll : ∀ γ ∈ Δ, W ≤ mark M F γ) : (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {3,4} := by
  have hp := hh.prime
  have hd := hh.dim
  have hx : 2 * (b:ℚ) * affineDegree (flatIdeal W) ≤ mass R.D.shape W {3,4} := by
    refine surface_degree hh.bound ?_ hs (mobile_columns hp hd he hs)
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
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (hh.scaled hr hv)
  have hl : (d:ℚ) * affineDegree (flatIdeal W) + 1 < ((d+3).choose 3 : ℚ) := by
    apply lt_of_mul_lt_mul_right _ hw.le
    calc
      _ = d * (weight b R.w * affineDegree (flatIdeal W)) + weight b R.w := by ring
      _ ≤ d * area R.D + weight b R.w := add_le_add_left (mul_le_mul_of_nonneg_left hy (by positivity)) _
      _ < _ := h.ok
  have hu := count_flat hm.lo hm.hi hp hs hE hAll h.pos.1 h.limit hl
  refine hu.trans ?_
  rw [←mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right h.offer (affineDegree_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx R.nn

end Ladder
end Rect

end
end Koala7054

end RectFlatFare7054

section RectFleet7054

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
local instance stemFleet : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


lemma picked.spaced (hl : picked l (team π W levels)) (h : reachesCap R₀ c) : Spaced c l := by
  intro a ha
  induction levels generalizing l with
  | nil =>
    cases hl
    simp at ha
  | cons j t ih =>
    cases hl with
    | cons hx ht =>
      rcases List.mem_cons.mp ha with rfl | he
      · exact h j _ hx.1
      exact ih ht he

lemma Quay.alone (h : Quay π m W) (hh : BelowPoint W)
    (hc : reachesCap R₀ c) (hg : graph parameter ∈ W) : Ladder.alone c W := by
  obtain ⟨a,k,_,_,_,_,he⟩ := h.peaks
  obtain ⟨l,hl,hm,_⟩ := he.get h.prime (by rw [h.dim];rfl) hh
  refine ⟨l,?_,hl.spaced hc⟩
  unfold apart
  rw [←show W = locus parameter (ordinary W) from on_graph hg]
  exact ⟨⟨h.prime,sup_le hm.through ((Ideal.span_singleton_le_iff_mem _).mpr hg)⟩,
    fun _ hh he => hm.primary.2 ⟨hh.1,le_sup_left.trans hh.2⟩ he⟩

def fourRows (R₀ : Ramp) (D : Bounds) := threeRows R₀ D ∧ rows R₀ D 3

lemma fourRows.fund (h : fourRows R₀ D) (π : Pilot R₀ n) :
    Funds D (walk4 π) {4} :=
  fourFunds (h.1.1.move π) (h.1.2.1.move π) (h.1.2.2.move π) (h.2.move π)

lemma Quay.scaled (h : Quay π m W) (hr : fourRows R₀ D) (hv : w ≤ times4 π W) :
    (w:ℚ) * mass D.shape W {4} ≤ area D :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (mass_nonneg D.shape W {4} h.limit)).trans
    ((hr.fund π).bound h.pass)

lemma Quay.one (h : Quay π m W) : 1 ≤ times4 π W :=
  (h.pass.from_bot (n:=1) h.prime rfl).2.2

lemma Port.one (h : Port π m W) : 1 ≤ times3 π W :=
  (h.pass.from_bot (n:=2) h.prime rfl).2.2

end Ladder
end Rect

end
end Koala7054

end RectFleet7054

section RectWharf7054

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
local instance stemWharf : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


structure QuayFee (R₀ : Ramp) (M : P1.ModelAt 35387 u del) (R : Ledger) where
  limit : Bounds
  j : ℕ
  c : Cap4
  L : Cap4
  rate : RateOK R.D R.rate
  valid : Valid R.D M R.rate L
  fit : Fit c L j
  first : fourRows R₀ R.D
  last : fourRows R₀ limit
  lead : leClass4 unitClass4 (limit.c 0)
  tail : limit.c 4 = UClass4
  area_bound : area limit ≤ (R.w:ℚ)*j
  small : j < p7000
  reach : reachesCap R₀ c

lemma QuayFee.bill (h : QuayFee R₀ M R) (hm : RangeOK M) (rule : IsolatedJet22JSpec7014)
    (hs : Δ ⊆ Γ) (hr : Quay π m W) (hw : R.w ≤ times4 π W)
    (hp : graph parameter ∈ W) (hb : BelowPoint W) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {4} := by
  have hh : W = locus parameter (ordinary W) := on_graph hp
  have hu : d4 (ordinary W) = 1 := (locus_dim _ _).symm.trans ((congrArg d5 hh.symm).trans hr.dim)
  have ht : (ordinary W).IsPrime := hr.prime.comap _
  have hy : Bound (locus parameter (ordinary W)) 1 := hh ▸ hr.limit
  have hx := mass_curve R.D h.rate.lead parameter (small_curve ht hu).1 hy
  rw [←hh] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx R.nn)
  refine h.rate.use rule hm ht hu hs (fun γ hγ => at_ordinary (hon γ hγ)) ?_
  intro hq _
  obtain ⟨l',h₀,h₁⟩ := hr.alone hb h.reach hp
  refine hq.fit h.valid h.small ?_ (h₀.cover hq h₁) h.fit
  have he := mass_curve h.limit h.lead parameter (small_curve ht hu).1 hy
  rw [h.tail,←hh] at he
  exact he.trans (le_of_mul_le_mul_left ((hr.scaled h.last hw).trans h.area_bound)
    (Nat.cast_pos.mpr R.pos))

lemma Quay.sparse (h : Quay π m W) (hf : fourRows R₀ D) (p : Ceiling D M d)
    (hm : RangeOK M) (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (he : ¬∃ x y, Axes (liftIdeal W) x y) : (Δ.card:ℚ) ≤ mass D.shape W {4} :=
  p.pass hm h.prime h.limit h.dim (by simpa using h.scaled hf h.one) hs hon (fun _ => he)

end Ladder
end Rect

end
end Koala7054

end RectWharf7054

section RectBillboard7054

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
local instance stemBillboard : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


def Costs (A : Finset K) (pred : K → Prop) (x : ℚ) :=
  ∀ Δ ⊆ A, (∀ γ ∈ Δ, pred γ) → (Δ.card:ℚ) ≤ x

variable {pred pred' : K → Prop} {x₀ y₀ : ℚ}

lemma Costs.add (hx : Costs A pred x₀) (hy : Costs A pred' y₀) :
    Costs A (fun γ => pred γ ∨ pred' γ) (x₀+y₀) := by
  intro Δ hs ho
  exact total_split ho (fun E hE => hx E (hE.trans hs)) (fun E hE => hy E (hE.trans hs))

lemma Costs.apply (hx : Costs A pred x₀) (h : ∀ γ ∈ A, pred γ) : (A.card:ℚ) ≤ x₀ :=
  hx A (Subset.refl _) h

def claimed (A : Finset K) (steps : Ideal Poly5 → List Move) (price : Ideal Poly5 → ℚ)
    (κ : ℚ) (kind : Ideal Poly5 → Prop) (link : Ideal Poly5 → K → Prop) (γ : K) :=
  ∃ P, kind P ∧ Pass P (steps P) ⊥ ∧ link P γ ∧
    Costs A (link P) (κ * ((visit P (steps P) ⊥:ℚ) * price P))

lemma claim_cost (h : ∀ T, (∀ V ∈ T, kind V) → Offer D univ steps price T)
    (hk : 0 ≤ κ) (link : Ideal Poly5 → K → Prop) :
    Costs A (claimed A steps price κ kind link) (κ * area D) := by
  intro Δ hΔ ho
  let H := fun P => kind P ∧ Pass P (steps P) ⊥ ∧
    Costs A (link P) (κ * ((visit P (steps P) ⊥:ℚ) * price P))
  have hh (γ) (hγ : γ ∈ Δ) : ∃ P, H P ∧ link P γ := by
    obtain ⟨P,hP,hp,hl,he⟩ := ho γ hγ
    exact ⟨P,⟨hP,hp,he⟩,hl⟩
  rw [←one_mul (Δ.card:ℚ)]
  apply fiber_charge Δ H link 1 (fun P => κ * ((visit P (steps P) ⊥:ℚ) * price P)) _ hh
  · intro P hP E he hE
    rw [one_mul]
    exact hP.2.2 _ (he.trans hΔ) hE
  · intro T hT
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left ((h T (fun _ hv => (hT _ hv).1)).total
      fun _ hv => (hT _ hv).2.1) hk

end Ladder
end Rect

end
end Koala7054

end RectBillboard7054

section RectQuotes7054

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
local instance stemQuotes : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


def linkAt (R₀ : Ramp) (m : ℕ) (M : P1.ModelAt 35387 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178914 M Γ) (W : Ideal Poly5) (γ : K) :=
  W ≤ mark M F γ ∧ (d5 W = 2 → rich R₀ m W (mark M F γ))

def tariff (R : Ledger) := R.rate / R.w

def ticket (s₀ : List Move) (S : Finset (Fin 5)) (R : Ledger) (A : Finset K)
    (η : Ideal Poly5 → K → Prop) :=
  claimed A (fun _ => s₀) (fun W => mass R.D.shape W S) (tariff R) (fun _ => True) η

variable {η : Ideal Poly5 → K → Prop} {γ : K}

lemma Funds.ticket_cost (h : Funds R.D s₀ S) : Costs A (ticket s₀ S R A η) R.total := by
  have ht : R.total = tariff R * area R.D := by rw [Ledger.total,tariff,div_mul_eq_mul_div]
  rw [ht]
  exact claim_cost (fun T _ => h T) (div_nonneg R.nn (Nat.cast_nonneg _)) η

lemma ticket.get (hp : Pass W s₀ ⊥) (hl : η W γ) (hb : Bound W S.card)
    (hv : R.w ≤ visit W s₀ ⊥)
    (hh : Costs A (η W) (R.rate * mass R.D.shape W S)) : ticket s₀ S R A η γ := by
  refine ⟨W,trivial,hp,hl,?_⟩
  intro E hE he
  refine (hh E hE he).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _ _ hb)
  have h0 : (0:ℚ) < R.w := Nat.cast_pos.mpr R.pos
  exact (div_mul_cancel₀ _ h0.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) (div_nonneg R.nn h0.le))

def types (π : Pilot R₀ n) (m : ℕ) (W : Ideal Poly5) := Port π m W ∨ Quay π m W

lemma types.separate (π : Pilot R₀ n) (m : ℕ) : Ladder.separate (types π m) := by
  rintro V (hV|hV) hV' P (hP|hP') hP'' hle
  · exact hP'' hP.dim
  · exact hP'.first V hV.prime hle hV'.ge hV.here
  · exact hP'' hP.dim
  · have := hV.dim
    omega

end Ladder
end Rect

end
end Koala7054

end RectQuotes7054

section RectJoinFee7054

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
local instance stemJoinFee : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


variable {η : Ideal Poly5 → K → Prop} {γ : K}


def bothLanes (π : Pilot R₀ n) := lane π.move π.move π.move π.move

def jointBill (π : Pilot R₀ n) (m : ℕ) (R : Ledger) (A : Finset K)
    (η : Ideal Poly5 → K → Prop) :=
  claimed A (bothLanes π) (unitCharge R.D) (tariff R) (types π m) η

lemma jointBill.cost (hp : threeRows R₀ R.D) (h4 : rows R₀ R.D 4) :
    Costs A (jointBill π m R A η) R.total := by
  have hh : Shared R.D π.move π.move π.move π.move :=
    ⟨hp.1.move π,hp.2.1.move π,hp.2.2.move π,h4.move π⟩
  have ht : R.total = tariff R * area R.D := by rw [Ledger.total,tariff,div_mul_eq_mul_div]
  rw [ht]
  refine claim_cost (fun T hT => hh.fund ?_) (div_nonneg R.nn (Nat.cast_nonneg _)) η
  exact fun V hv hd P hP he => types.separate π m V (hT V hv) hd P (hT P hP) he

lemma jointBill.surface (h : Port π m W) (hl : η W γ)
    (hv : R.w ≤ times3 π W) (hh : Costs A (η W) (R.rate * mass R.D.shape W {3,4})) :
    jointBill π m R A η γ := by
  have hd : bothLanes π W = walk3 π := by rw [bothLanes,lane,late,ite_eq_left h.dim];rfl
  refine ⟨W,.inl h,by rw [hd];exact h.pass,hl,?_⟩
  intro E hE he
  refine (hh E hE he).trans ?_
  rw [hd,unitCharge,ite_eq_left h.dim,←mul_assoc]
  have h0 : (0:ℚ) < R.w := Nat.cast_pos.mpr R.pos
  exact mul_le_mul_of_nonneg_right ((div_mul_cancel₀ _ h0.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) (div_nonneg R.nn h0.le))) (mass_nonneg _ _ _ h.bound)

lemma jointBill.curve (h : Quay π m W) (hl : linkAt R₀ m M F W γ)
    (hv : w ≤ times4 π W) (hw : 1 ≤ tariff R * w) (ha : A ⊆ Γ)
    (hg : Size (graph parameter) (R.D.c 3) (R.D.b 3)) (he : graph parameter ∉ W) :
    jointBill π m R A (linkAt R₀ m M F) γ := by
  have hx : d5 W ≠ 2 := by rw [h.dim];decide
  have hd : bothLanes π W = walk4 π := by rw [bothLanes,lane,late,ite_eq_right hx];rfl
  have ht : Pass W (bothLanes π W) ⊥ := by rw [hd];exact h.pass
  refine ⟨W,.inr h,ht,hl,?_⟩
  intro E hE hq
  refine fare.pierce ht hx hg he ?_ (hE.trans ha) (fun _ hu => (hq _ hu).1)
  rw [←show bothLanes π = lane π.move π.move π.move π.move from rfl,hd]
  exact hw.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) (div_nonneg R.nn (Nat.cast_nonneg _)))

end Ladder
end Rect

end
end Koala7054

end RectJoinFee7054

section RectCatalog7054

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
local instance stemCatalog : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


variable {η : Ideal Poly5 → K → Prop} {γ : K}


def batch (π : Pilot R₀ n) (m : ℕ) (B : Bills) (A : Finset K) (η : Ideal Poly5 → K → Prop)
    (γ : K) :=
  ticket (walk3 π) {3,4} B.one A η γ ∨ ticket (walk3 π) {3,4} B.flat A η γ ∨
  ticket (walk3 π) {3,4} B.column A η γ ∨ jointBill π m B.surface A η γ

structure Catalog (R₀ : Ramp) (M : P1.ModelAt 35387 u del) (B : Bills) where
  one : threeRows R₀ B.one.D
  flat : threeRows R₀ B.flat.D
  spatial : Bounds
  rows : threeRows R₀ spatial
  j : coversSpatial spatial
  small : area spatial < (B.flat.w:ℚ) * p7000
  uni : uniform B.one.D
  low : B.one.w = 1
  cheap : 1 ≤ B.one.rate
  b : ℕ
  d : ℕ
  zone : FlatRate M B.flat b d
  col : SurfaceFee R₀ M B.column
  free : col.frozen
  main : SurfaceFee R₀ M B.surface
  active : main.live
  extend : Ladder.rows R₀ B.surface.D 4
  bar : Barrier R₀
  short : ∀ j f, f ∈ R₀.floor j → f.natDegree < p7000

lemma Catalog.cost (h : Catalog R₀ M B) : Costs A (batch π m B A η) B.total :=
  ((h.one.fund π).ticket_cost).add (((h.flat.fund π).ticket_cost).add
    (((h.col.rows.fund π).ticket_cost).add (jointBill.cost h.main.rows h.extend)))

lemma Port.link (h : Port π m W) (hl : ∀ γ ∈ Δ, linkAt R₀ m M F W γ) : supports R₀ m W M F Δ :=
  fun γ hγ => ⟨(hl γ hγ).2 h.dim,(hl γ hγ).1⟩

lemma Catalog.pillar (h : Catalog R₀ M B) (hw : Port π m W)
    (hl : linkAt R₀ m M F W γ) (he : ¬movingAt (liftIdeal W) 4) : pillar W := by
  have hh : supports R₀ m W M F {γ} := hw.link (by simpa)
  obtain ⟨f,r,s,hf,hr,hs,hx,_⟩ := hh.obtain hw.prime hw.dim (singleton_nonempty _)
  apply pillar_of_frozen (l:=[f,r,s]) (by rw [of_three];exact hx.2) _ he
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact h.short _ _ hf
  · exact h.short _ _ hr
  · exact h.short _ _ hs

end Ladder
end Rect

end
end Koala7054

end RectCatalog7054

section RectInventory7054

set_option maxHeartbeats 654000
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
local instance stemInventory : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


variable {η : Ideal Poly5 → K → Prop} {γ : K}


lemma Costs.filter_all {pred : K → Prop} [DecidablePred pred] {x₀ : ℚ}
    (h : ((A.filter pred).card:ℚ) ≤ x₀) : Costs A pred x₀ :=
  fun _ hE hp => le_trans (Nat.cast_le.mpr (card_le_card fun γ hγ => mem_filter.mpr
    ⟨hE hγ,hp γ hγ⟩)) h

def Many (R₀ : Ramp) (m : ℕ) (M : P1.ModelAt 35387 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178914 M Γ) (A : Finset K) (W : Ideal Poly5) :=
  1 < (A.filter (linkAt R₀ m M F W)).card

def strongAt (B : Bills) (π : Pilot R₀ n) (W : Ideal Poly5) :=
  (movingAt (liftIdeal W) 4 → B.flat.w ≤ times3 π W) ∧
  (transverse3 W → B.surface.w ≤ times3 π W)

lemma Catalog.enter (h : Catalog R₀ M B) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hA : A ⊆ Γ)
    (hw : Port π m W) (hl : linkAt R₀ m M F W γ)
    (ht : Many R₀ m M F A W → strongAt B π W) :
    batch π m B A (linkAt R₀ m M F) γ := by
  let E := A.filter (linkAt R₀ m M F W)
  have hE : E ⊆ Γ := (filter_subset _ _).trans hA
  have hh : supports R₀ m W M F E := hw.link (fun _ he => (mem_filter.mp he).2)
  have hon : ∀ γ ∈ E, W ≤ mark M F γ := fun _ he => (hh _ he).2
  by_cases he : 1 < E.card
  · have hy := y_varies hw.prime hon he hE
    obtain ⟨h1,h2⟩ := ht he
    by_cases hv : movingAt (liftIdeal W) 4
    · rcases hw.spatial h.rows (h1 hv) h.j B.flat.pos h.small hy with hx|hx
      · exact .inr (.inr (.inr (jointBill.surface hw hl (h2 hx)
          (Costs.filter_all (h.main.graphCost h.active h.bar rule hm hw (h2 hx) hE he hh)))))
      exact .inr (.inl (ticket.get hw.pass hl hw.bound (h1 hv)
        (Costs.filter_all (h.zone.adaptive hm hE hw h.flat (h1 hv) hv hx hon))))
    exact .inr (.inr (.inl (ticket.get hw.pass hl hw.bound (by rw [h.free.2.2];exact hw.one)
      (Costs.filter_all (h.col.pillar_price h.free rule hm hw (h.pillar hw hl hv) hE he hh)))))
  refine .inl (ticket.get hw.pass hl hw.bound (by rw [h.low];exact hw.one)
    (Costs.filter_all ?_))
  exact (show (E.card:ℚ) ≤ 1 by exact_mod_cast le_of_not_gt he).trans
    (one_le_mul_of_one_le_of_one_le h.cheap (mass_minimum h.uni hw.prime hw.bound hw.dim))

end Ladder
end Rect

end
end Koala7054

end RectInventory7054
