import ProximityPrize.SubmissionLower.ProofRectParam7054
import ProximityPrize.SubmissionLower.ProofRectSelection7054

set_option autoImplicit false
set_option Elab.async false

section RectDivideSum7054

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
local instance stemDivideSum : CommRing Poly5 := inferInstance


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


def toll (D : Bounds) (g₀ g₁ g₂ g₃ : Move) (P : Ideal Poly5) :=
  (visit P (lane g₀ g₁ g₂ g₃ P) ⊥ : ℚ) * unitCharge D P

def separate (kind : Ideal Poly5 → Prop) :=
  ∀ V, kind V → d5 V = 2 → ∀ P, kind P → d5 P ≠ 2 → ¬V ≤ P

theorem Shared.charge (h : Shared D g₀ g₁ g₂ g₃) (ht : separate kind) (hk : 0 ≤ κ)
    (ho : ∀ γ ∈ Δ, ∃ P, kind P ∧ P ≤ mark M F γ)
    (hp : ∀ P, kind P → Pass P (lane g₀ g₁ g₂ g₃ P) ⊥)
    (hc : ∀ P, kind P → ∀ E ⊆ Δ, (∀ γ ∈ E, P ≤ mark M F γ) →
      (E.card : ℚ) ≤ κ * toll D g₀ g₁ g₂ g₃ P) :
    (Δ.card : ℚ) ≤ κ * area D := by
  rw [←one_mul (Δ.card:ℚ)]
  apply fiber_charge Δ kind (fun P γ => P ≤ mark M F γ) 1
    (fun P => κ * toll D g₀ g₁ g₂ g₃ P) _ ho
  · intro P hP E he hE
    rw [one_mul]
    exact hc _ hP _ he hE
  · intro T hT
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left ((h.fund (T:=T) (fun V hv hd P hP hn =>
      ht V (hT V hv) hd P (hT P hP) hn)).total fun P hP => hp P (hT P hP)) hk

end Ladder
end Rect

end
end Koala7054

end RectDivideSum7054

section RectProceed7054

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
local instance stemProceed : CommRing Poly5 := inferInstance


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


lemma cycle_ge_one (h : I.IsMinimalPrime P) : 1 ≤ cycleWeight I P := by
  apply ENat.natCast_le_natCast.mp
  rw [Nat.cast_one,cycles h]
  exact one_le_localLength h

lemma Pass.info (h : Pass P s₀ V) (hp : P.IsPrime) (hd : d5 V = n + s₀.length)
    (hb : Bound V (n + s₀.length)) : d5 P = n ∧ Bound P n ∧ 1 ≤ visit P s₀ V := by
  induction s₀ generalizing V with
  | nil =>
    rw [Pass] at h
    subst V
    exact ⟨hd,hb,le_rfl⟩
  | cons g t ih =>
    rw [Pass] at h
    obtain ⟨hv,_,hl,ho,he,hh⟩ := h
    obtain ⟨W,hw,hW⟩ := Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hl,he⟩)
    have hm : W ∈ branches (cut V (g V)) P := branch_mem.mpr ⟨hw,hW⟩
    rw [List.length_cons,←Nat.add_assoc] at hd hb
    have hd' := next_dim hv ho hw
    obtain ⟨hdp,hbp,ht⟩ := ih (hh _ hm) (by omega) (one_more_bound hv hb ho hw)
    refine ⟨hdp,hbp,?_⟩
    rw [visit]
    exact ((cycle_ge_one hw).trans (Nat.le_mul_of_pos_right _ ht)).trans
      (single_le_sum (f:=fun W => cycleWeight (cut V (g V)) W * visit P t W) (fun _ _ => Nat.zero_le _) hm)

lemma Pass.from_bot (h : Pass P s₀ ⊥) (hp : P.IsPrime) (hd : n + s₀.length = 5) :
    d5 P = n ∧ Bound P n ∧ 1 ≤ visit P s₀ ⊥ :=
  h.info hp (hd ▸ ambient_dim) (by rw [hd];exact ambient)

end Ladder
end Rect

end
end Koala7054

end RectProceed7054

section RectPierce7054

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
local instance stemPierce : CommRing Poly5 := inferInstance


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

open Koala7000.StaticDiff (jetPoint_injOn)

lemma slot_count (ha : Size a (D.c i) (D.b i)) (ha' : a ∉ V)
    (hall : ∀ γ ∈ Δ, a ∈ mark M F γ) (px : V.IsPrime)
    (dx : d5 V = 1) (bx : Bound V 1) (hd : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, V ≤ mark M F γ) :
    (Δ.card : ℚ) ≤ mass D.shape V {i} := by
  have hinj : Set.InjOn (jetPoint M F) (Δ : Set K) :=
    (jetPoint_injOn M F).mono (show (Δ : Set K) ⊆ Γ from hd)
  rw [←card_image_of_injOn hinj]
  apply points_one (z := parameter) px dx bx _ _ _ (D.fits _ ha) ha'
  · intro x hx
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hx
    exact hall γ hγ
  · intro x hx
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hx
    exact hon γ hγ

def fare (D : Bounds) (g₀ g₁ g₂ g₃ : Move) (κ : ℚ) (P : Ideal Poly5) (E : Finset K) :=
  (E.card : ℚ) ≤ κ * toll D g₀ g₁ g₂ g₃ P

theorem fare.pierce (ht : Pass P (lane g₀ g₁ g₂ g₃ P) ⊥) (hd : d5 P ≠ 2)
    (hs : Size (graph parameter) (D.c 3) (D.b 3)) (he : graph parameter ∉ P)
    (hw : 1 ≤ κ * (visit P (lane g₀ g₁ g₂ g₃ P) ⊥:ℚ))
    (hh : Δ ⊆ Γ) (hm : ∀ γ ∈ Δ, P ≤ mark M F γ) :
    fare D g₀ g₁ g₂ g₃ κ P Δ := by
  have hp : P.IsPrime := ht.2.1
  obtain ⟨hd',hb,_⟩ := ht.from_bot (n:=1) hp (by rw [lane,late,ite_eq_right hd];rfl)
  have hf := slot_count hs he (fun _ _ => graph_mem _ _) hp hd' hb hh hm
  rw [fare,toll,unitCharge,ite_eq_right hd,←mul_assoc]
  exact hf.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hf) hw)

theorem fare.surface {ρ : ℚ} (hd : d5 P = 2)
    (hf : (Δ.card:ℚ) ≤ ρ * mass D.shape P {3,4}) (hb : Bound P 2)
    (hw : ρ ≤ κ * (visit P (lane g₀ g₁ g₂ g₃ P) ⊥:ℚ)) :
    fare D g₀ g₁ g₂ g₃ κ P Δ := by
  rw [fare,toll,unitCharge,ite_eq_left hd,←mul_assoc]
  exact hf.trans (mul_le_mul_of_nonneg_right hw (mass_nonneg _ _ _ hb))

end Ladder
end Rect

end
end Koala7054

end RectPierce7054

section RectRamp7054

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
local instance stemRamp : CommRing Poly5 := inferInstance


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


structure Ramp where
  floor : ℕ → System
  rises : Monotone floor
  starts : ¬baseOf (floor 0) ⊥

variable {R₀ : Ramp} {j k t : ℕ}

def OpenAt (R₀ : Ramp) (d j : ℕ) (P : Ideal Poly5) :=
  ∀ V, V.IsPrime → V ≤ P → d ≤ d5 V → ¬baseOf (R₀.floor j) V

def Peak (R₀ : Ramp) (d j : ℕ) (P : Ideal Poly5) :=
  OpenAt R₀ d j P ∧ ∀ k < j, ¬OpenAt R₀ d k P

lemma OpenAt.along (h : OpenAt R₀ d j P) (hl : W ≤ P) : OpenAt R₀ d j W :=
  fun V hv he hd => h V hv (he.trans hl) hd

lemma OpenAt.peak (h : OpenAt R₀ d j P) : ∃ i ≤ j, Peak R₀ d i P := by
  have he : ∃ i, OpenAt R₀ d i P := ⟨j,h⟩
  exact ⟨Nat.find he,Nat.find_min' he h,Nat.find_spec he,fun _ hu => Nat.find_min he hu⟩

lemma OpenAt.raise (h : OpenAt R₀ d j P) (hk : j ≤ k) (ht : d ≤ t) :
    OpenAt R₀ t k P :=
  fun V hv hl hd he => h V hv hl (ht.trans hd) (fun a ha => he a (R₀.rises hk ha))

lemma Peak.le (h : Peak R₀ d j P) (h' : OpenAt R₀ t k P) (ht : t ≤ d) : j ≤ k :=
  le_of_not_gt fun hlt => h.2 k hlt (h'.raise le_rfl ht)

lemma Peak.at_last (h : Peak R₀ d j P) (hj : 0 < j) :
    ∃ V, V.IsPrime ∧ V ≤ P ∧ d ≤ d5 V ∧ baseOf (R₀.floor (j-1)) V := by
  have := h.2 (j-1) (by omega)
  unfold OpenAt at this
  push Not at this
  exact this

lemma Ramp.cap_bot (h : baseOf (R₀.floor j) V) (hv : V.IsPrime) : d5 V ≤ 4 := by
  have hn : ¬V ≤ ⊥ := fun hl => R₀.starts (fun a ha => hl (h _ (R₀.rises (Nat.zero_le _) ha)))
  have := strict_dim (show (⊥:Ideal Poly5).IsPrime by infer_instance) hv (lt_of_le_not_ge bot_le hn)
  rw [ambient_dim] at this
  omega

end Ladder
end Rect

end
end Koala7054

end RectRamp7054

section RectSteps7054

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
local instance stemSteps : CommRing Poly5 := inferInstance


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


def baseIdeal (U : System) := Ideal.span (U : Set Poly5)

lemma base_iff : baseIdeal U ≤ V ↔ baseOf U V := Ideal.span_le

lemma base_minimal (h : OpenAt R₀ (d+1) n P) (hv : V.IsPrime) (hl : V ≤ P)
    (hd : d5 V = d) (hb : baseOf (R₀.floor n) V) :
    (baseIdeal (R₀.floor n)).IsMinimalPrime V := by
  refine ⟨⟨hv,base_iff.mpr hb⟩,?_⟩
  intro W hW he
  by_contra hn
  have := strict_dim hW.1 hv (lt_of_le_not_ge he hn)
  exact h W hW.1 (he.trans hl) (by omega) (base_iff.mp hW.2)

def avail (R₀ : Ramp) (V : Ideal Poly5) := ∃ j, ¬baseOf (R₀.floor j) V

def pace (R₀ : Ramp) (V : Ideal Poly5) : ℕ :=
  if h : avail R₀ V then Nat.find h else 0

lemma pace.ready (h : ¬baseOf (R₀.floor j) V) :
    pace R₀ V ≤ j ∧ ¬baseOf (R₀.floor (pace R₀ V)) V := by
  have hh : avail R₀ V := ⟨j,h⟩
  rw [pace,dite_eq_left hh]
  exact ⟨Nat.find_min' hh h,Nat.find_spec hh⟩

lemma pace.above (h : baseOf (R₀.floor j) V) (he : avail R₀ V) : j < pace R₀ V := by
  rw [pace,dite_eq_left he]
  by_contra! hl
  exact Nat.find_spec he (fun a ha => h a (R₀.rises hl ha))

structure Pilot (R₀ : Ramp) (n : ℕ) where
  move : Move
  key : ℕ → Poly5
  mem : ∀ V, move V ∈ R₀.floor (pace R₀ V)
  off : ∀ V, avail R₀ V → move V ∉ V
  avoidsAll : ∀ j, avoids (R₀.floor j) (baseIdeal (R₀.floor n)) (key j)
  same : ∀ V, (baseIdeal (R₀.floor n)).IsMinimalPrime V → move V = key (pace R₀ V)

end Ladder
end Rect

end
end Koala7054

end RectSteps7054

section RectPilot7054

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
local instance stemPilot : CommRing Poly5 := inferInstance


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


theorem Ramp.pilot (R₀ : Ramp) (n : ℕ) : Nonempty (Pilot R₀ n) := by
  let I := baseIdeal (R₀.floor n)
  choose key hk he using fun j => choose_after (R₀.floor j) I
  choose aim ha hb using fun V => choose_at (R₀.floor (pace R₀ V)) {V}
  let g : Move := fun V => if I.IsMinimalPrime V then key (pace R₀ V) else aim V
  refine ⟨⟨g,key,?_,?_,he,?_⟩⟩
  · intro V
    dsimp [g]
    split
    · exact hk _
    · exact ha _
  · rintro V ⟨j,hj⟩ hV
    apply (pace.ready hj).2
    dsimp [g] at hV
    split at hV
    · exact he _ _ (by assumption) hV
    · exact hb V V (mem_singleton_self _) hV
  · intro V hV
    exact ite_eq_left hV

variable (π : Pilot R₀ n)

lemma Pilot.early (h : ¬baseOf (R₀.floor j) V) : π.move V ∈ R₀.floor j :=
  R₀.rises (pace.ready h).1 (π.mem V)

lemma Pilot.late (h : OpenAt R₀ (d+1) n P) (hv : V.IsPrime) (hl : V ≤ P)
    (hd : d5 V = d) (hj : n < j) (ho : ¬baseOf (R₀.floor j) V)
    (he : baseOf (R₀.floor (j-1)) V) : π.move V = π.key j := by
  have hb : baseOf (R₀.floor n) V := fun a ha => he a (R₀.rises (by omega : n ≤ j-1) ha)
  have := pace.above he ⟨j,ho⟩
  have := (pace.ready ho).1
  rw [π.same V (base_minimal h hv hl hd hb),show pace R₀ V = j by omega]

lemma Pilot.start : π.move ⊥ ∈ R₀.floor 0 ∧ π.move ⊥ ∉ (⊥ : Ideal Poly5) :=
  ⟨π.early R₀.starts,π.off _ ⟨0,R₀.starts⟩⟩

end Ladder
end Rect

end
end Koala7054

end RectPilot7054

section RectClimb7054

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
local instance stemClimb : CommRing Poly5 := inferInstance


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


def land (π : Pilot R₀ n) (P : Ideal Poly5) (d j : ℕ) :=
  ∀ V, V.IsPrime → V ≤ P → d5 V = d → ¬baseOf (R₀.floor j) V ∧ π.move V ∈ P

def climb (π : Pilot R₀ n) (P : Ideal Poly5) : List ℕ → Prop
  | [] => True
  | j::l => land π P (d5 P + l.length + 1) j ∧ climb π P l

def restrictTo (P : Ideal Poly5) (U : System) : System := U ⊓ P.restrictScalars BaseField

def team (π : Pilot R₀ n) (P : Ideal Poly5) (levels : List ℕ) :=
  levels.map fun j => (π.move,restrictTo P (R₀.floor j))

lemma team.based (π : Pilot R₀ n) (P : Ideal Poly5) (levels : List ℕ) :
    Ladder.based (team π P levels) P := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  exact fun _ h => h.2

lemma climb.route (h : climb π P levels) (hp : P.IsPrime) (hv : V.IsPrime) (hl : V ≤ P)
    (hd : d5 V = d5 P + levels.length) : Route P (team π P levels) V := by
  induction levels generalizing V with
  | nil =>
    refine ⟨hp,le_antisymm hl ?_⟩
    by_contra hn
    have := strict_dim hv hp (lt_of_le_not_ge hl hn)
    simp at hd
    omega
  | cons j t ih =>
    rw [climb] at h
    rw [List.length_cons,←Nat.add_assoc] at hd
    obtain ⟨ho,he⟩ := h.1 V hv hl hd
    have hn := π.off V ⟨j,ho⟩
    refine ⟨hv,hp,hl,⟨π.early ho,he⟩,hn,?_⟩
    intro W hw
    obtain ⟨hw,hl⟩ := branch_mem.mp hw
    have := next_dim hv hn hw
    exact ih h.2 hw.isPrime hl (by omega)

end Ladder
end Rect

end
end Koala7054

end RectClimb7054

section RectWalk7054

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
local instance stemWalk : CommRing Poly5 := inferInstance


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


lemma OpenAt.arrive (π : Pilot R₀ n) (h : OpenAt R₀ d j P)
    (hb : baseOf (R₀.floor j) P) : land π P d j := by
  intro V hv hl hd
  have he := h V hv hl hd.ge
  exact ⟨he,hb _ (π.early he)⟩

lemma Ramp.top (R₀ : Ramp) (P : Ideal Poly5) : OpenAt R₀ 5 0 P :=
  fun _ hv _ hd hb => (Nat.not_succ_le_self 4) (hd.trans (R₀.cap_bot hb hv))

lemma climb.pass (h : climb π P levels) (hp : P.IsPrime)
    (hd : d5 P + levels.length = 5) :
    Pass P ((team π P levels).map Prod.fst) ⊥ :=
  (h.route hp (by infer_instance) bot_le (ambient_dim.trans hd.symm)).pass (team.based π P levels)

lemma climb.get (h : climb π P levels) (hp : P.IsPrime)
    (hd : d5 P + levels.length = 5) (hb : BelowPoint P) :
    ∃ l, picked l (team π P levels) ∧ March ⊥ P l ∧
      cycleWeight (Ideal.ofList l) P ≤ visit P ((team π P levels).map Prod.fst) ⊥ :=
  (h.route hp (by infer_instance) bot_le (ambient_dim.trans hd.symm)).uniform (team.based π P levels) hb

lemma Pilot.landing (π : Pilot R₀ n) (h : OpenAt R₀ 4 n P)
    (ht : OpenAt R₀ 3 j P) (hl : n < j) (h0 : baseOf (R₀.floor (j-1)) P)
    (he : π.key j ∈ P) : land π P 3 j := by
  intro V hv hvp hd
  have ho := ht V hv hvp hd.ge
  refine ⟨ho,?_⟩
  by_cases hy : baseOf (R₀.floor (j-1)) V
  · rwa [π.late h hv hvp hd hl ho hy]
  exact h0 _ (π.early hy)

end Ladder
end Rect

end
end Koala7054

end RectWalk7054

section RectHarbor7054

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
local instance stemHarbor : CommRing Poly5 := inferInstance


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


structure Harbor (π : Pilot R₀ n) (m : ℕ) (P : Ideal Poly5) : Prop where
  prime : P.IsPrime
  dim : d5 P = 0
  here : baseOf (R₀.floor m) P
  first : OpenAt R₀ 4 n P
  second : OpenAt R₀ 3 m P
  bound : n ≤ m

structure Port (π : Pilot R₀ n) (m : ℕ) (W : Ideal Poly5) : Prop where
  prime : W.IsPrime
  dim : d5 W = 2
  here : baseOf (R₀.floor n) W
  first : OpenAt R₀ 4 n W
  second : OpenAt R₀ 3 m W
  lands : ∀ j, Peak R₀ 3 j W → land π W 3 j

structure Quay (π : Pilot R₀ n) (m : ℕ) (W : Ideal Poly5) : Prop where
  prime : W.IsPrime
  dim : d5 W = 1
  here : baseOf (R₀.floor m) W
  first : OpenAt R₀ 2 n W
  bound : n ≤ m

lemma base_weaken (hb : baseOf (R₀.floor j) W) (hk : k ≤ j) : baseOf (R₀.floor k) W :=
  fun a ha => hb _ (R₀.rises hk ha)

lemma Harbor.early (h : Harbor π m P) (ht : OpenAt R₀ 3 n P)
    (hv : W.IsPrime) (hl : W ≤ P) (hd : 2 ≤ d5 W) (hb : baseOf (R₀.floor n) W) :
    Port π m W := by
  have hd' : d5 W = 2 := le_antisymm (le_of_not_gt (fun he => ht _ hv hl he hb)) hd
  exact ⟨hv,hd',hb,h.first.along hl,h.second.along hl,fun _ hj =>
    hj.1.arrive π (base_weaken hb (hj.le (ht.along hl) le_rfl))⟩

lemma Peak.witness (h : Peak R₀ d j P) (ho : OpenAt R₀ (d+1) n P) (hlt : n < j) :
    ∃ V, V.IsPrime ∧ V ≤ P ∧ d5 V = d ∧ baseOf (R₀.floor (j-1)) V := by
  obtain ⟨V,hv,hl,hd,hb⟩ := h.at_last (by omega)
  exact ⟨V,hv,hl,le_antisymm (le_of_not_gt fun he => ho V hv hl he (base_weaken hb (by omega))) hd,hb⟩

end Ladder
end Rect

end
end Koala7054

end RectHarbor7054
