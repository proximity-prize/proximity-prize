import ProximityPrize.SubmissionLower.ProofRectDivideSum7054
import ProximityPrize.SubmissionLower.ProofRectSelection7054
import ProximityPrize.SubmissionLower.ProofRectPairDegree7054

set_option autoImplicit false
set_option Elab.async false

section RectAnchor7054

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
local instance stemAnchor : CommRing Poly5 := inferInstance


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


def rich (R₀ : Ramp) (m : ℕ) (W P : Ideal Poly5) :=
  ∀ V, V.IsPrime → V ≤ P → 3 ≤ d5 V → ¬baseOf (restrictTo W (R₀.floor m)) V

lemma Harbor.late (h : Harbor π m P) (ht : ¬OpenAt R₀ 3 n P) :
    ∃ W, Port π m W ∧ rich R₀ m W P ∧ W ≤ P := by
  obtain ⟨k,hk,hb⟩ := h.second.peak
  have hn : n < k := lt_of_not_ge fun he => ht (hb.1.raise he le_rfl)
  obtain ⟨V,hv,hl,hd,he⟩ := hb.witness h.first hn
  have ho := hb.1 _ hv hl hd.ge
  have hh := π.late h.first hv hl hd hn ho he
  have hc : cut V (π.move V) ≤ P := cut_le.mpr ⟨hl,h.here _ (R₀.rises hk (π.early ho))⟩
  have := h.prime
  obtain ⟨W,hw,hW⟩ := Ideal.exists_minimalPrimes_le hc
  obtain ⟨hvW,hm⟩ := cut_le.mp hw.le
  have ht := next_dim hv (π.off V ⟨k,ho⟩) hw
  refine ⟨W,⟨hw.isPrime,by omega,base_weaken (he.up hvW) (by omega),h.first.along hW,
    h.second.along hW,?_⟩,?_,hW⟩
  · intro j hj
    have h1 := hj.le (hb.1.along hW) le_rfl
    have h2 := hj.1 V hv hvW hd.ge
    have : j = k := by
      by_contra hn
      exact h2 (base_weaken he (by omega))
    subst j
    exact π.landing (h.first.along hW) hj.1 hn (he.up hvW) (hh ▸ hm)
  intro J hj hjp hjd hJ
  have hN : baseOf (R₀.floor n) J := fun a ha =>
    hJ a ⟨R₀.rises h.bound ha,(base_weaken (he.up hvW) (by omega : n ≤ k-1)) _ ha⟩
  have h3 : d5 J = 3 := le_antisymm (le_of_not_gt fun hy => h.first J hj hjp hy hN) hjd
  have hmin := base_minimal h.first hj hjp h3 hN
  apply hb.1 J hj hjp hjd
  apply π.avoidsAll k J hmin
  rw [←hh]
  exact hJ _ ⟨R₀.rises hk (π.early ho),hm⟩

theorem Harbor.cases (h : Harbor π m P) :
    (∃ W, Port π m W ∧ rich R₀ m W P ∧ W ≤ P) ∨ (∃ W, Quay π m W ∧ W ≤ P) ∨
      (OpenAt R₀ 2 n P ∧ OpenAt R₀ 1 m P) := by
  by_cases he : OpenAt R₀ 3 n P
  · by_cases h2 : OpenAt R₀ 2 n P
    · by_cases h1 : OpenAt R₀ 1 m P
      · exact .inr (.inr ⟨h2,h1⟩)
      unfold OpenAt at h1
      push Not at h1
      obtain ⟨W,hw,hl,hd,hb⟩ := h1
      have hx : d5 W ≤ 1 := le_of_not_gt fun ht => h2 _ hw hl ht (base_weaken hb h.bound)
      exact .inr (.inl ⟨W,⟨hw,le_antisymm hx hd,hb,h2.along hl,h.bound⟩,hl⟩)
    unfold OpenAt at h2
    push Not at h2
    obtain ⟨W,hw,hl,hd,hb⟩ := h2
    refine .inl ⟨W,h.early he hw hl hd hb,?_,hl⟩
    exact fun V hv hvp hd hV => he V hv hvp hd (fun a ha => hV _ ⟨R₀.rises h.bound ha,hb a ha⟩)
  exact .inl (h.late he)

end Ladder
end Rect

end
end Koala7054

end RectAnchor7054

section RectRise7054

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
local instance stemRise : CommRing Poly5 := inferInstance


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


lemma Port.peaks (h : Port π m W) :
    ∃ a k, a ≤ n ∧ a ≤ k ∧ k ≤ m ∧ Peak R₀ 4 a W ∧ Peak R₀ 3 k W ∧
      climb π W [0,a,k] := by
  obtain ⟨a,ha,hA⟩ := h.first.peak
  obtain ⟨k,hk,hK⟩ := h.second.peak
  refine ⟨a,k,ha,hA.le hK.1 (by decide),hk,hA,hK,?_⟩
  simp only [climb,h.dim,List.length_cons,List.length_nil]
  exact ⟨(R₀.top _).arrive π (base_weaken h.here (Nat.zero_le _)),
    hA.1.arrive π (base_weaken h.here ha),h.lands _ hK,trivial⟩

lemma Quay.peaks (h : Quay π m W) :
    ∃ a k, a ≤ k ∧ k ≤ n ∧ Peak R₀ 4 a W ∧ Peak R₀ 3 k W ∧
      climb π W [0,a,k,n] := by
  obtain ⟨k,hk,hK⟩ := (h.first.raise le_rfl (by decide : 2 ≤ 3)).peak
  obtain ⟨a,ha,hA⟩ := (hK.1.raise le_rfl (by decide : 3 ≤ 4)).peak
  refine ⟨a,k,ha,hk,hA,hK,?_⟩
  simp only [climb,h.dim,List.length_cons,List.length_nil]
  exact ⟨(R₀.top _).arrive π (base_weaken h.here (Nat.zero_le _)),
    hA.1.arrive π (base_weaken h.here (ha.trans (hk.trans h.bound))),
    hK.1.arrive π (base_weaken h.here (hk.trans h.bound)),
    h.first.arrive π (base_weaken h.here h.bound),trivial⟩

lemma Harbor.last (h : Harbor π m P) (h₂ : OpenAt R₀ 2 n P) (h₁ : OpenAt R₀ 1 m P) :
    Pass P [π.move,π.move,π.move,π.move,π.move] ⊥ := by
  have hh : climb π P [0,n,n,n,m] := by
    simp only [climb,h.dim,List.length_cons,List.length_nil]
    have h₀ := base_weaken h.here h.bound
    exact ⟨(R₀.top _).arrive π (base_weaken h.here (Nat.zero_le _)),
      h.first.arrive π h₀,(h₂.raise le_rfl (by decide : 2 ≤ 3)).arrive π h₀,
      h₂.arrive π h₀,h₁.arrive π h.here,trivial⟩
  exact hh.pass h.prime (by rw [h.dim];rfl)

end Ladder
end Rect

end
end Koala7054

end RectRise7054

section RectFlatRate7054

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
local instance stemFlatRate : CommRing Poly5 := inferInstance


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


def moveFits (D : Bounds) (g₀ : Move) (i : Fin 5) := ∀ V, Size (g₀ V) (D.c i) (D.b i)

def Funds (D : Bounds) (s₀ : List Move) (S : Finset (Fin 5)) :=
  ∀ T, Offer D univ (fun _ => s₀) (fun V => mass D.shape V S) T

lemma threeFunds (ha : moveFits D g₀ 0) (hb : moveFits D g₀ 1) (hc : moveFits D g₀ 2) :
    Funds D [g₀,g₀,g₀] {3,4} := by
  intro T
  rw [show (univ:Finset (Fin 5)) = {0,1,2,3,4} by decide]
  exact (((Offer.vacant D {3,4} T).step (by decide) hc).step (by decide) hb).step (by decide) ha

lemma fourFunds (ha : moveFits D g₀ 0) (hb : moveFits D g₀ 1) (hc : moveFits D g₀ 2)
    (hd : moveFits D g₀ 3) : Funds D [g₀,g₀,g₀,g₀] {4} := by
  intro T
  rw [show (univ:Finset (Fin 5)) = {0,1,2,3,4} by decide]
  exact ((((Offer.vacant D {4} T).step (by decide) hd).step (by decide) hc).step (by decide) hb).step
    (by decide) ha

lemma fiveFunds (h : ∀ i, moveFits D g₀ i) : Funds D [g₀,g₀,g₀,g₀,g₀] ∅ := by
  intro T
  rw [show (univ:Finset (Fin 5)) = {0,1,2,3,4} by decide]
  exact (((((Offer.vacant D ∅ T).step (by decide) (h 4)).step (by decide)
    (h 3)).step (by decide) (h 2)).step (by decide) (h 1)).step (by decide) (h 0)

lemma Funds.bound (h : Funds D s₀ S) (hp : Pass P s₀ ⊥) :
    (visit P s₀ ⊥:ℚ) * mass D.shape P S ≤ area D := by
  simpa using (h {P}).total (by simpa using hp)

end Ladder
end Rect

end
end Koala7054

end RectFlatRate7054

section RectDues7054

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
local instance stemDues : CommRing Poly5 := inferInstance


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


lemma Funds.points (h : Funds D s₀ ∅) (hl : s₀.length = 5)
    (hd : Δ ⊆ Γ) (hp : ∀ γ ∈ Δ, Pass (mark M F γ) s₀ ⊥) :
    (Δ.card:ℚ) ≤ area D := by
  have hi : Set.InjOn (mark M F) (Δ : Set K) :=
    (point_inj parameter).comp_injOn ((Koala7000.StaticDiff.jetPoint_injOn M F).mono
      (show (Δ : Set K) ⊆ Γ from hd))
  let T := Δ.image (mark M F)
  have ht (W) (hw : W ∈ T) : Pass W s₀ ⊥ := by
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hw
    exact hp γ hγ
  refine le_trans ?_ ((h T).total ht)
  rw [←show T.card = Δ.card from card_image_of_injOn hi]
  rw [show (T.card:ℚ) = ∑ _ ∈ T, (1:ℚ) by simp]
  apply sum_le_sum
  intro W hw
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hw
  obtain ⟨_,hb,hh⟩ := (hp _ hγ).from_bot (point_prime _ _) (by rw [hl] : 0+s₀.length = 5)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hh)
    (mass_one _ hb (point_proper parameter _))

lemma Funds.charge (h : Funds D s₀ S) (hk : 0 ≤ κ)
    (ho : ∀ γ ∈ Δ, ∃ P, kind P ∧ P ≤ mark M F γ) (hp : ∀ P, kind P → Pass P s₀ ⊥)
    (hc : ∀ P, kind P → ∀ E ⊆ Δ, (∀ γ ∈ E, P ≤ mark M F γ) →
      (E.card : ℚ) ≤ κ * ((visit P s₀ ⊥:ℚ)*mass D.shape P S)) :
    (Δ.card : ℚ) ≤ κ * area D := by
  rw [←one_mul (Δ.card:ℚ)]
  apply fiber_charge Δ kind (fun P γ => P ≤ mark M F γ) 1
    (fun P => κ * ((visit P s₀ ⊥:ℚ)*mass D.shape P S)) _ ho
  · intro P hP E he hE
    rw [one_mul]
    exact hc _ hP _ he hE
  · intro T hT
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left ((h T).total fun P hP => hp P (hT P hP)) hk

end Ladder
end Rect

end
end Koala7054

end RectDues7054

section RectRich7054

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
local instance stemRich : CommRing Poly5 := inferInstance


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


def rows (R₀ : Ramp) (D : Bounds) (i : Fin 5) :=
  ∀ j f, f ∈ R₀.floor j → Size f (D.c i) (D.b i)

def threeRows (R₀ : Ramp) (D : Bounds) := rows R₀ D 0 ∧ rows R₀ D 1 ∧ rows R₀ D 2

def reachesCap (R₀ : Ramp) (c : Cap4) :=
  ∀ j f, f ∈ R₀.floor j → ∃ a b : ℕ, Size f (c,a) b

lemma rows.move (h : rows R₀ D i) (π : Pilot R₀ n) : moveFits D π.move i :=
  fun V => h _ _ (π.mem V)

lemma threeRows.scheme (h : threeRows R₀ D)
    (hf : f ∈ R₀.floor k) (hr : r ∈ R₀.floor j) (hs : s ∈ R₀.floor t) : Scheme D f r s :=
  ⟨h.1 _ _ hf,h.2.1 _ _ hr,h.2.2 _ _ hs⟩

lemma threeRows.fund (h : threeRows R₀ D) (π : Pilot R₀ n) :
    Funds D [π.move,π.move,π.move] {3,4} :=
  threeFunds (h.1.move π) (h.2.1.move π) (h.2.2.move π)

lemma rich.choose (h : rich R₀ m W P) :
    ∃ f r s, f ∈ R₀.floor m ∧ r ∈ R₀.floor m ∧ s ∈ R₀.floor m ∧
      triple f r s ≤ W ∧ ∀ P, rich R₀ m W P → localBound (triple f r s) P 2 := by
  let U := restrictTo W (R₀.floor m)
  obtain ⟨f,hf,r,hr,s,hs,he⟩ := Rect.select U U
    (h ⊥ (by infer_instance) bot_le (by rw [ambient_dim];decide))
  refine ⟨f,r,s,hf.1,hr.1,hs.1,?_,?_⟩
  · rw [triple,pair,sup_le_iff,sup_le_iff,Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
    exact ⟨⟨hf.2,hr.2⟩,hs.2⟩
  intro P hp
  apply he
  exact ⟨fun V hv hl hV => le_of_not_gt (fun hd => hp V hv hl.le (by omega) hV),
    fun V hv hl hV _ => le_of_not_gt (fun hd => hp V hv hl.le hd hV)⟩

end Ladder
end Rect

end
end Koala7054

end RectRich7054

section RectShelter7054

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
local instance stemShelter : CommRing Poly5 := inferInstance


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


def supports (R₀ : Ramp) (m : ℕ) (W : Ideal Poly5) (M : P1.ModelAt 35387 u del)
    {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ) (Δ : Finset K) :=
  ∀ γ ∈ Δ, rich R₀ m W (mark M F γ) ∧ W ≤ mark M F γ

structure Barrier (R₀ : Ramp) where
  D : Bounds
  b : ℕ
  rows : threeRows R₀ D
  cap : PairCap D b
  cost : area D < (p7000:ℚ) * (2*b)

lemma reachesCap.apply (h : reachesCap R₀ c)
    (hf : f ∈ R₀.floor j) (hr : r ∈ R₀.floor k) (hs : s ∈ R₀.floor t) :
    Spaced c [f,r,s] := by
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact h _ _ hf
  · exact h _ _ hr
  · exact h _ _ hs

lemma supports.obtain (h : supports R₀ m W M F Δ)
    (hp : W.IsPrime) (hd : d5 W = 2) (hΔ : Δ.Nonempty) :
    ∃ f r s, f ∈ R₀.floor m ∧ r ∈ R₀.floor m ∧ s ∈ R₀.floor m ∧ Seen f r s W ∧
      ∀ γ ∈ Δ, localBound (triple f r s) (mark M F γ) 2 := by
  obtain ⟨γ,hγ⟩ := hΔ
  obtain ⟨f,r,s,hf,hr,hs,hl,hb⟩ := (h γ hγ).1.choose
  have hv := hb _ (h γ hγ).1
  have hh := (h γ hγ).2
  exact ⟨f,r,s,hf,hr,hs,⟨⟨_,_,hv.three (point_prime _ _) (hl.trans hh),hh⟩,
    hv.minimal hl hp hh hd.ge⟩,fun _ hu => hb _ (h _ hu).1⟩

lemma supports.proper (h : supports R₀ m W M F Δ) (bar : Barrier R₀)
    (hp : W.IsPrime) (hd : d5 W = 2) (hc : 1 < Δ.card) : graph parameter ∉ W := by
  obtain ⟨f,r,s,hf,hr,hs,hh,_⟩ := h.obtain hp hd (card_pos.mp (by omega))
  intro hg
  exact hc.not_ge ((clear.of_pair (bar.rows.scheme hf hr hs) bar.cap bar.cost) W hh hd hg Δ
    (Subset.refl _) (fun γ hγ => (h γ hγ).2))

end Ladder
end Rect

end
end Koala7054

end RectShelter7054

section RectCrown7054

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
local instance stemCrown : CommRing Poly5 := inferInstance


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


def walk3 (π : Pilot R₀ n) : List Move := [π.move,π.move,π.move]
def walk4 (π : Pilot R₀ n) : List Move := [π.move,π.move,π.move,π.move]
def times3 (π : Pilot R₀ n) (W : Ideal Poly5) := visit W (walk3 π) ⊥
def times4 (π : Pilot R₀ n) (W : Ideal Poly5) := visit W (walk4 π) ⊥

lemma Port.pass (h : Port π m W) : Pass W (walk3 π) ⊥ := by
  obtain ⟨_,_,_,_,_,_,_,hc⟩ := h.peaks
  exact hc.pass h.prime (by rw [h.dim];rfl)

lemma Quay.pass (h : Quay π m W) : Pass W (walk4 π) ⊥ := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := h.peaks
  exact hc.pass h.prime (by rw [h.dim];rfl)

lemma Port.bound (h : Port π m W) : Bound W 2 :=
  (h.pass.from_bot (n:=2) h.prime rfl).2.1

lemma Quay.limit (h : Quay π m W) : Bound W 1 :=
  (h.pass.from_bot (n:=1) h.prime rfl).2.1

structure Crown (R₀ : Ramp) (D : Bounds) (w j : ℕ) : Prop where
  rows : threeRows R₀ D
  lead : leClass4 unitClass4 (D.c 0)
  last : D.c 4 = UClass4
  limit : area D ≤ (w:ℚ) * j
  pos : 0 < w
  small : j < p7000

lemma Crown.fiber (h : Crown R₀ D w j) (hh : Port π m W) (hw : w ≤ times3 π W)
    (hp : graph parameter ∉ W) (hf : Size (graph parameter) (D.c 3) (D.b 3))
    (hv : trait W (graph parameter) V) : curveDeg4 (ordinary V) UClass4 ≤ (j:ℚ) := by
  obtain ⟨he,dv,_⟩ := on_parameter hv hh.prime hh.dim hp
  have hs : (ordinary V).IsPrime := hv.isPrime.comap _
  have hb := after_prime hh.prime (d:=1) hh.bound hp hv.le
  have hx := mass_curve D h.lead parameter (small_curve hs dv).1
    (show Bound (locus parameter (ordinary V)) 1 by rwa [←he])
  rw [h.last,←he] at hx
  refine hx.trans ((graph_mass hh.prime hh.bound hp hf hv).trans ?_)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr h.pos : (0:ℚ) < w)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (mass_nonneg D.shape W {3,4} hh.bound)).trans
    (((h.rows.fund π).bound hh.pass).trans h.limit)

end Ladder
end Rect

end
end Koala7054

end RectCrown7054

section RectGraphRisk7054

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
local instance stemGraphRisk : CommRing Poly5 := inferInstance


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


structure SurfaceFee (R₀ : Ramp) (M : P1.ModelAt 35387 u del) (R : Ledger) where
  limit : Bounds
  bound : ℕ
  c : Cap4
  L : Cap4
  rows : threeRows R₀ R.D
  rate : RateOK R.D R.rate
  ceil : Crown R₀ limit R.w bound
  reach : reachesCap R₀ c
  valid : Valid R.D M R.rate L
  fit : Fit c L bound

def SurfaceFee.live (h : SurfaceFee R₀ M R) :=
  Size (graph parameter) (R.D.c 3) (R.D.b 3) ∧
  Size (graph parameter) (h.limit.c 3) (h.limit.b 3)

def SurfaceFee.frozen (h : SurfaceFee R₀ M R) :=
  1 ≤ R.D.b 3 ∧ 1 ≤ h.limit.b 3 ∧ R.w = 1

theorem SurfaceFee.graphCost (h : SurfaceFee R₀ M R) (hg : h.live) (bar : Barrier R₀)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hh : Port π m W) (hw : R.w ≤ times3 π W)
    (hs : Δ ⊆ Γ) (hc : 1 < Δ.card) (hΔ : supports R₀ m W M F Δ) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {3,4} := by
  have hp := hΔ.proper bar hh.prime hh.dim hc
  obtain ⟨f,r,s,hf,hr,hs',hW,ht⟩ := hΔ.obtain hh.prime hh.dim (card_pos.mp (by omega))
  refine surface_price h.rate hh.prime hh.bound hp hh.dim hg.1 rule hm ?_ hs (Subset.refl Δ)
    (fun _ hu => (hΔ _ hu).2)
  intro V he hx E he' hn hmem
  obtain ⟨ee,dv,hWV⟩ := on_parameter he hh.prime hh.dim hp
  have h₁ := h.ceil.fiber hh hw hp hg.2 he
  refine hx.fit h.valid h.ceil.small h₁ (apart.cover ?_ hx (h.reach.apply hf hr hs')) h.fit
  have hcl : clear M F Δ f r s := clear.of_pair (bar.rows.scheme hf hr hs') bar.cap bar.cost
  have hi := hW.2.le.trans hWV
  exact hcl.proper ht hx.hp dv (by rwa [←ee]) he' hn (by rwa [←ee])

theorem SurfaceFee.pillar_price (h : SurfaceFee R₀ M R) (hg : h.frozen)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hh : Port π m W) (hp : pillar W)
    (hs : Δ ⊆ Γ) (hc : 1 < Δ.card) (hΔ : supports R₀ m W M F Δ) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {3,4} := by
  obtain ⟨f,r,s,hf,hr,hs',hW,_⟩ := hΔ.obtain hh.prime hh.dim (card_pos.mp (by omega))
  have H := h.ceil
  have ht : Ceil h.limit f r s R.w h.bound := ⟨H.rows.scheme hf hr hs',H.lead,H.last,H.limit,H.pos,H.small⟩
  refine hp.price hW hh.dim rule hm h.rate (h.rows.scheme hf hr hs') hg.1 ht hg.2.1 ?_
    (h.reach.apply hf hr hs') h.valid h.fit hs (fun _ hu => (hΔ _ hu).2)
  rw [hg.2.2,Nat.cast_one]
  exact one_le_localLength hW.2

end Ladder
end Rect

end
end Koala7054

end RectGraphRisk7054
