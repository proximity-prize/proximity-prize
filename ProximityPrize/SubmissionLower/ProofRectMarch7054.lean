import ProximityPrize.SubmissionLower.ProofRectPairDegree7054

set_option autoImplicit false
set_option Elab.async false

section RectMarch7054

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
local instance stemMarch : CommRing Poly5 := inferInstance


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

lemma cap_prior (h : CapAt (cut I a) P n) (hp : P.IsPrime) (ha : a ∈ P) :
    CapAt I P (n+1) := by
  intro V hv hi hl
  by_cases he : a ∈ V
  · exact Nat.le_succ_of_le (h _ hv (cut_le.mpr ⟨hi,he⟩) hl)
  obtain ⟨W,hw,hw'⟩ := Ideal.exists_minimalPrimes_le (show cut V a ≤ P from cut_le.mpr ⟨hl,ha⟩)
  have hh := next_dim hv he hw
  rw [←hh]
  exact Nat.succ_le_succ (h _ hw.isPrime ((sup_le_sup_right hi _).trans hw.le) hw')

lemma cap_unwind (h : CapAt (I ⊔ Ideal.ofList l) P n) (hp : P.IsPrime)
    (hl : Ideal.ofList l ≤ P) : CapAt I P (n + l.length) := by
  induction l generalizing I with
  | nil => simpa [Ideal.ofList] using h
  | cons a t ih =>
    rw [Ideal.ofList_cons] at hl h
    rw [←sup_assoc] at h
    have hi := ih (I:=cut I a) h (le_sup_right.trans hl)
    exact cap_prior hi hp ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_left.trans hl))

structure March (V P : Ideal Poly5) (l : List Poly5) : Prop where
  start : V.IsPrime
  stop : P.IsPrime
  low : V ≤ P
  through : Ideal.ofList l ≤ P
  rank : d5 V = d5 P + l.length
  final : CapAt (V ⊔ Ideal.ofList l) P (d5 P)

lemma March.reduce (h : March V P (f::l)) : CapAt (cut V f) P (d5 P + l.length) := by
  have hh := h.final
  have he := h.through
  rw [Ideal.ofList_cons] at hh he
  rw [←sup_assoc] at hh
  exact cap_unwind hh h.stop (le_sup_right.trans he)

lemma March.mem (h : March V P (f::l)) : f ∈ P := by
  have hh := h.through
  rw [Ideal.ofList_cons] at hh
  exact (Ideal.span_singleton_le_iff_mem _).mp (le_sup_left.trans hh)

lemma March.off (h : March V P (f::l)) : f ∉ V := by
  intro hf
  have hh := h.reduce V h.start (cut_le.mpr ⟨le_rfl,hf⟩) h.low
  rw [h.rank,List.length_cons] at hh
  omega

lemma March.down (h : March V P (f::l)) (hw : W ∈ branches (cut V f) P) : March W P l := by
  have := h.stop
  obtain ⟨hw,hl⟩ := branch_mem.mp hw
  have hh := h.through
  rw [Ideal.ofList_cons] at hh
  refine ⟨hw.isPrime,h.stop,hl,le_sup_right.trans hh,?_,?_⟩
  · have he := h.rank
    rw [List.length_cons] at he
    have := next_dim h.start h.off hw
    omega
  intro J hj he
  apply h.final J hj
  rw [Ideal.ofList_cons,←sup_assoc]
  exact (sup_le_sup_right hw.le _).trans he

end Ladder
end Rect

end
end Koala7054

end RectMarch7054

section RectParade7054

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
local instance stemParade : CommRing Poly5 := inferInstance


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

lemma March.flip (h : March V P (f::r::l)) : March V P (r::f::l) := by
  have he : Ideal.ofList (r::f::l) = Ideal.ofList (f::r::l) := by
    rw [Ideal.ofList_cons,Ideal.ofList_cons,Ideal.ofList_cons,Ideal.ofList_cons,sup_left_comm]
  exact ⟨h.start,h.stop,h.low,by rw [he];exact h.through,h.rank,by rw [he];exact h.final⟩

lemma March.same (h : March V P []) : V = P := by
  apply h.low.eq_or_lt.resolve_right
  intro hh
  have ht := strict_dim h.start h.stop hh
  rw [h.rank] at ht
  simp at ht

lemma March.side (h : March V P [f,r]) : Side V P f r := by
  have := h.stop
  refine ⟨h.off,h.reduce,fun W hw => ?_⟩
  have he := h.down hw
  have h1 := he.final
  rw [Ideal.ofList_singleton] at h1
  exact ⟨he.off,h1.cut h.stop rfl he.low he.mem⟩

lemma March.two (h : March V P (f::r::l)) (hW : W ∈ branches (cut (cut V f) r) P) :
    March V W [f,r] ∧ March W P l := by
  have := h.stop
  obtain ⟨hw,hp⟩ := branch_mem.mp hW
  have := hw.isPrime
  obtain ⟨U,hu,hU⟩ := Ideal.exists_minimalPrimes_le
    (show cut V f ≤ W from le_sup_left.trans hw.le)
  have hmin : (cut U r).IsMinimalPrime W := by
    refine ⟨⟨hw.isPrime,sup_le hU (le_sup_right.trans hw.le)⟩,fun J hj => ?_⟩
    exact hw.2 ⟨hj.1,(sup_le_sup_right hu.le _).trans hj.2⟩
  have hl := (h.down (W:=U) (branch_mem.mpr ⟨hu,hU.trans hp⟩)).down
    (W:=W) (branch_mem.mpr ⟨hmin,hp⟩)
  refine ⟨⟨h.start,hw.isPrime,le_sup_left.trans (le_sup_left.trans hw.le),?_,?_,?_⟩,hl⟩
  · rw [Ideal.ofList_cons,Ideal.ofList_singleton]
    exact sup_le (le_sup_right.trans (le_sup_left.trans hw.le)) (le_sup_right.trans hw.le)
  · rw [h.rank,hl.rank]
    simp
    omega
  · rw [Ideal.ofList_cons,Ideal.ofList_singleton,←sup_assoc]
    intro J hj hi he
    rw [le_antisymm he (hw.2 ⟨hj,hi⟩ he)]

end Ladder
end Rect

end
end Koala7054

end RectParade7054

section RectPivot7054

set_option maxHeartbeats 640000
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
local instance stemPivot : CommRing Poly5 := inferInstance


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

lemma March.two_cap (h : March V P (f::r::l)) : CapAt (cut (cut V f) r) P (d5 P + l.length) := by
  have hh := h.final
  have he := h.through
  rw [Ideal.ofList_cons,Ideal.ofList_cons] at hh he
  rw [←sup_assoc,←sup_assoc] at hh
  exact cap_unwind hh h.stop (le_sup_right.trans (le_sup_right.trans he))

lemma March.next_iff (h : March V P (f::r::l)) (hw : W ∈ branches (cut V f) P) :
    J ∈ branches (cut W r) P ↔ J ∈ branches (cut (cut V f) r) P ∧ W ≤ J := by
  have := h.stop
  constructor
  · intro hj
    obtain ⟨hu,hl⟩ := branch_mem.mp hj
    have hh := (h.down hw).down hj
    have he := (branch_mem.mp hw).1.le
    refine ⟨branch_mem.mpr ⟨⟨⟨hu.isPrime,(sup_le_sup_right he _).trans hu.le⟩,?_⟩,hl⟩,
      le_sup_left.trans hu.le⟩
    intro R hr hle
    by_contra hne
    have hv := strict_dim hr.1 hu.isPrime (lt_of_le_not_ge hle hne)
    rw [hh.rank] at hv
    exact hv.not_ge (h.two_cap R hr.1 hr.2 (hle.trans hl))
  rintro ⟨hj,hj'⟩
  obtain ⟨hu,hl⟩ := branch_mem.mp hj
  refine branch_mem.mpr ⟨⟨⟨hu.isPrime,sup_le hj' (le_sup_right.trans hu.le)⟩,?_⟩,hl⟩
  intro R hr he
  exact hu.2 ⟨hr.1,(sup_le_sup_right (branch_mem.mp hw).1.le _).trans hr.2⟩ he

lemma branch_filter (hP : P.IsPrime) (hJ : J.IsPrime) (hl : J ≤ P) (I : Ideal Poly5) :
    (branches I P).filter (· ≤ J) = branches I J := by
  ext W
  rw [mem_filter,branch_mem,branch_mem]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hl⟩,h.2⟩⟩

lemma March.double (h : March V P (f::r::l)) (u : Ideal Poly5 → ℕ) :
    ∑ W ∈ branches (cut V f) P, cycleWeight (cut V f) W *
      (∑ J ∈ branches (cut W r) P, cycleWeight (cut W r) J * u J) =
    ∑ J ∈ branches (cut (cut V f) r) P, localBill (cut V f) J r * u J := by
  let T := branches (cut (cut V f) r) P
  have hi (W) (hw : W ∈ branches (cut V f) P) :
      branches (cut W r) P = T.filter (W ≤ ·) := by
    ext J
    exact (h.next_iff hw).trans mem_filter.symm
  simp_rw [sum_congr rfl (fun W hw => congrArg
    (fun t : Finset (Ideal Poly5) => cycleWeight (cut V f) W *
      (∑ J ∈ t, cycleWeight (cut W r) J * u J)) (hi W hw))]
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro J hJ
  obtain ⟨hj,hl⟩ := h.two hJ
  rw [←sum_filter,branch_filter h.stop hj.stop hl.low,localBill,sum_mul]
  simp only [mul_assoc,cut]

end Ladder
end Rect

end
end Koala7054

end RectPivot7054

section RectWay7054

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
local instance stemWay : CommRing Poly5 := inferInstance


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

abbrev Move := Ideal Poly5 → Poly5
def visit (P : Ideal Poly5) : List Move → Ideal Poly5 → ℕ
  | [],_ => 1
  | g::t,V => ∑ W ∈ branches (cut V (g V)) P, cycleWeight (cut V (g V)) W * visit P t W

def fixes (f : Poly5) : Move := fun _ => f
def cost (P V : Ideal Poly5) (l : List Poly5) := visit P (l.map fixes) V

lemma cost_cons (P V : Ideal Poly5) (f : Poly5) (l : List Poly5) :
    cost P V (f::l) = ∑ W ∈ branches (cut V f) P, cycleWeight (cut V f) W * cost P W l := by
  simp only [cost,List.map_cons,visit,fixes]

lemma March.swapped (h : March V P (f::r::l)) :
    cost P V (f::r::l) = cost P V (r::f::l) := by
  simp only [cost_cons]
  rw [h.double (fun W => cost P W l),h.flip.double (fun W => cost P W l)]
  refine sum_congr (congrArg (fun I => branches I P) (sup_right_comm _ _ _)) ?_
  intro J hJ
  have hp := (h.flip.two hJ).1.flip
  rw [interchange hp.side hp.flip.side hp.stop hp.start]

lemma ideal_perm (h : l.Perm l') : Ideal.ofList l = Ideal.ofList l' := by
  unfold Ideal.ofList
  congr 1
  ext x
  simpa using h.mem_iff (a:=x)

lemma March.perm (h : March V P l) (he : l.Perm l') : March V P l' where
  start := h.start
  stop := h.stop
  low := h.low
  through := by rw [←ideal_perm he];exact h.through
  rank := h.rank.trans (by rw [he.length_eq])
  final := by rw [←ideal_perm he];exact h.final

lemma March.cost_invariant (h : March V P l) (he : l.Perm l') : cost P V l = cost P V l' := by
  induction he generalizing V with
  | nil => rfl
  | cons a _ ih =>
    rw [cost_cons,cost_cons]
    exact sum_congr rfl fun _ hw => congrArg _ (ih (h.down hw))
  | swap => exact h.swapped
  | trans he _ ih₁ ih₂ => exact (ih₁ h).trans (ih₂ (h.perm he))

end Ladder
end Rect

end
end Koala7054

end RectWay7054

section RectOpening7054

set_option maxHeartbeats 610000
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
local instance stemOpening : CommRing Poly5 := inferInstance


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

lemma March.nil (hv : V.IsPrime) : March V V [] := by
  refine ⟨hv,hv,le_rfl,by simp [Ideal.ofList],by simp,?_⟩
  intro J hj he hh
  have ho : V ≤ J := le_sup_left.trans he
  exact le_of_eq (congrArg d5 (le_antisymm hh ho))

lemma March.cons (hv : V.IsPrime) (hp : P.IsPrime) (hl : V ≤ P)
    (ha : f ∈ P) (hf : f ∉ V)
    (hh : ∀ W ∈ branches (cut V f) P, March W P l) : March V P (f::l) := by
  obtain ⟨W,hw,hW⟩ := Ideal.exists_minimalPrimes_le (show cut V f ≤ P from cut_le.mpr ⟨hl,ha⟩)
  have hm := hh W (branch_mem.mpr ⟨hw,hW⟩)
  refine ⟨hv,hp,hl,?_,?_,?_⟩
  · rw [Ideal.ofList_cons]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ha) hm.through
  · rw [←next_dim hv hf hw,hm.rank,List.length_cons]
    omega
  intro J hj he hle
  rw [Ideal.ofList_cons,←sup_assoc] at he
  have := hj
  obtain ⟨Q,hq,hQ⟩ := Ideal.exists_minimalPrimes_le (show cut V f ≤ J from le_sup_left.trans he)
  exact (hh Q (branch_mem.mpr ⟨hq,hQ.trans hle⟩)).final J hj
    (sup_le hQ (le_sup_right.trans he)) hle

lemma March.single (h : March V P [f]) : (cut V f).IsMinimalPrime P :=
  min_cut h.start h.stop h.low h.rank h.off h.mem

lemma March.value (h : March V P [f]) :
    cost P V [f] = cycleWeight (cut V f) P := by
  have := h.stop
  have he : branches (cut V f) P = {P} := by
    ext Q
    rw [mem_singleton]
    exact ⟨fun hh => (h.down hh).same,fun he => he.symm ▸ branch_mem.mpr ⟨h.single,le_rfl⟩⟩
  rw [cost_cons,he,sum_singleton]
  exact mul_one _

lemma March.single_swap (h : March V P [f]) (hf : f ∈ U)
    (ht : Tight T U r) (hv : V ∈ T) (hp : P ∈ T) (hr : r ∈ P) :
    March V P [r] ∧ cost P V [r] ≤ cost P V [f] := by
  have ho : r ∉ V := fun he => h.off (ht.off h.start hv he _ hf)
  have hs : March V P [r] := by
    apply March.cons h.start h.stop h.low hr ho
    intro W hw
    have := h.stop
    obtain ⟨hw,hl⟩ := branch_mem.mp hw
    have hx : W = P := le_antisymm hl
      ((min_cut h.start h.stop h.low h.rank ho hr).2 ⟨hw.isPrime,hw.le⟩ hl)
    rw [hx]
    exact March.nil h.stop
  rw [hs.value,h.value]
  exact ⟨hs,cycles_le hs.single h.single (ht V hv P hp h.stop f hf)⟩

end Ladder
end Rect

end
end Koala7054

end RectOpening7054

section RectOrbit7054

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
local instance stemOrbit : CommRing Poly5 := inferInstance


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

def endsAt (P : Ideal Poly5) : List Poly5 → Ideal Poly5 → Finset (Ideal Poly5)
  | [],V => {V}
  | f::t,V => (branches (cut V f) P).biUnion (endsAt P t)

lemma March.last (h : March V P (l++[f])) (hf : f ∈ U)
    (ht : Tight T U r) (hv : endsAt P l V ⊆ T) (hp : P ∈ T) (hr : r ∈ P) :
    March V P (l++[r]) ∧ cost P V (l++[r]) ≤ cost P V (l++[f]) := by
  induction l generalizing V with
  | nil => exact h.single_swap hf ht (hv (mem_singleton_self _)) hp hr
  | cons a l ih =>
    rw [List.cons_append] at h ⊢
    have hh (W) (hw : W ∈ branches (cut V a) P) :=
      ih (h.down hw) (fun _ hm => hv (mem_biUnion.mpr ⟨W,hw,hm⟩))
    refine ⟨March.cons h.start h.stop h.low h.mem h.off (fun W hw => (hh W hw).1),?_⟩
    rw [List.cons_append,cost_cons,cost_cons]
    exact sum_le_sum fun W hw => Nat.mul_le_mul_left _ (hh W hw).2

lemma March.first (h : March V P (f::l)) (hf : f ∈ U)
    (ht : Tight T U r) (hv : endsAt P l V ⊆ T) (hp : P ∈ T) (hr : r ∈ P) :
    March V P (r::l) ∧ cost P V (r::l) ≤ cost P V (f::l) := by
  have h1 : (f::l).Perm (l++[f]) := List.perm_append_comm (l₁:=[f]) (l₂:=l)
  have h2 : (r::l).Perm (l++[r]) := List.perm_append_comm (l₁:=[r]) (l₂:=l)
  obtain ⟨hm,hh⟩ := (h.perm h1).last hf ht hv hp hr
  exact ⟨hm.perm h2.symm,(hm.cost_invariant h2.symm).symm.le.trans
    (hh.trans (h.cost_invariant h1).symm.le)⟩

end Ladder
end Rect

end
end Koala7054

end RectOrbit7054

section RectMuster7054

set_option maxHeartbeats 670000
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
local instance stemMuster : CommRing Poly5 := inferInstance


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

def Route (P : Ideal Poly5) : List (Move × System) → Ideal Poly5 → Prop
  | [],V => P.IsPrime ∧ V = P
  | (g,U)::t,V => V.IsPrime ∧ P.IsPrime ∧ V ≤ P ∧ g V ∈ U ∧ g V ∉ V ∧
    ∀ W ∈ branches (cut V (g V)) P, Route P t W

def picked (l : List Poly5) (G : List (Move × System)) :=
  List.Forall₂ (fun f q => f ∈ q.2) l G

def based (G : List (Move × System)) (P : Ideal Poly5) :=
  ∀ z ∈ G, baseOf z.2 P

theorem uniform_choice (hb : based G P) (ht : ∀ V ∈ T, Route P G V) :
    ∃ l, picked l G ∧ ∀ V ∈ T, March V P l ∧ cost P V l ≤ visit P (G.map Prod.fst) V := by
  induction G generalizing T with
  | nil =>
    refine ⟨[],.nil,fun V hv => ?_⟩
    obtain ⟨hp,rfl⟩ := (show P.IsPrime ∧ V = P from ht _ hv)
    exact ⟨March.nil hp,le_rfl⟩
  | cons z t ih =>
    obtain ⟨g,U⟩ := z
    let T' := T.biUnion (fun V => branches (cut V (g V)) P)
    have h' : ∀ W ∈ T', Route P t W := by
      intro W hw
      obtain ⟨V,hv,hW⟩ := mem_biUnion.mp hw
      exact (ht _ hv).2.2.2.2.2 W hW
    obtain ⟨l,hl,he⟩ := ih (fun _ hu => hb _ (List.mem_cons_of_mem _ hu)) h'
    let A' := insert P (T.biUnion (endsAt P l))
    obtain ⟨r,hr,hR⟩ := Tight.exists A' U
    refine ⟨r::l,List.Forall₂.cons hr hl,fun V hv => ?_⟩
    have he' (W) (hW : W ∈ branches (cut V (g V)) P) :=
      he W (mem_biUnion.mpr ⟨V,hv,hW⟩)
    have ht' := ht _ hv
    rw [Route] at ht'
    obtain ⟨hV,hP,hVP,hg,hg',_⟩ := ht'
    have hh : baseOf U P := hb (g,U) (List.mem_cons_self ..)
    have hm := March.cons hV hP hVP (hh _ hg) hg' (fun _ hW => (he' _ hW).1)
    obtain ⟨ha,ha'⟩ := hm.first hg hR (fun _ hx =>
      mem_insert_of_mem (mem_biUnion.mpr ⟨V,hv,hx⟩)) (mem_insert_self ..) (hh _ hr)
    refine ⟨ha,ha'.trans ?_⟩
    rw [cost_cons,List.map_cons,visit]
    exact sum_le_sum fun W hw => Nat.mul_le_mul_left _ (he' _ hw).2

end Ladder
end Rect

end
end Koala7054

end RectMuster7054

section RectRegister7054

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
local instance stemRegister : CommRing Poly5 := inferInstance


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

open IsLocalRing RingTheory.Sequence
variable {z₀ : Poly4} {x₀ : Fin 4 → BaseField}

lemma regular_restrict {R : Type*} [CommRing R] {U V : Ideal R} [U.IsPrime] [V.IsPrime]
    {t : List R} (h : V ≤ U)
    (hr : IsWeaklyRegular (Localization.AtPrime U)
      (t.map (algebraMap R (Localization.AtPrime U)))) :
    IsWeaklyRegular (Localization.AtPrime V)
      (t.map (algebraMap R (Localization.AtPrime V))) := by
  let A := Localization.AtPrime U
  let B := Localization.AtPrime V
  have he : U.primeCompl ≤ V.primeCompl := fun _ hu hv => hu (h hv)
  letI : Algebra A B := IsLocalization.localizationAlgebraOfSubmonoidLe A B _ _ he
  letI : IsScalarTower R A B := IsLocalization.localization_isScalarTower_of_submonoid_le A B _ _ he
  let T := V.primeCompl.map (algebraMap R A)
  have : IsLocalization T B := IsLocalization.isLocalization_of_submonoid_le A B _ _ he
  have hh := hr.of_isLocalization B T
  rw [List.map_map,show (algebraMap A B) ∘ (algebraMap R A) = algebraMap R B from
    funext fun _ => (IsScalarTower.algebraMap_apply _ _ _ _).symm] at hh
  exact hh

end Ladder
end Rect

end
end Koala7054

end RectRegister7054
