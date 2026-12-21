import ProximityPrize.SubmissionLower.ProofRectMarch7054

set_option autoImplicit false
set_option Elab.async false

section RectParam7054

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
local instance stemParam : CommRing Poly5 := inferInstance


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

lemma extend_at (h : localBound I P n) (hp : P.IsPrime) (hl : I ≤ P) :
    ∃ t : List Poly5, t.length = n ∧ (I ⊔ Ideal.ofList t).IsMinimalPrime P := by
  induction n generalizing I with
  | zero => exact ⟨[],rfl,by simpa [Ideal.ofList] using h.close hp hl⟩
  | succ n ih =>
    obtain ⟨f,hf,hm⟩ := h.step
    obtain ⟨t,ht,ht'⟩ := ih hm (cut_le.mpr ⟨hl,hf⟩)
    exact ⟨f::t,by rw [List.length_cons,ht],by rw [Ideal.ofList_cons,←sup_assoc];exact ht'⟩

lemma dim_five (h : V.IsPrime) : d5 V ≤ 5 := by
  rcases (bot_le : (⊥:Ideal Poly5) ≤ V).eq_or_lt with he|he
  · rw [←he,ambient_dim]
  have hh := strict_dim (by infer_instance) h he
  rw [ambient_dim] at hh
  exact hh.le

lemma free_parameters (U : System) (hn : m+n = 5) :
    ∃ t : List Poly5, t.length = m ∧ (∀ x ∈ t, x ∈ U) ∧ dropBound U (Ideal.ofList t) n := by
  induction m generalizing n with
  | zero =>
    exact ⟨[],rfl,by simp,fun V hv _ _ => by rw [show n = 5 by omega]; exact dim_five hv⟩
  | succ m ih =>
    obtain ⟨t,ht,hm,he⟩ := ih (n:=n+1) (by omega)
    obtain ⟨f,hf,ho⟩ := choose_after U (Ideal.ofList t)
    refine ⟨t++[f],by simp [ht],?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact hm x h
      simpa [List.mem_singleton.mp h] using hf
    · rw [Ideal.ofList_append,Ideal.ofList_singleton]
      exact drop_step he ho

theorem local_reference (hv : V.IsPrime) (hl : V ≤ P) (hp : P.IsPrime) (hn : n+d5 V = 5) :
    ∃ t : List Poly5, t.length = n ∧ (∀ x ∈ t, x ∈ V) ∧ complete P t := by
  obtain ⟨t,ht,hh,h⟩ := free_parameters (V.restrictScalars BaseField) hn
  have hit : localBound (Ideal.ofList t) P (d5 V) := by
    intro J hj he _
    by_cases hb : V ≤ J
    · rcases hb.eq_or_lt with rfl|hy
      · exact le_rfl
      exact (strict_dim hv hj hy).le
    exact h J hj he hb
  have hi : Ideal.ofList t ≤ V := Ideal.span_le.mpr fun x hx => hh x hx
  obtain ⟨s,hs,hs'⟩ := extend_at hit hp (hi.trans hl)
  exact ⟨t,ht,hh,s,by rw [List.length_append,ht,hs,hn],by rw [Ideal.ofList_append];exact hs'⟩

end Ladder
end Rect

end
end Koala7054

end RectParam7054

section RectPrimary7054

set_option maxHeartbeats 680000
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
local instance stemRogue : CommRing Poly5 := inferInstance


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

lemma March.primary (h : March ⊥ P l) : (Ideal.ofList l).IsMinimalPrime P := by
  refine ⟨⟨h.stop,h.through⟩,fun W hw he => ?_⟩
  by_contra ht
  have hh := h.final W hw.1 (sup_le bot_le hw.2) he
  exact (strict_dim hw.1 h.stop (lt_of_le_not_ge he ht)).not_ge hh

def BelowPoint (P : Ideal Poly5) := ∃ z x, P ≤ point z x

lemma March.regular [P.IsPrime] (h : March ⊥ P l) (he : BelowPoint P) :
    IsWeaklyRegular (Localization.AtPrime P) (l.map (algebraMap Poly5 (Localization.AtPrime P))) := by
  obtain ⟨z,x,hl⟩ := he
  let R := Localization.AtPrime P
  let e := algebraMap Poly5 R
  let _ : Algebra BaseField R := (e.comp (algebraMap BaseField Poly5)).toAlgebra
  have hRad : (Ideal.ofList (l.map e)).radical = maximalIdeal R := by
    rw [ofList_map]
    exact (IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes R P _ h.primary).trans
      (IsLocalization.AtPrime.map_eq_maximalIdeal _ _)
  have hp : (point z x).IsPrime := point_prime _ _
  have hen : l.length + d5 P = 5 := by rw [add_comm,←h.rank,ambient_dim]
  obtain ⟨t,ht,hm,hc⟩ := local_reference h.stop hl hp hen
  have hw := regular_restrict hl (seq_regular hc)
  have hmem (b) (hb : b ∈ t.map e) : b ∈ maximalIdeal R := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R P u).mpr (hm u hu)
  have hInf : Infinite BaseField := Infinite.of_injective _ (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
  exact K1_13_7_5_3_3_1.weaklyRegular_of_parameters (k:=BaseField) (t.map e) (l.map e)
    (by rw [List.length_map,List.length_map,ht]) hmem
    ((IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem).mpr hw) hRad

lemma March.equal_length (h : March ⊥ P l) (he : BelowPoint P) :
    localLength (seq l) P h.stop = localLength (Ideal.ofList l) P h.stop := by
  have := h.stop
  let R := Localization.AtPrime P
  let e := algebraMap Poly5 R
  have hh := seq_after e _ (h.regular he)
  rw [ofList_map] at hh
  change Module.length R (R ⧸ (seq l).map e) = Module.length R (R ⧸ (Ideal.ofList l).map e)
  rw [hh]

end Ladder
end Rect

end
end Koala7054

end RectPrimary7054

section RectAppend7054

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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance stemAppend : CommRing Poly5 := inferInstance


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

lemma under_list {j : ℕ} (h : Rect.below I j) (he : j = n + l.length) :
    Rect.below (I ⊔ Ideal.ofList l) n := by
  induction l using List.reverseRecOn generalizing n with
  | nil => simpa [Ideal.ofList,he] using h
  | append_singleton l a ih =>
    rw [Ideal.ofList_append,Ideal.ofList_singleton,←sup_assoc]
    apply Rect.below.adjoin
    apply ih
    simp at he
    omega

lemma under_branch (hv : V.IsPrime) (he : d5 V = n+l.length) :
    Rect.below (V ⊔ Ideal.ofList l) n :=
  under_list (j:=d5 V) (fun W hw => by
    rw [le_antisymm hw.le (hw.2 ⟨hv,le_rfl⟩ hw.le)]) he

lemma March.direct (h : March V P (l++[f])) : f ∈ P ∧ Ideal.ofList l ≤ P := by
  have hh := h.through
  rw [Ideal.ofList_append,Ideal.ofList_singleton] at hh
  exact ⟨(Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hh),le_sup_left.trans hh⟩

lemma March.ceiling (h : March V P (l++[f])) : CapAt (V ⊔ Ideal.ofList l) P (d5 P + 1) := by
  have hh := h.final
  rw [Ideal.ofList_append,Ideal.ofList_singleton,←sup_assoc] at hh
  exact cap_prior hh h.stop h.direct.1

lemma March.split (h : March V P (l++[f])) (hw : W ∈ branches (V ⊔ Ideal.ofList l) P) :
    March V W l ∧ March W P [f] := by
  have := h.stop
  obtain ⟨hw,hl⟩ := branch_mem.mp hw
  have hlen : d5 V = d5 P+1+l.length := by
    rw [h.rank,List.length_append,List.length_singleton]
    omega
  have he := cap_dim h.ceiling (under_branch h.start hlen) hw hl
  refine ⟨⟨h.start,hw.isPrime,le_sup_left.trans hw.le,le_sup_right.trans hw.le,?_,?_⟩,
    ⟨hw.isPrime,h.stop,hl,?_,he,?_⟩⟩
  · rw [hlen,he]
  · intro J hj hi hle
    rw [le_antisymm hle (hw.2 ⟨hj,hi⟩ hle)]
  · rw [Ideal.ofList_singleton]
    exact (Ideal.span_singleton_le_iff_mem _).mpr h.direct.1
  intro J hj hi
  apply h.final _ hj
  rw [Ideal.ofList_append,←sup_assoc]
  exact (sup_le_sup_right hw.le _).trans hi

end Ladder
end Rect

end
end Koala7054

end RectAppend7054

section RectShuffle7054

set_option maxHeartbeats 720000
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
local instance stemShuffle : CommRing Poly5 := inferInstance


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

lemma March.fork (h : March V P ((f::l)++[r])) (hw : W ∈ branches (cut V f) P) :
    J ∈ branches (W ⊔ Ideal.ofList l) P ↔
      J ∈ branches (V ⊔ Ideal.ofList (f::l)) P ∧ W ≤ J := by
  have := h.stop
  constructor
  · intro hj
    obtain ⟨hu,hl⟩ := branch_mem.mp hj
    have hh := ((h.down hw).split hj).2
    have hi : V ⊔ Ideal.ofList (f::l) ≤ J := by
      rw [Ideal.ofList_cons,←sup_assoc]
      exact (sup_le_sup_right (branch_mem.mp hw).1.le _).trans hu.le
    refine ⟨branch_mem.mpr ⟨⟨⟨hu.isPrime,hi⟩,?_⟩,hl⟩,le_sup_left.trans hu.le⟩
    intro R hr hle
    by_contra hne
    have hv := strict_dim hr.1 hu.isPrime (lt_of_le_not_ge hle hne)
    rw [hh.rank] at hv
    exact hv.not_ge (h.ceiling R hr.1 hr.2 (hle.trans hl))
  rintro ⟨hj,hj'⟩
  obtain ⟨hu,hl⟩ := branch_mem.mp hj
  have hi := hu.le
  rw [Ideal.ofList_cons,←sup_assoc] at hi
  refine branch_mem.mpr ⟨⟨⟨hu.isPrime,sup_le hj' (le_sup_right.trans hi)⟩,?_⟩,hl⟩
  intro R hr he
  apply hu.2 _ he
  rw [Ideal.ofList_cons,←sup_assoc]
  exact ⟨hr.1,(sup_le_sup_right (branch_mem.mp hw).1.le _).trans hr.2⟩

lemma March.compute (h : March V P (l++[r])) :
    cost P V (l++[r]) = ∑ W ∈ branches (V ⊔ Ideal.ofList l) P,
      cost W V l * cycleWeight (cut W r) P := by
  have := h.stop
  induction l generalizing V with
  | nil =>
    have he : branches (V ⊔ Ideal.ofList []) P = {V} := by
      rw [show V ⊔ Ideal.ofList [] = V by simp [Ideal.ofList]]
      ext W
      rw [mem_singleton,branch_mem]
      exact ⟨fun hw => le_antisymm (hw.1.2 ⟨h.start,le_rfl⟩ hw.1.le) hw.1.le,
        fun hw => hw.symm ▸ ⟨⟨⟨h.start,le_rfl⟩,fun _ h _ => h.2⟩,h.low⟩⟩
    rw [he,sum_singleton]
    exact h.value.trans (one_mul _).symm
  | cons f l ih =>
    let T := branches (V ⊔ Ideal.ofList (f::l)) P
    have hi (W) (hw : W ∈ branches (cut V f) P) :
        cost P W (l++[r]) =
        ∑ J ∈ T.filter (W ≤ ·), cost J W l * cycleWeight (cut J r) P := by
      rw [ih (h.down hw),show branches (W ⊔ Ideal.ofList l) P = T.filter (W ≤ ·) from ?_]
      ext J
      exact (h.fork hw).trans mem_filter.symm
    rw [List.cons_append,cost_cons]
    rw [sum_congr rfl (fun W hw => congrArg (fun z => cycleWeight (cut V f) W * z) (hi W hw))]
    simp only [sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro J hJ
    obtain ⟨hj,hl⟩ := h.split hJ
    rw [←sum_filter,branch_filter h.stop hj.stop hl.low,cost_cons,sum_mul]
    simp only [mul_assoc]

end Ladder
end Rect

end
end Koala7054

end RectShuffle7054

section RectCostBound7054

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
local instance stemTrackCost : CommRing Poly5 := inferInstance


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

open K1_13_7_2_5_4 (saturate le_saturate)

lemma March.powers (h : March ⊥ P (l++[a])) (he : BelowPoint P) (n : ℕ) :
    (n : ℕ∞) * localLength (cut (Ideal.ofList l) a) P h.stop ≤
      localLength (cut (Ideal.ofList l) (a^n)) P h.stop := by
  have h0 := h.equal_length he
  rw [Ideal.ofList_append,Ideal.ofList_singleton,
      show seq (l ++ [a]) = strict (seq l) a by simp [seq],strict] at h0
  let J := saturate (seq l) a
  have h1 : localLength (J ⊔ Ideal.span {a^n}) P h.stop =
      (n : ℕ∞) * localLength (J ⊔ Ideal.span {a}) P h.stop :=
    Koala6979.Part24.length_cut_pow (reg_sat (seq l) a) n ⟨P,h.stop⟩
  unfold cut
  rw [←h0,←h1]
  exact length_mono h.stop (sup_le_sup_right (seq_le.trans (le_saturate _ _)) _)

lemma March.bill (h : March ⊥ P (l++[a])) (he : BelowPoint P) :
    cycleWeight (Ideal.ofList (l++[a])) P ≤ localBill (Ideal.ofList l) P a := by
  have := h.stop
  have hh := h.ceiling
  rw [bot_sup_eq] at hh
  have hs (W) (hw : W ∈ branches (Ideal.ofList l) P) : (cut W a).IsMinimalPrime P :=
    (h.split (W:=W) (by rwa [bot_sup_eq])).2.single
  obtain ⟨c,hc⟩ := local_upper zeroSpace P (Ideal.ofList l) a (hh.pure h.stop rfl) hs
  have hl : (c+1)*cycleWeight (Ideal.ofList (l++[a])) P ≤ c+(c+1)*localBill (Ideal.ofList l) P a := by
    apply ENat.natCast_le_natCast.mp
    rw [Nat.cast_mul,cycles h.primary]
    change _ * localLength (Ideal.ofList (l++[a])) P h.stop ≤ _
    rw [Ideal.ofList_append,Ideal.ofList_singleton]
    exact (h.powers he _).trans (hc _)
  by_contra! hn
  have h' := (Nat.mul_le_mul_left (c+1)
    (show localBill (Ideal.ofList l) P a + 1 ≤ cycleWeight (Ideal.ofList (l++[a])) P from hn)).trans hl
  rw [Nat.mul_add,mul_one] at h'
  omega

theorem March.pay (h : March ⊥ P l) (he : BelowPoint P) :
    cycleWeight (Ideal.ofList l) P ≤ cost P ⊥ l := by
  induction l using List.reverseRecOn generalizing P with
  | nil =>
    have := h.stop
    have hj := h.same
    have hu : Ideal.ofList ([]:List Poly5) = P := by rw [←hj];simp [Ideal.ofList]
    apply ENat.natCast_le_natCast.mp
    rw [cycles h.primary]
    change localLength (Ideal.ofList ([]:List Poly5)) P h.stop ≤ ((1:ℕ):ℕ∞)
    rw [hu,length_vertex,Nat.cast_one]
  | append_singleton l x ih =>
    refine (h.bill he).trans ?_
    rw [h.compute,bot_sup_eq]
    refine sum_le_sum (fun W hw => Nat.mul_le_mul_right _ ?_)
    have hs := h.split (W:=W) (by rwa [bot_sup_eq])
    obtain ⟨z,x',hh⟩ := he
    exact ih hs.1 ⟨z,x',hs.2.low.trans hh⟩

end Ladder
end Rect

end
end Koala7054

end RectCostBound7054

section RectTreeWalk7054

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
local instance stemTreeWalk : CommRing Poly5 := inferInstance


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

def Pass (P : Ideal Poly5) : List Move → Ideal Poly5 → Prop
  | [],V => V = P
  | g::t,V => V.IsPrime ∧ P.IsPrime ∧ V ≤ P ∧ g V ∉ V ∧ g V ∈ P ∧
      ∀ W ∈ branches (cut V (g V)) P, Pass P t W

lemma Route.pass (h : Route P G V) (hb : based G P) : Pass P (G.map Prod.fst) V := by
  induction G generalizing V with
  | nil => exact h.2
  | cons z l ih =>
    obtain ⟨g,U⟩ := z
    rw [Route] at h
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,
      hb (g,U) (List.mem_cons_self ..) _ h.2.2.2.1,?_⟩
    exact fun W hw => ih (h.2.2.2.2.2 W hw) (fun _ he => hb _ (List.mem_cons_of_mem _ he))

lemma Route.uniform (h : Route P G ⊥) (hb : based G P) (hp : BelowPoint P) :
    ∃ l, picked l G ∧ March ⊥ P l ∧ cycleWeight (Ideal.ofList l) P ≤ visit P (G.map Prod.fst) ⊥ := by
  obtain ⟨l,hl,hm⟩ := uniform_choice hb (T:={⊥}) (by simpa)
  obtain ⟨he,hh⟩ := hm _ (mem_singleton_self _)
  exact ⟨l,hl,he,(he.pay hp).trans hh⟩

def Offer (D : Bounds) (S : Finset (Fin 5)) (steps : Ideal Poly5 → List Move)
    (price : Ideal Poly5 → ℚ) (T : Finset (Ideal Poly5)) :=
  ∀ (V : Ideal Poly5), V.IsPrime → Bound V S.card →
    ∀ R ⊆ T, (∀ P ∈ R, Pass P (steps P) V) →
    (∑ P ∈ R, (visit P (steps P) V:ℚ) * price P) ≤ mass D.shape V S

lemma divisor_total (hv : V.IsPrime) (hb : Bound V (S.card+1)) (hi : i ∉ S)
    (hf : Size f (D.c i) (D.b i)) (ho : f ∉ V)
    (hW : ∀ W ∈ T, (cut V f).IsMinimalPrime W) :
    (∑ W ∈ T, (cycleWeight (cut V f) W:ℚ) * mass D.shape W S) ≤ mass D.shape V (insert i S) := by
  exact divisor D.shape V S i hv hi hb f (D.fits i hf) ho T id (cycleWeight (cut V f))
    (Set.injOn_id _) (fun W hw => ⟨hW W hw,(cycles (hW W hw)).le⟩)

end Ladder
end Rect

end
end Koala7054

end RectTreeWalk7054

section RectUpriver7054

set_option maxHeartbeats 620000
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
local instance stemUpriver : CommRing Poly5 := inferInstance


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

lemma one_more_bound (hv : V.IsPrime) (hb : Bound V (n+1)) (ho : f ∉ V)
    (hw : (cut V f).IsMinimalPrime W) : Bound W n := by
  have hr : IsLeftRegular (Ideal.Quotient.mk V f) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp ho)
  exact Bound.mono hw.le (after_section hr hb)

lemma Offer.step (h : Offer D S steps price T) (hi : i ∉ S)
    (hf : ∀ V, Size (g₀ V) (D.c i) (D.b i)) : Offer D (insert i S) (fun P => g₀ :: steps P) price T := by
  intro V hv hb R hr hs
  rw [card_insert_of_notMem hi] at hb
  rcases R.eq_empty_or_nonempty with he|⟨P,hP⟩
  · rw [he,sum_empty]
    exact mass_nonneg _ _ _ (by rwa [card_insert_of_notMem hi])
  have ho : g₀ V ∉ V := (hs P hP).2.2.2.1
  let I := cut V (g₀ V)
  let U := R.biUnion (branches I)
  have hh (W) (hw : W ∈ U) : I.IsMinimalPrime W := by
    obtain ⟨J,hj,hJ⟩ := mem_biUnion.mp hw
    have := (hs J hj).2.1
    exact (branch_mem.mp hJ).1
  simp only [visit,Nat.cast_sum,Nat.cast_mul]
  rw [fold_pairs R (branches I) (fun W => (cycleWeight I W:ℚ))
    (fun W Q => (visit Q (steps Q) W:ℚ)) price]
  refine le_trans ?_ (divisor_total hv hb hi (hf V) ho hh)
  refine sum_le_sum fun W hW => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine h W (hh W hW).isPrime (one_more_bound hv hb ho (hh W hW)) _
    (Subset.trans (filter_subset _ _) hr) ?_
  intro J hj
  obtain ⟨hJ,hw⟩ := mem_filter.mp hj
  exact (hs J hJ).2.2.2.2.2 _ hw

lemma Offer.total (h : Offer D univ steps price T)
    (hh : ∀ P ∈ T, Pass P (steps P) ⊥) :
    (∑ P ∈ T, (visit P (steps P) ⊥:ℚ) * price P) ≤ area D := by
  exact (h ⊥ (by infer_instance) (by simpa using ambient) T (Subset.refl _) hh).trans_eq D.full

lemma Offer.vacant (D : Bounds) (S : Finset (Fin 5)) (T : Finset (Ideal Poly5)) :
    Offer D S (fun _ => []) (fun P => mass D.shape P S) T := by
  intro V hv hb R hr hs
  rcases R.eq_empty_or_nonempty with he|⟨P,hP⟩
  · rw [he,sum_empty];exact mass_nonneg _ _ _ hb
  have he : R = {V} := by
    ext J
    rw [mem_singleton]
    exact ⟨fun hj => (show V = J from hs J hj).symm,fun hJ =>
      hJ.symm ▸ (show V = P from hs _ hP).symm ▸ hP⟩
  rw [he,sum_singleton]
  simp [visit]

end Ladder
end Rect

end
end Koala7054

end RectUpriver7054

section RectUnion7054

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
local instance stemUnion : CommRing Poly5 := inferInstance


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

def late (g₀ : Move) (P : Ideal Poly5) : List Move := if d5 P = 2 then [] else [g₀]
def unitCharge (D : Bounds) (P : Ideal Poly5) :=
  if d5 P = 2 then mass D.shape P {3,4} else mass D.shape P {3}

def distinctAt (T : Finset (Ideal Poly5)) :=
  ∀ V ∈ T, d5 V = 2 → ∀ P ∈ T, d5 P ≠ 2 → ¬V ≤ P

lemma Offer.combine (hc : distinctAt T) (hf : ∀ V, Size (g₀ V) (D.c 4) (D.b 4)) :
    Offer D {3,4} (late g₀) (unitCharge D) T := by
  intro V hv hb R hr hs
  have hh : ({3,4} : Finset (Fin 5)) = insert 4 {3} := by decide
  by_cases he : ∃ W ∈ R, d5 W = 2
  · obtain ⟨W,hW,hd⟩ := he
    have he' := hs W hW
    rw [late,ite_eq_left hd,Pass] at he'
    have h2 (P) (hp : P ∈ R) : d5 P = 2 := by
      by_contra hn
      have h1 := hs P hp
      rw [late,ite_eq_right hn,Pass] at h1
      exact hc W (hr hW) hd P (hr hp) hn (he' ▸ h1.2.2.1)
    refine le_trans ?_ (Offer.vacant D {3,4} T V hv hb R hr ?_)
    · exact le_of_eq (sum_congr rfl fun P hp => by rw [late,unitCharge,ite_eq_left (h2 _ hp),ite_eq_left (h2 _ hp)])
    · exact fun P hp => by simpa only [late,ite_eq_left (h2 _ hp)] using hs P hp
  · push Not at he
    have hw := (Offer.vacant D {3} T).step (by decide : (4:Fin 5) ∉ ({3}:Finset (Fin 5))) hf
    rw [hh] at hb ⊢
    refine le_trans ?_ (hw V hv hb R hr ?_)
    · exact le_of_eq (sum_congr rfl fun P hp => by rw [late,unitCharge,ite_eq_right (he _ hp),ite_eq_right (he _ hp)])
    · exact fun P hp => by simpa only [late,ite_eq_right (he _ hp)] using hs P hp

def Shared (D : Bounds) (g₀ g₁ g₂ g₃ : Move) :=
  (∀ V, Size (g₀ V) (D.c 0) (D.b 0)) ∧
  (∀ V, Size (g₁ V) (D.c 1) (D.b 1)) ∧
  (∀ V, Size (g₂ V) (D.c 2) (D.b 2)) ∧
  (∀ V, Size (g₃ V) (D.c 4) (D.b 4))

def lane (g₀ g₁ g₂ g₃ : Move) (P : Ideal Poly5) :=
  g₀::g₁::g₂::late g₃ P

lemma Shared.fund {g₁ g₂ g₃ : Move} (h : Shared D g₀ g₁ g₂ g₃) (ht : distinctAt T) :
    Offer D univ (lane g₀ g₁ g₂ g₃) (unitCharge D) T := by
  rw [show (univ:Finset (Fin 5)) = {0,1,2,3,4} by decide]
  exact (((Offer.combine ht h.2.2.2).step (by decide) h.2.2.1).step (by decide) h.2.1).step
    (by decide) h.1

end Ladder
end Rect

end
end Koala7054

end RectUnion7054
