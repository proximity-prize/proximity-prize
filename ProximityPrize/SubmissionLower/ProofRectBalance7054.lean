import ProximityPrize.SubmissionLower.ProofRectDispatch7054

set_option autoImplicit false
set_option Elab.async false

section RectBalance7054

set_option maxHeartbeats 600000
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
local instance rtBalance : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

lemma total_split {P Q : K → Prop} {x y : ℚ}
    (ht : ∀ γ ∈ Δ, P γ ∨ Q γ)
    (hp : ∀ E : Finset K, E ⊆ Δ → (∀ γ ∈ E, P γ) → (E.card:ℚ) ≤ x)
    (hq : ∀ E : Finset K, E ⊆ Δ → (∀ γ ∈ E, Q γ) → (E.card:ℚ) ≤ y) :
    (Δ.card:ℚ) ≤ x+y := by
  rw [←card_filter_add_card_filter_not P,Nat.cast_add]
  exact add_le_add (hp _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))
    (hq _ (filter_subset _ _) (fun γ h => (ht _ (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2))

theorem EndFees.charge (h : EndFees M l g₀) (hm : RangeOK M)
    (rule : IsolatedJet22JSpec7014) (hs : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, ∃ W, Routed l g₀ W ∧ d5 W = 1 ∧ W ≤ mark M F γ ∧
      ((∃ x y, Axes (liftIdeal W) x y) → h.R.w ≤ tally (Ideal.ofList l) W g₀ ∧
        (graph parameter ∈ W → alone h.last.c W))) :
    (Δ.card:ℚ) ≤ h.total := by
  let P := fun γ => ∃ W, Routed l g₀ W ∧ missing M F Δ W ∧ W ≤ mark M F γ
  let Q := fun γ => ∃ W, Meets l g₀ h.R.w W ∧ d5 W = 1 ∧ graph parameter ∉ W ∧ W ≤ mark M F γ
  let T := fun γ => ∃ W, Meets l g₀ h.R.w W ∧ d5 W = 1 ∧ graph parameter ∈ W ∧
    alone h.last.c W ∧ W ≤ mark M F γ
  have he (γ) (hγ : γ ∈ Δ) : P γ ∨ (Q γ ∨ T γ) := by
    obtain ⟨W,hW,hd,hh,hr⟩ := ho γ hγ
    by_cases ha : ∃ x y, Axes (liftIdeal W) x y
    · obtain ⟨hx,hy⟩ := hr ha
      by_cases hg : graph parameter ∈ W
      · exact .inr (.inr ⟨W,⟨hW,hx⟩,hd,hg,hy hg,hh⟩)
      exact .inr (.inl ⟨W,⟨hW,hx⟩,hd,hg,hh⟩)
    exact .inl ⟨W,hW,⟨hd,fun _ _ _ _ => ha⟩,hh⟩
  exact total_split he (fun _ he hP => h.first.sparse h.ceiling hm hs he hP) (fun _ he hQ =>
    total_split hQ (fun _ hE hz => h.next.pierce h.R.pos (hE.trans (he.trans hs)) h.graphable hz)
      (fun _ hE hz => h.last.total hm rule (hE.trans (he.trans hs)) hz))

end Ladder
end Rect

end
end Koala7054

end RectBalance7054

section RectTree7054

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
local instance stemTree : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

abbrev Load := Ideal Poly5 → ℕ → Prop
variable {p : Load}

structure Account (D : Bounds) (S : Finset (Fin 5)) (p : Load) : Prop where
  valid : ∀ P w, p P w → P.IsPrime ∧ Bound P S.card
  cost : ∀ (T : Finset (Ideal Poly5)) (m : Ideal Poly5 → ℕ), (∀ P ∈ T, p P (m P)) →
    (∑ P ∈ T, (m P:ℚ)*mass D.shape P S) ≤ area D

def debit (p : Load) (g₀ : Ideal Poly5 → Poly5) (P : Ideal Poly5) (w : ℕ) : Prop :=
  ∃ (v : Finset (Ideal Poly5)) (m : Ideal Poly5 → ℕ), v.Nonempty ∧
    (∀ V ∈ v, p V (m V) ∧ g₀ V ∉ V ∧ (V ⊔ Ideal.span {g₀ V}).IsMinimalPrime P) ∧
    w ≤ ∑ V ∈ v, m V * cycleWeight (V ⊔ Ideal.span {g₀ V}) P

lemma debit.from_one (hp : p V w) (ho : g₀ V ∉ V)
    (h : (V ⊔ Ideal.span {g₀ V}).IsMinimalPrime P) : debit p g₀ P w := by
  refine ⟨{V}, fun _ => w, singleton_nonempty _, ?_, ?_⟩
  · simp only [mem_singleton,forall_eq]
    exact ⟨hp,ho,h⟩
  rw [sum_singleton]
  apply Nat.le_mul_of_pos_right
  change 1 ≤ _
  apply ENat.natCast_le_natCast.mp
  rw [Nat.cast_one,cycles h]
  exact one_le_localLength h

lemma Account.next (h : Account D (insert i S) p) (hi : i ∉ S)
    (hp : debit p g₀ P w) : P.IsPrime ∧ Bound P S.card := by
  obtain ⟨v,m,⟨V,hV⟩,he,_⟩ := hp
  obtain ⟨h1,h2,h3⟩ := he V hV
  obtain ⟨hv,hd⟩ := h.valid _ _ h1
  rw [card_insert_of_notMem hi] at hd
  have hr : IsLeftRegular (Ideal.Quotient.mk V (g₀ V)) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp h2)
  exact ⟨h3.isPrime,Bound.mono h3.le (after_section hr hd)⟩

lemma Account.of_seq (h : Bound (seq l) S.card ∧ mass D.shape (seq l) S ≤ area D) :
    Account D S (fun P w => MainBranch l w P) where
  valid _ _ hm := ⟨hm.low.isPrime,hm.bound h.1⟩
  cost T m ht := charge_seq (D:=D) h T m (fun _ hp =>
    let hm := ht _ hp
    ⟨hm.seen,hm.low,hm.weight⟩)

end Ladder
end Rect

end
end Koala7054

end RectTree7054

section RectTimber7054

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
local instance stemTimber : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

lemma largest {α : Type} [DecidableEq α] [Nonempty α] (T : Finset α)
    (v : α → Finset α) (m : α → α → ℕ) :
    ∃ b : α → α, ∀ V ∈ T.biUnion v, b V ∈ T ∧ V ∈ v (b V) ∧
      ∀ P ∈ T, V ∈ v P → m P V ≤ m (b V) V := by
  have hh (V) (hv : V ∈ T.biUnion v) :
      ∃ P ∈ T, V ∈ v P ∧ ∀ Q ∈ T, V ∈ v Q → m Q V ≤ m P V := by
    obtain ⟨P,hp,hv⟩ := mem_biUnion.mp hv
    obtain ⟨Q,hq,ht⟩ := exists_max_image (T.filter (fun R => V ∈ v R)) (fun R => m R V)
      ⟨P,mem_filter.mpr ⟨hp,hv⟩⟩
    exact ⟨Q,(mem_filter.mp hq).1,(mem_filter.mp hq).2,fun R hr hx => ht R (mem_filter.mpr ⟨hr,hx⟩)⟩
  choose! b hb using hh
  exact ⟨b,hb⟩

lemma debit.fit (T : Finset (Ideal Poly5)) (u : Ideal Poly5 → ℕ)
    (ht : ∀ P ∈ T, debit p g₀ P (u P)) :
    ∃ (v : Ideal Poly5 → Finset (Ideal Poly5)) (m : Ideal Poly5 → ℕ),
      (∀ V ∈ T.biUnion v, p V (m V) ∧ g₀ V ∉ V) ∧
      (∀ P ∈ T, ∀ V ∈ v P, (V ⊔ Ideal.span {g₀ V}).IsMinimalPrime P) ∧
      (∀ P ∈ T, u P ≤ ∑ V ∈ v P, m V * cycleWeight (V ⊔ Ideal.span {g₀ V}) P) := by
  unfold debit at ht
  choose! v m hm using ht
  obtain ⟨b,hb⟩ := largest T v m
  refine ⟨v,fun V => m (b V) V,?_,fun P hp V hv => ((hm P hp).2.1 V hv).2.2,?_⟩
  · intro V hV
    obtain ⟨hp,hv,_⟩ := hb V hV
    have he := (hm (b V) hp).2.1 V hv
    exact ⟨he.1,he.2.1⟩
  intro P hp
  refine (hm P hp).2.2.trans (sum_le_sum (fun V hv => Nat.mul_le_mul_right _ ?_))
  exact (hb V (mem_biUnion.mpr ⟨P,hp,hv⟩)).2.2 P hp hv

end Ladder
end Rect

end
end Koala7054

end RectTimber7054

section RectExtend7054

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
local instance stemExtend : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

theorem Account.extend (h : Account D (insert i S) p) (hi : i ∉ S)
    (hs : ∀ V, Size (g₀ V) (D.c i) (D.b i)) : Account D S (debit p g₀) where
  valid _ _ hp := h.next hi hp
  cost T u ht := by
    obtain ⟨v,m,hm,he,hv⟩ := debit.fit T u ht
    let c := fun V P => cycleWeight (V ⊔ Ideal.span {g₀ V}) P
    refine le_trans (b := ∑ P ∈ T, (∑ V ∈ v P, (m V : ℚ) * c V P) * mass D.shape P S) ?_ ?_
    · apply sum_le_sum
      intro P hp
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _ _ (h.next hi (ht P hp)).2)
      simpa only [Nat.cast_sum,Nat.cast_mul,c] using (Nat.cast_le (α:=ℚ)).mpr (hv P hp)
    rw [fold_pairs T v (fun V => (m V:ℚ)) (fun V P => (c V P:ℚ)) (fun P => mass D.shape P S)]
    refine le_trans ?_ (h.cost (T.biUnion v) m (fun V hh => (hm _ hh).1))
    refine sum_le_sum fun V hh => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨hV,hout⟩ := hm V hh
    obtain ⟨hp,hb⟩ := h.valid V _ hV
    rw [card_insert_of_notMem hi] at hb
    refine divisor D.shape V S i hp hi hb _ (D.fits _ (hs V)) hout _
      id (cycleWeight (V ⊔ Ideal.span {g₀ V})) (Set.injOn_id _) ?_
    intro P hP
    obtain ⟨hP,hv'⟩ := mem_filter.mp hP
    have hmin := he P hP V hv'
    exact ⟨hmin,(cycles hmin).le⟩

lemma Account.sum (h : Account D S p) (T : Finset (Ideal Poly5))
    (ht : ∀ P ∈ T, p P w) : (w:ℚ) * ∑ P ∈ T, mass D.shape P S ≤ area D := by
  rw [mul_sum]
  exact h.cost T (fun _ => w) ht

lemma Account.one (h : Account D S p) (hp : p P w) :
    (w:ℚ) * mass D.shape P S ≤ area D := by
  simpa using h.sum (w:=w) {P} (by simpa)

end Ladder
end Rect

end
end Koala7054

end RectExtend7054

section RectTreeCost7054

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
local instance stemTreeCost : CommRing Poly5 := inferInstance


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
open Koala7000.StaticDiff

def Carries (p : Load) (I P : Ideal Poly5) :=
  ∀ V ∈ branches I P, p V (cycleWeight I V)

theorem Carries.compare (hh : Carries p (Ideal.ofList l) P) (hr : Routed l g₀ P)
    (ht : Tight T U a) (hp : P ∈ T) (ha : a ∈ P) (h1 : CapAt (Ideal.ofList l) P (n+1))
    (h2 : CapAt (Ideal.ofList l ⊔ Ideal.span {a}) P n) (hd : d5 P = n)
    (hu : ∀ V ∈ branches (Ideal.ofList l) P, V ∈ T ∧ g₀ V ∈ U)
    (hx : seenAt (l++[a]) P)
    (hw : (w:ℕ∞) ≤ localLength (Ideal.ofList l ⊔ Ideal.span {a}) P hr.prime) :
    debit p g₀ P w := by
  have := hr.prime
  obtain ⟨V,hv,hl⟩ := Ideal.exists_minimalPrimes_le hr.below
  obtain ⟨z,x,hc,hx⟩ := hx
  refine ⟨branches (Ideal.ofList l) P,cycleWeight (Ideal.ofList l),
    ⟨V,branch_mem.mpr ⟨hv,hl⟩⟩,fun J hy => ⟨hh _ hy,hr.route _ hy⟩,?_⟩
  exact (CapAt.budget hr.prime hx hc rfl h1 hd ha h2 hw).trans (hr.compare ht hp ha h2 hd hu)

theorem Carries.start [P.IsPrime] (hx : seenAt l P) (hi : Ideal.ofList l = I) :
    Carries (fun V w => MainBranch l w V) I P := by
  subst I
  intro V hv
  obtain ⟨hm,hl⟩ := branch_mem.mp hv
  obtain ⟨z,x,hc,hx⟩ := hx
  exact ⟨⟨z,x,hc,hl.trans hx⟩,hm,(cycles hm).le⟩

lemma Carries.down [P.IsPrime] [W.IsPrime] (hc : Carries p I P) (hl : W ≤ P) : Carries p I W := by
  intro V hv
  obtain ⟨hm,hl'⟩ := branch_mem.mp hv
  exact hc _ (branch_mem.mpr ⟨hm,hl'.trans hl⟩)

end Ladder
end Rect

end
end Koala7054

end RectTreeCost7054

section RectNewbranch7054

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
local instance stemNewbranch : CommRing Poly5 := inferInstance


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

lemma seenAt.prefix (h : seenAt (l++[a]) P) : seenAt l P := by
  obtain ⟨z,x,⟨t,ht,hc⟩,hp⟩ := h
  exact ⟨z,x,⟨[a]++t,by simpa only [List.append_assoc] using ht,
    by simpa only [List.append_assoc] using hc⟩,hp⟩

lemma cap_dim (h : CapAt I P n) (hb : Rect.below I n)
    (hp : I.IsMinimalPrime W) (hl : W ≤ P) : d5 W = n :=
  le_antisymm (h W hp.isPrime hp.le hl) (hb W hp)

lemma CapAt.restrict (h : CapAt I P n) (hl : W ≤ P) : CapAt I W n :=
  fun V hv he hx => h V hv he (hx.trans hl)

lemma CapAt.routed (h : CapAt (Ideal.ofList l) P (n+1)) (hb : Rect.below (Ideal.ofList l) (n+1))
    (hp : P.IsPrime) (hd : d5 P = n) (hl : Ideal.ofList l ≤ P) (hseen : seenAt l P)
    (hr : ∀ V ∈ branches (Ideal.ofList l) P, g₀ V ∉ V ∧ g₀ V ∈ P) : Routed l g₀ P := by
  refine ⟨hseen,hl,hp,?_⟩
  intro V hv
  obtain ⟨hm,he⟩ := branch_mem.mp hv
  obtain ⟨h1,h2⟩ := hr _ hv
  exact ⟨h1,min_cut hm.isPrime hp he ((cap_dim h hb hm he).trans (by rw [hd])) h1 h2⟩

lemma Carries.after (hh : Carries p (Ideal.ofList l) P) (hp : P.IsPrime)
    (hb : Rect.below (Ideal.ofList l) (n+1)) (h1 : CapAt (Ideal.ofList l) P (n+1))
    (h2 : CapAt (Ideal.ofList l ⊔ Ideal.span {a}) P n)
    (ht : Tight T U a) (hu : ∀ V ∈ branches (Ideal.ofList l) P, V ∈ T ∧ g₀ V ∈ U ∧ g₀ V ∉ V)
    (hx : seenAt (l++[a]) P)
    (hw : ∀ W ∈ branches (Ideal.ofList l ⊔ Ideal.span {a}) P, W ∈ T ∧
      ∀ V ∈ branches (Ideal.ofList l) W, g₀ V ∈ W) :
    Carries (debit p g₀) (Ideal.ofList l ⊔ Ideal.span {a}) P := by
  intro W hW
  obtain ⟨hm,hl⟩ := branch_mem.mp hW
  have := hm.isPrime
  have hd := cap_dim h2 (hb.adjoin a) hm hl
  have hæ : a ∈ W := hm.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
  have hs : seenAt (l++[a]) W := by
    obtain ⟨z,x,hc,hx⟩ := hx
    exact ⟨z,x,hc,hl.trans hx⟩
  have huv (V) (hv : V ∈ branches (Ideal.ofList l) W) : V ∈ T ∧ g₀ V ∈ U ∧ g₀ V ∉ V := by
    obtain ⟨hv,hv'⟩ := branch_mem.mp hv
    exact hu _ (branch_mem.mpr ⟨hv,hv'.trans hl⟩)
  have hr := CapAt.routed (g₀:=g₀) (CapAt.restrict h1 hl) hb hm.isPrime hd
    (le_sup_left.trans hm.le) (seenAt.prefix hs)
    (fun V hv => ⟨(huv V hv).2.2,(hw W hW).2 _ hv⟩)
  exact (hh.down hl).compare hr ht (hw W hW).1 hæ (CapAt.restrict h1 hl)
    (CapAt.restrict h2 hl) hd (fun V hv => ⟨(huv V hv).1,(huv V hv).2.1⟩) hs (cycles hm).le

end Ladder
end Rect

end
end Koala7054

end RectNewbranch7054

section RectDigits7054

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


variable {P : Ideal Jets5} {N k : ℕ} {j : Fin 5}

abbrev MonoRing := MvPolynomial (Fin 1) BaseField

def pairedEx (N k : ℕ) (i : Fin (N*k)) : ℕ :=
  let a : Fin N × Fin k := finProdFinEquiv.symm i
  a.1.val + N*a.2.val

lemma paired_inj : Function.Injective (pairedEx N k) := by
  intro a b h
  let e : Fin N × Fin k ≃ Fin (N*k) := finProdFinEquiv
  obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨l,v⟩,rfl⟩ := e.surjective b
  simp only [pairedEx,e,Equiv.symm_apply_apply] at h
  have h1 := congrArg (· % N) h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt l.isLt] at h1
  have hh : i = l := Fin.ext h1
  subst l
  have hu : u = v := Fin.ext (Nat.eq_of_mul_eq_mul_left (by have := i.isLt;omega)
    (Nat.add_left_cancel h))
  rw [hu]

lemma clear_pair (f : Fin (N*k) → MonoRing)
    (he : ∑ i, (MvPolynomial.X 1 : MvPolynomial (Fin 2) BaseField) ^ pairedEx N k i *
      rename (fun _ => (0:Fin 2)) (f i) = 0) (i : Fin (N*k)) : f i = 0 := by
  let e : MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Polynomial MonoRing :=
    aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.X]
  have h0 : e (MvPolynomial.X 1) = Polynomial.X := by simp [e]
  have hc : e.comp (rename (fun _ : Fin 1 => (0:Fin 2))) =
      (Polynomial.CAlgHom : MonoRing →ₐ[BaseField] Polynomial MonoRing) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    simp [e]
  have h1 (g : MonoRing) : e (rename (fun _ => (0:Fin 2)) g) = Polynomial.C g :=
    DFunLike.congr_fun hc g
  have hh := congrArg e he
  simp only [map_sum,map_zero,map_mul,map_pow,h0,h1] at hh
  have h2 := congrArg (fun g : Polynomial MonoRing => g.coeff (pairedEx N k i)) hh
  rw [Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at h2
  simpa only [mul_comm (Polynomial.X^_ : Polynomial MonoRing),
    Polynomial.coeff_C_mul_X_pow,paired_inj.eq_iff,sum_ite_eq,mem_univ,ite_true] using h2

end Ladder
end Rect

end
end Koala7054

end RectDigits7054

section RectPairSlot7054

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


variable {P : Ideal Jets5} {N k : ℕ} {j : Fin 5}

lemma sep_pairs (he : gen P 4 = gen P 3 ^ N)
    (hi : AlgebraicIndependent BaseField ![gen P j,gen P 3]) (k : ℕ) :
    Separate (⊥:Ideal MonoRing) P (rename (fun _ => j)) (lines 3 4 N k) := by
  intro f hf i
  apply (Ideal.mem_bot : f i ∈ (⊥:Ideal MonoRing) ↔ _).mpr
  apply clear_pair f _ i
  apply algebraicIndependent_iff.mp hi
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  rw [map_sum] at hz ⊢
  refine Eq.trans (sum_congr rfl (fun a _ => ?_)) hz
  rw [map_mul,map_pow,aeval_X,map_mul,eval_gen P (fun _ => j),aeval_rename]
  rw [show ![gen P j,gen P 3] ∘ (fun _ : Fin 1 => (0:Fin 2)) = gen P ∘ (fun _ => j) from rfl]
  congr 1
  let b := (finProdFinEquiv.symm a : Fin N × Fin k)
  change gen P 3 ^ (b.1.val + N*b.2.val) =
    Ideal.Quotient.mk P ((MvPolynomial.X 3)^b.1.val * (MvPolynomial.X 4)^b.2.val)
  rw [pow_add,pow_mul,map_mul,map_pow,map_pow]
  exact congrArg (fun z => gen P 3 ^ b.1.val * z ^ b.2.val) he.symm

lemma pair_slot (hp : P.IsPrime) (hd : (affineHilbertPolynomial P).natDegree = 2)
    (he : gen P 4 = gen P 3 ^ N) (hn : 1 < N) (ht : Transcendental BaseField (gen P 3)) :
    ∃ j : Fin 5, j.val < 3 ∧ ∀ k,
      Separate (⊥:Ideal MonoRing) P (rename (fun _ => j)) (lines 3 4 N k) := by
  obtain ⟨j,hj,hi⟩ := pair_gen hp (by omega) ht
  have h4 : j ≠ 4 := by
    rintro rfl
    let e : MvPolynomial (Fin 2) BaseField := MvPolynomial.X 0 - MvPolynomial.X 1 ^ N
    have hz : e = 0 := algebraicIndependent_iff.mp hi e (by simp [e,he])
    have hh := congrArg (eval ![(1:BaseField),0]) hz
    simp [e,zero_pow (show N ≠ 0 by omega)] at hh
  exact ⟨j,by omega,sep_pairs he hi⟩

end Ladder
end Rect

end
end Koala7054

end RectPairSlot7054

section RectPairRank7054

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


variable {P : Ideal Jets5} {N k : ℕ} {j : Fin 5}

lemma singleton_fit {n : ℕ} (hj : j.val < 3)
    {f : MonoRing} (hf : f.totalDegree ≤ n) :
    rename (fun _ : Fin 1 => j) f ∈
      restrictSupport BaseField (n • slab J0Class4 0) := by
  rw [mem_restrictSupport_iff,support_rename_of_injective
    (show Function.Injective (fun _ : Fin 1 => j) from fun _ _ _ => Subsingleton.elim _ _)]
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  have h0 : 0 ∈ slab J0Class4 0 := ⟨_,zero_mem_support4Cap5 _,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
  refine Set.nsmul_subset_nsmul_right h0 ((le_totalDegree hx).trans hf) ?_
  change (∑ i ∈ x.support, Finsupp.single j (x i)) ∈ (∑ i ∈ x.support, x i) • slab J0Class4 0
  rw [←Finset.sum_nsmul_assoc]
  apply Set.finsetSum_mem_finsetSum
  intro i _
  simpa [←Finsupp.single_smul] using Set.nsmul_mem_nsmul (n:=x i) (spatial_unit j hj)

lemma pair_span {n : ℕ} {U : Set Exponent} [Finite U]
    (hj : j.val < 3) (h : Separate (⊥:Ideal MonoRing) (liftIdeal W) (rename (fun _ => j)) (lines 3 4 N (m+1)))
    (hh : ∀ i : Fin N, MvPolynomial.X 3 ^ i.val ∈ restrictSupport BaseField U) :
    N * (m+1) * affineHilbertFunction (⊥:Ideal MonoRing) n ≤
      rankQ (U + (m • segment 4 + n • slab J0Class4 0)) (geo W) := by
  rw [←add_assoc]
  have fm : Finite ↥(m • segment 4) := by
    clear h
    induction m with
    | zero => rw [zero_smul];infer_instance
    | succ m ih =>
      have hf : (segment 4).Finite := by unfold segment;exact (Set.finite_singleton _).insert _
      rw [succ_nsmul]
      exact ((Set.toFinite _).add hf).to_subtype
  have fn : Finite ↥(n • slab J0Class4 0) := by
    rw [slab,zero_smul,add_zero,support4Cap5_nsmul chamber4_J0]
    infer_instance
  have : Finite ↥(U + m • segment 4 + n • slab J0Class4 0) :=
    (((Set.toFinite _).add (Set.toFinite _)).add (Set.toFinite _)).to_subtype
  rw [rank_spread]
  have hs (i : Fin (N*(m+1))) : lines 3 4 N (m+1) i ∈ restrictSupport BaseField (U + m • segment 4) := by
    let a : Fin N × Fin (m+1) := finProdFinEquiv.symm i
    exact spread_product (hh a.1) (pow_fit 4 (Nat.le_of_lt_succ a.2.isLt))
  apply h.lower hs
  exact fun _ hf => singleton_fit hj hf

end Ladder
end Rect

end
end Koala7054

end RectPairRank7054
