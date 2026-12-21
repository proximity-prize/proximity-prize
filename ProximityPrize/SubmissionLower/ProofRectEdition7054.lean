import ProximityPrize.SubmissionLower.ProofRectFlatFare7054
import ProximityPrize.SubmissionLower.ProofRectPairDegree7054
import ProximityPrize.SubmissionLower.ProofRectLine7054
import ProximityPrize.SubmissionLower.ProofRectEarlier7054

set_option autoImplicit false
set_option Elab.async false

section RectEdition7054

set_option maxHeartbeats 573000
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
local instance stemEdition : CommRing Poly5 := inferInstance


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


structure Tables where
  B : Bills
  thin : Ledger
  endFee : Ledger
  last : Bounds

def Tables.total (T₀ : Tables) := T₀.B.total + (T₀.thin.total + (T₀.endFee.total + area T₀.last))

variable {T₀ : Tables}

structure Edition (R₀ : Ramp) (M : P1.ModelAt 35387 u del) (T₀ : Tables) where
  first : Catalog R₀ M T₀.B
  thin : fourRows R₀ T₀.thin.D
  d : ℕ
  lim : Ceiling T₀.thin.D M d
  low : T₀.thin.w = 1
  one : T₀.thin.rate = 1
  endFee : QuayFee R₀ M T₀.endFee
  share : 1 ≤ tariff T₀.B.surface * T₀.endFee.w
  last : ∀ i, rows R₀ T₀.last i

def invoice (π : Pilot R₀ n) (m : ℕ) (T₀ : Tables) (A : Finset K)
    (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ) (γ : K) :=
  let η := linkAt R₀ m M F
  batch π m T₀.B A η γ ∨ ticket (walk4 π) {4} T₀.thin A η γ ∨
    ticket (walk4 π) {4} T₀.endFee A η γ ∨ Pass (mark M F γ) (walk4 π ++ [π.move]) ⊥

lemma Edition.cost (h : Edition R₀ M T₀) (hA : A ⊆ Γ) :
    Costs A (invoice π m T₀ A M F) T₀.total :=
  (h.first.cost).add (((h.thin.fund π).ticket_cost).add
    (((h.endFee.first.fund π).ticket_cost).add (fun _ hΔ he =>
      (fiveFunds (fun i => (h.last i).move π)).points rfl (hΔ.trans hA) he)))

lemma Edition.curve (h : Edition R₀ M T₀) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hA : A ⊆ Γ) (hw : Quay π m W) (hl : W ≤ mark M F γ)
    (ht : Many R₀ m M F A W → (∃ x y, Axes (liftIdeal W) x y) → T₀.endFee.w ≤ times4 π W) :
    invoice π m T₀ A M F γ := by
  have he : linkAt R₀ m M F W γ := ⟨hl,fun hd => absurd hd (by rw [hw.dim];decide)⟩
  by_cases ha : Many R₀ m M F A W ∧ (∃ x y, Axes (liftIdeal W) x y)
  · have H := ht ha.1 ha.2
    by_cases hg : graph parameter ∈ W
    · refine .inr (.inr (.inl (ticket.get hw.pass he hw.limit H ?_)))
      intro E hE ho
      exact h.endFee.bill hm rule (hE.trans hA) hw H hg ⟨_,_,hl⟩ (fun _ hu => (ho _ hu).1)
    exact .inl (.inr (.inr (.inr (jointBill.curve hw he H h.share hA h.first.active.1 hg))))
  refine .inr (.inl (ticket.get hw.pass he hw.limit (by rw [h.low];exact hw.one) ?_))
  intro E hE ho
  rw [h.one,one_mul]
  refine h.lim.pass hm hw.prime hw.limit hw.dim (by simpa using hw.scaled h.thin hw.one)
    (hE.trans hA) (fun _ hu => (ho _ hu).1) ?_
  exact fun hc hx => ha ⟨hc.trans_le (card_le_card (fun γ hγ =>
    mem_filter.mpr ⟨hE hγ,ho γ hγ⟩)),hx⟩

end Ladder
end Rect

end
end Koala7054

end RectEdition7054

section RectAggregate7054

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
local instance stemAggregate : CommRing Poly5 := inferInstance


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


variable {T₀ : Tables}


structure CountsAt (π : Pilot R₀ n) (m : ℕ) (T₀ : Tables) (A : Finset K)
    (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ) (γ : K) : Prop where
  safe : Harbor π m (mark M F γ)
  surface : ∀ W, Port π m W → W ≤ mark M F γ → Many R₀ m M F A W → strongAt T₀.B π W
  curve : ∀ W, Quay π m W → W ≤ mark M F γ → Many R₀ m M F A W →
    (∃ x y, Axes (liftIdeal W) x y) → T₀.endFee.w ≤ times4 π W

theorem Edition.charge (h : Edition R₀ M T₀) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hA : A ⊆ Γ) (hs : Δ ⊆ A)
    (ht : ∀ γ ∈ Δ, CountsAt π m T₀ A M F γ) : (Δ.card:ℚ) ≤ T₀.total := by
  apply h.cost (π:=π) (m:=m) (F:=F) hA Δ hs
  intro γ hγ
  have hr := ht _ hγ
  rcases hr.safe.cases with ⟨W,hw,hq,hl⟩|⟨W,hw,hl⟩|⟨h₂,h₁⟩
  · exact .inl (h.first.enter rule hm hA hw ⟨hl,fun _ => hq⟩ (hr.surface _ hw hl))
  · exact h.curve rule hm hA hw hl (hr.curve _ hw hl)
  exact .inr (.inr (.inr (hr.safe.last h₂ h₁)))

lemma Many.some (h : Many R₀ m M F A W) (ha : A ⊆ Γ) :
    ∃ E ⊆ A, E ⊆ Γ ∧ 1 < E.card ∧ ∀ γ ∈ E, W ≤ mark M F γ :=
  ⟨_,filter_subset _ _,(filter_subset _ _).trans ha,h,fun γ hγ => (mem_filter.mp hγ).2.1⟩

lemma Many.varies (h : Many R₀ m M F A W) (ha : A ⊆ Γ) (hp : W.IsPrime) :
    Transcendental BaseField (gen (liftIdeal W) 0) := by
  obtain ⟨E,_,he,hc,hl⟩ := h.some ha
  exact y_varies hp hl hc he

end Ladder
end Rect

end
end Koala7054

end RectAggregate7054

section RectSubcost7054

set_option maxHeartbeats 552000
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
local instance stemSubcost : CommRing Poly5 := inferInstance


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


lemma March.at_one (h : March V P (l++[a])) (hw : W.IsPrime) (hl : W ≤ P)
    (hd : d5 W = d5 P+1) (he : V ⊔ Ideal.ofList l ≤ W) :
    March V W l ∧ cost W V l ≤ cost P V (l++[a]) := by
  have := h.stop
  have hb : W ∈ branches (V ⊔ Ideal.ofList l) P := by
    refine branch_mem.mpr ⟨⟨⟨hw,he⟩,?_⟩,hl⟩
    intro J hj hJ
    by_contra hn
    have := strict_dim hj.1 hw (lt_of_le_not_ge hJ hn)
    have := h.ceiling J hj.1 hj.2 (hJ.trans hl)
    omega
  obtain ⟨h1,h2⟩ := h.split hb
  refine ⟨h1,?_⟩
  rw [h.compute]
  exact (Nat.le_mul_of_pos_right _ (cycle_ge_one h2.single)).trans
    (single_le_sum (f:=fun W => cost W V l * cycleWeight (cut W a) P)
      (fun _ _ => Nat.zero_le _) hb)

lemma March.at_prefix (h : March V P (l++l')) (hw : W.IsPrime) (hl : W ≤ P)
    (hd : d5 W = d5 P + l'.length) (he : V ⊔ Ideal.ofList l ≤ W) :
    March V W l ∧ cost W V l ≤ cost P V (l++l') := by
  induction l' generalizing l W with
  | nil =>
    have heq : W = P := by
      refine le_antisymm hl ?_
      by_contra hn
      have := strict_dim hw h.stop (lt_of_le_not_ge hl hn)
      simp at hd
      omega
    subst W
    rw [List.append_nil] at h
    exact ⟨h,by simp⟩
  | cons a t ih =>
    have := h.stop
    have hb := h.through
    have hc := h.final
    rw [show l++a::t = (l++[a])++t by simp] at h hb hc
    rw [Ideal.ofList_append] at hb hc
    rw [←sup_assoc] at hc
    have hr := cap_unwind hc h.stop (le_sup_right.trans hb)
    have he' : V ⊔ Ideal.ofList (l++[a]) = cut (V ⊔ Ideal.ofList l) a := by
      rw [Ideal.ofList_append,Ideal.ofList_singleton,←sup_assoc]
    rw [he'] at hr
    rw [Ideal.ofList_append,Ideal.ofList_singleton] at hb
    have ha : a ∈ P := (Ideal.span_singleton_le_iff_mem _).mp
      (le_sup_right.trans (le_sup_left.trans hb))
    rw [List.length_cons,←Nat.add_assoc] at hd
    have hn : a ∉ W := fun hW => (by
      have := hr W hw (cut_le.mpr ⟨he,hW⟩) hl
      omega)
    obtain ⟨J,hj,hJ⟩ := Ideal.exists_minimalPrimes_le (show cut W a ≤ P from cut_le.mpr ⟨hl,ha⟩)
    have hd' := next_dim hw hn hj
    have hi : V ⊔ Ideal.ofList (l++[a]) ≤ J := by
      rw [he']
      exact (sup_le_sup_right he _).trans hj.le
    obtain ⟨h₁,h₂⟩ := ih h hj.isPrime hJ (by omega) hi
    obtain ⟨h₃,h₄⟩ := h₁.at_one hw (cut_le.mp hj.le).1 hd'.symm he
    exact ⟨h₃,h₄.trans (by simpa using h₂)⟩

end Ladder
end Rect

end
end Koala7054

end RectSubcost7054

section RectWarrant7054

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
local instance stemWarrant : CommRing Poly5 := inferInstance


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


structure Warrants (W : Ideal Poly5) (l : List Poly5) (w : ℕ) : Prop where
  path : March ⊥ W l
  paid : cost W ⊥ l ≤ w
  seen : BelowPoint W

lemma Warrants.length (h : Warrants W l w) (hp : W.IsPrime)
    (he : (j:ℕ∞) ≤ localLength (Ideal.ofList l) W hp) : j ≤ w := by
  refine le_trans ?_ ((h.path.pay h.seen).trans h.paid)
  apply ENat.natCast_le_natCast.mp
  rwa [cycles h.path.primary]

lemma Warrants.prefix (h : Warrants P (l++l') w) (hw : W.IsPrime) (hl : W ≤ P)
    (hd : d5 W = d5 P + l'.length) (he : Ideal.ofList l ≤ W) : Warrants W l w := by
  obtain ⟨h₁,h₂⟩ := h.path.at_prefix hw hl hd (sup_le bot_le he)
  obtain ⟨z,x,hx⟩ := h.seen
  exact ⟨h₁,h₂.trans h.paid,z,x,hl.trans hx⟩

lemma climb.chosen (h : climb π P levels) (hp : P.IsPrime)
    (hd : d5 P + levels.length = 5) (hb : BelowPoint P) :
    ∃ l, picked l (team π P levels) ∧ Warrants P l (visit P ((team π P levels).map Prod.fst) ⊥) := by
  have hr := h.route hp (show (⊥:Ideal Poly5).IsPrime by infer_instance) bot_le
    (ambient_dim.trans hd.symm)
  obtain ⟨l,hl,hm⟩ := uniform_choice (team.based π P levels) (T:={⊥}) (by simpa using hr)
  obtain ⟨he,hh⟩ := hm _ (mem_singleton_self _)
  exact ⟨l,hl,he,hh,hb⟩

lemma picked.split (h : picked l (team π P (j::levels))) :
    ∃ f t, l = f::t ∧ f ∈ R₀.floor j ∧ picked t (team π P levels) := by
  cases h with
  | cons hx ht => exact ⟨_,_,rfl,hx.1,ht⟩

lemma picked.none (h : picked l (team π P [])) : l = [] := by cases h; rfl

end Ladder
end Rect

end
end Koala7054

end RectWarrant7054

section RectRecord7054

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
local instance stemRecord : CommRing Poly5 := inferInstance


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


structure RecordAt (R₀ : Ramp) (W : Ideal Poly5) (i k : ℕ) (f r s : Poly5) : Prop where
  order : i ≤ k
  first : Peak R₀ 4 i W
  second : Peak R₀ 3 k W
  head : f ∈ R₀.floor 0
  mid : r ∈ R₀.floor i
  tail : s ∈ R₀.floor k

lemma Port.choose (h : Port π m W) (hp : BelowPoint W) :
    ∃ i k f r s, i ≤ n ∧ k ≤ m ∧ RecordAt R₀ W i k f r s ∧
      Warrants W [f,r,s] (times3 π W) := by
  obtain ⟨i,k,hi,hik,hk,h1,h2,hc⟩ := h.peaks
  obtain ⟨l,hl,hm⟩ := hc.chosen h.prime (by rw [h.dim];rfl) hp
  obtain ⟨f,t,rfl,hf,ht⟩ := hl.split
  obtain ⟨r,t',rfl,hr,ht'⟩ := ht.split
  obtain ⟨s,t'',rfl,hs,ht''⟩ := ht'.split
  obtain rfl := ht''.none
  exact ⟨i,k,f,r,s,hi,hk,⟨hik,h1,h2,hf,hr,hs⟩,hm⟩

lemma Quay.choose (h : Quay π m W) (hp : BelowPoint W) :
    ∃ i k f r s a, k ≤ n ∧ RecordAt R₀ W i k f r s ∧ a ∈ R₀.floor n ∧
      Warrants W [f,r,s,a] (times4 π W) := by
  obtain ⟨i,k,hik,hk,h1,h2,hc⟩ := h.peaks
  obtain ⟨l,hl,hm⟩ := hc.chosen h.prime (by rw [h.dim];rfl) hp
  obtain ⟨f,t,rfl,hf,ht⟩ := hl.split
  obtain ⟨r,t',rfl,hr,ht'⟩ := ht.split
  obtain ⟨s,t'',rfl,hs,ht''⟩ := ht'.split
  obtain ⟨a,t''',rfl,ha,ht'''⟩ := ht''.split
  obtain rfl := ht'''.none
  exact ⟨i,k,f,r,s,a,hk,⟨hik,h1,h2,hf,hr,hs⟩,ha,hm⟩

end Ladder
end Rect

end
end Koala7054

end RectRecord7054

section RectStairs7054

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
local instance stemStairs : CommRing Poly5 := inferInstance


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


variable {α β N e : ℕ} {x y q : Jets5} {t₀ : Fin 5}

def staircase (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ)
    (A : Finset K) (c : Class4) (b m : ℕ)
    (h : ¬baseOf (bank M F A c b m m) ⊥) : Ramp where
  floor := fun j => bank M F A c b (m-j) (m-j)
  rises := by
    intro i j hij f hf
    refine ⟨hf.1,?_⟩
    exact fun γ hγ _ hu _ hv => hf.2 _ hγ _ (by omega) _ (by omega)
  starts := h

def SquareSteps (R₀ : Ramp) (m : ℕ) :=
  ∀ {j k : ℕ} {V : Ideal Poly5} {f : Poly5}, j ≤ k → k ≤ m →
    baseOf (R₀.floor k) V → f ∈ R₀.floor j → orderAt V (k-j) (k-j) f

lemma staircase.square {c : Class4} (h : ¬baseOf (bank M F A c b m m) ⊥) :
    SquareSteps (staircase M F A c b m h) m := by
  intro i j V f hi hj hv hf
  exact (baseOf.contact (m':=m-j) (g':=m-j) (m:=m-i) (g:=m-i) (M:=M) (F:=F)
    (c:=c) (A:=A) (b:=b) hv hf (by omega) (by omega)).order

abbrev leadAt (W : Ideal Poly5) (n : ℕ) (f : Poly5) :=
  front (liftIdeal W) 1 1 n (pack BaseField f)

lemma SquareSteps.lead (h : SquareSteps R₀ m)
    (j : ℕ) (hjm : j ≤ m) (hb : baseOf (R₀.floor j) V) (hf : f ∈ R₀.floor k) :
    leadAt V (j+1-k) f := by
  by_cases hk : k ≤ j
  · exact front.rectangle (h hk hjm hb hf) (by omega) (by omega)
  exact fun a b ha => (by omega)

end Ladder
end Rect

end
end Koala7054

end RectStairs7054

section RectDualFee7054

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
local instance stemDualFee : CommRing Poly5 := inferInstance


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


variable {α β N e : ℕ} {x y q : Jets5} {t₀ : Fin 5}

lemma Warrants.pair (h : Warrants V [f,r] w)
    (hxy : Axes (liftIdeal V) x y) (hf : leadAt V j f) (hr : leadAt V k r)
    (hj : j ≤ 500) (hk : k ≤ 500) : j*k ≤ w := by
  apply h.length h.path.stop
  rw [pack_length _ h.path.stop,Ideal.ofList_cons,Ideal.ofList_singleton,
    liftIdeal,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]
  exact pair_front hxy hf hr hj hk

lemma Warrants.twin (h : Warrants W ([f,r]++l) w)
    (hp : V.IsPrime) (hl : V ≤ W) (hd : d5 V = d5 W + l.length)
    (hxy : Axes (liftIdeal V) x y) (hf : leadAt V j f) (hr : leadAt V k r)
    (hj : j ≤ 500) (hk : k ≤ 500) (hj' : 0 < j) (hk' : 0 < k) : j*k ≤ w := by
  apply (h.prefix hp hl hd _).pair hxy hf hr hj hk
  rw [Ideal.ofList_cons,Ideal.ofList_singleton,sup_le_iff,Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  exact ⟨mem_pack.mp (hf 0 0 hj'),mem_pack.mp (hr 0 0 hk')⟩

lemma Warrants.line (h : Warrants W l w) (hv : movingAt (liftIdeal W) 4)
    (hk : k < p7000) (hh : ∀ f ∈ l, orderAt W 0 k f) : k+1 ≤ w := by
  have hp := h.path.stop
  apply h.length hp
  rw [pack_length _ hp,Ideal.ofList,liftIdeal,Ideal.map_span]
  apply length_v _ hv _ hk
  rintro _ ⟨f,hf,rfl⟩
  exact hh _ hf

end Ladder
end Rect

end
end Koala7054

end RectDualFee7054

section RectWeigh7054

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
local instance stemWeigh : CommRing Poly5 := inferInstance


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


variable {α β N e : ℕ} {x y q : Jets5} {t₀ : Fin 5}

abbrev thickAt (W : Ideal Poly5) (t : Fin 5) (k n : ℕ) (f : Poly5) :=
  van t (liftIdeal W) 1 1 k n (pack BaseField f)

lemma Warrants.triad (h : Warrants W [f,r,s] w) (hxy : Axes (liftIdeal W) x y)
    (ha : Axis (liftIdeal W) t₀ q)
    (hn : N ≤ 100) (he : e ≤ α) (hab : α ≤ β) (hb : β < N)
    (hf : thickAt W t₀ (N-β+1) (N+e) f)
    (hr : thickAt W t₀ (N-β+1) (N-α) r)
    (hs : leadAt W (N-β) s)
    (hw : (N-β+1)*j ≤ (N+e)*(N-α)*(N-β)) : j ≤ w := by
  have hp := h.path.stop
  apply h.length hp
  rw [of_three,trio_span,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  exact gain_weight hxy ha hn he hab hb hf hr hs hw

lemma Warrants.quad (h : Warrants W [f,r,s,a] w) (hxy : Axes (liftIdeal W) x y)
    (hj : j < p7000) (hf : orderAt W j j f) (hr : orderAt W j j r)
    (hs : orderAt W j j s) (ha : orderAt W k k a)
    (sl : Slice j j k k b) : b ≤ w := by
  have hp := h.path.stop
  apply h.length hp
  rw [show [f,r,s,a] = [f,r,s]++[a] by rfl,Ideal.ofList_append,Ideal.ofList_singleton,of_three,trio_span]
  apply length_cut hp hxy hj hj _ ha sl
  intro x hx
  rcases hx with rfl|rfl|hh
  · exact hf
  · exact hr
  rw [Set.mem_singleton_iff.mp hh]
  exact hs

end Ladder
end Rect

end
end Koala7054

end RectWeigh7054
