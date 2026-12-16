import ProximityPrize.SubmissionLower.Taper
import ProximityPrize.SubmissionLower.CutCount
import Mathlib.Algebra.BigOperators.Fin

/-! Rank on a submodule of rows all divisible by A.
The projection throws away disjoint ranges of excluded exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TaperDebit
open Finset MvPolynomial
abbrev Exp4 := Fin 4 →₀ ℕ
def wt : Fin 4 → ℕ := ![0,1,1,1]
def limit (q : ℕ) : ℕ := if q < 27600 then 13920 else (1041100-26*q)/25
def bands : List ℕ := [31800,31200,30400,29600,28800]

def active (T delta y : ℕ) : Bool :=
  let K := limit T+1
  decide (y+delta ≤ T ∧ K ≤ y ∧ y ≤ 2*K ∧ (y-K)/2 ≤ 3800)

def charge (delta y : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | T::ts, U => (if active T delta y then (U-T)*columns (y-(limit T+1)) else 0)
      + charge delta y ts T

def excluded (delta y : ℕ) : List ℕ → ℕ → Finset Quad
  | [], _ => ∅
  | T::ts, U => (if active T delta y then removed T U (limit T+1) delta y else ∅)
      ∪ excluded delta y ts T

def ordered : List ℕ → ℕ → Bool
  | [], _ => true
  | T::ts, U => decide (T ≤ U) && ordered ts T

def rectangle (x y z : ℕ) : Finset Quad :=
  (range (min z (y / 3) + 1)).sigma fun d =>
    (range ((y - 3*d) / 2 + 1)).sigma fun c =>
      (range (y - 3*d - 2*c + 1)).sigma fun b =>
        range (max x y - d - c - b + 1)

theorem rect_mem (x y z a b c d : ℕ) :
    (⟨d,c,b,a⟩:Quad) ∈ rectangle x y z ↔
    a+b+c+d ≤ max x y ∧ b+2*c+3*d ≤ y ∧ d ≤ z := by
  simp only [rectangle,mem_sigma,mem_range]
  omega

theorem anti : Antitone limit := by
  intro a b hab
  unfold limit
  split <;> split <;> omega

theorem band_mem {ts : List ℕ} {U delta y d c b a : ℕ}
    (s : ordered ts U = true)
    (h : (⟨d,c,b,a⟩:Quad) ∈ excluded delta y ts U) :
    a+b+c+d+delta < U ∧ limit (a+b+c+d+delta) < b+c+d ∧
    b+2*c+3*d ≤ y ∧ d ≤ 3800 := by
  induction ts generalizing U with
  | nil => simp [excluded] at h
  | cons T ts ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at s
    rw [excluded,mem_union] at h
    rcases h with h|h
    · split at h
      · rename_i hh
        simp only [active,decide_eq_true_eq] at hh
        obtain ⟨lo,hi,hw,hj,ht⟩ := removed_mem hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 h
        exact ⟨hi,lt_of_le_of_lt (anti lo) hw,hj,ht⟩
      · simp at h
    · obtain ⟨hi,hb,hj,ht⟩ := ih s.2 h
      exact ⟨lt_of_lt_of_le hi s.1,hb,hj,ht⟩

theorem band_card (delta y : ℕ) {ts : List ℕ} {U : ℕ}
    (s : ordered ts U = true) :
    (excluded delta y ts U).card = charge delta y ts U := by
  induction ts generalizing U with
  | nil => simp [excluded,charge]
  | cons T ts ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at s
    rw [excluded,charge]
    by_cases h : active T delta y = true
    · rw [ite_eq_left h,ite_eq_left h,card_union_of_disjoint]
      · simp only [active,decide_eq_true_eq] at h
        rw [removed_card h.1 h.2.1 h.2.2.1,ih s.2]
      · apply disjoint_left.mpr
        rintro ⟨d,c,b,a⟩ ha hb
        simp only [active,decide_eq_true_eq] at h
        have h1 := (removed_mem h.1 h.2.1 h.2.2.1 h.2.2.2 ha).1
        exact (band_mem s.2 hb).1.not_ge h1
    · simp [h,ih s.2]

noncomputable def monomialIndex (v : Quad) : Exp4 :=
  Finsupp.equivFunOnFinite.symm ![v.2.2.2,v.2.2.1,v.2.1,v.1]

theorem grade (m : Exp4) : m.degree = m 0 + m 1 + m 2 + m 3 := by
  change (m.sum fun _ a => a) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four]

theorem index (m : Exp4) : Finsupp.weight wt m = m 1 + m 2 + m 3 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four]
  simp [wt]

theorem rank {F : Type*} [Field F] (V : Submodule F (MvPolynomial (Fin 4) F))
    (A : MvPolynomial (Fin 4) F) (ha : A ≠ 0) {delta y : ℕ}
    (hd : delta ≤ A.totalDegree)
    (taper : ∀ Q ∈ V, ∀ e ∈ (A*Q).support, e 1+e 2+e 3 ≤ limit e.degree)
    (fit : ∀ Q ∈ V, ∀ e ∈ Q.support,
      e.degree + delta ≤ 32160 ∧ e 1 + 2*e 2 + 3*e 3 ≤ y ∧ e 3 ≤ 3800) :
    Module.finrank F V ≤
      (rectangle (32160-delta) y 3800).card - charge delta y bands 32161 := by
  let U := rectangle (32160-delta) y 3800
  let E := excluded delta y bands 32161
  have hs : ordered bands 32161 = true := by decide
  have hE : E ⊆ U := by
    rintro ⟨d,c,b,a⟩ h
    obtain ⟨h1,_,h2,h3⟩ := band_mem hs h
    exact (rect_mem _ _ _ _ _ _ _).mpr ⟨by omega,h2,h3⟩
  have h := TaperProjection.dimension wt limit A V ((U \ E).image monomialIndex) ha
    (fun Q hQ e he => by rw [index]; exact taper Q hQ e he)
  refine (h ?_).trans (card_image_le.trans ?_)
  · intro Q hQ e he hw
    rw [index,grade] at hw
    obtain ⟨h1,h2,h3⟩ := fit Q hQ e he
    rw [grade] at h1
    refine mem_image.mpr ⟨⟨e 3,e 2,e 1,e 0⟩,mem_sdiff.mpr ⟨?_,?_⟩,?_⟩
    · exact (rect_mem _ _ _ _ _ _ _).mpr ⟨by omega,h2,h3⟩
    · intro bad
      have hh := (band_mem hs bad).2.1
      exact hh.not_ge (hw.trans (anti (by omega)))
    · ext i
      have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases hi with rfl|rfl|rfl|rfl <;> rfl
  · rw [card_sdiff_of_subset hE]
    exact le_of_eq (congrArg (fun n => U.card - n) (band_card delta y hs))

end TaperDebit
