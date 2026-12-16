import ProximityPrize.SubmissionLower.DuoCuts

/- Disjoint taper bands after cancelling a forced polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Duo
open Finset TaperDebit MvPolynomial

def spans : List ℕ := [31696,30672,29648,28624,27600]

def includeBand (T delta y z u v : ℕ) : Bool :=
  let K := limit T+1
  decide (y+delta ≤ T ∧ K ≤ y ∧ y ≤ 2*K ∧ y-K ≤ min (2*z+1) (min u v))

def debit (delta y z u v : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | T::ts, U => (if includeBand T delta y z u v then (U-T)*columns (y-(limit T+1)) else 0)
      + debit delta y z u v ts T

def bandsOut (delta y z u v : ℕ) : List ℕ → ℕ → Finset Quad
  | [], _ => ∅
  | T::ts, U => (if includeBand T delta y z u v then removed T U (limit T+1) delta y else ∅)
      ∪ bandsOut delta y z u v ts T

theorem out_mem {ts : List ℕ} {U delta y z u v f c b a : ℕ}
    (s : ordered ts U = true)
    (h : (⟨f,c,b,a⟩:Quad) ∈ bandsOut delta y z u v ts U) :
    a+b+c+f+delta < U ∧ limit (a+b+c+f+delta) < b+c+f ∧
    b+2*c+3*f ≤ y ∧ f ≤ z ∧ c+f ≤ u ∧ c+2*f ≤ v := by
  induction ts generalizing U with
  | nil => simp [bandsOut] at h
  | cons T ts ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at s
    rw [bandsOut,mem_union] at h
    rcases h with h|h
    · split at h
      · rename_i hh
        simp only [includeBand,decide_eq_true_eq] at hh
        have ht : (y-(limit T+1))/2 ≤ z := by omega
        obtain ⟨lo,hi,hw,hj,hf⟩ := removed_mem hh.1 hh.2.1 hh.2.2.1 ht h
        exact ⟨hi,lt_of_le_of_lt (anti lo) hw,hj,hf,by omega,by omega⟩
      · simp at h
    · have hp := ih s.2 h
      exact ⟨lt_of_lt_of_le hp.1 s.1,hp.2⟩

theorem out_card (delta y z u v : ℕ) {ts : List ℕ} {U : ℕ}
    (s : ordered ts U = true) :
    (bandsOut delta y z u v ts U).card = debit delta y z u v ts U := by
  induction ts generalizing U with
  | nil => simp [bandsOut,debit]
  | cons T ts ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at s
    rw [bandsOut,debit]
    by_cases h : includeBand T delta y z u v = true
    · rw [ite_eq_left h,ite_eq_left h,card_union_of_disjoint]
      · simp only [includeBand,decide_eq_true_eq] at h
        rw [removed_card h.1 h.2.1 h.2.2.1,ih s.2]
      · apply disjoint_left.mpr
        rintro ⟨f,c,b,a⟩ ha hb
        simp only [includeBand,decide_eq_true_eq] at h
        have ht : (y-(limit T+1))/2 ≤ z := by omega
        have h1 := (removed_mem h.1 h.2.1 h.2.2.1 ht ha).1
        exact (out_mem s.2 hb).1.not_ge h1
    · simp [h,ih s.2]

theorem projected_rank {F : Type*} [Field F] (V : Submodule F (MvPolynomial (Fin 4) F))
    (A : MvPolynomial (Fin 4) F) (ha : A ≠ 0) {delta y z u v : ℕ}
    (hd : delta ≤ A.totalDegree) (h : y ≤ u+v+1)
    (taper : ∀ Q ∈ V, ∀ e ∈ (A*Q).support, e 1+e 2+e 3 ≤ limit e.degree)
    (fit : ∀ Q ∈ V, ∀ e ∈ Q.support,
      e.degree + delta ≤ 32160 ∧ e 1 + 2*e 2 + 3*e 3 ≤ y ∧ e 3 ≤ z ∧
      e 2+e 3 ≤ u ∧ e 2+2*e 3 ≤ v) :
    Module.finrank F V ≤ (rectangle (32160-delta) y z).card -
      one (32160-delta) y z u - two (32160-delta) y z v - debit delta y z u v spans 32161 := by
  let T := clipped (32160-delta) y z u v
  let E := bandsOut delta y z u v spans 32161
  have hs : ordered spans 32161 = true := by decide
  have hE : E ⊆ T := by
    rintro ⟨f,c,b,a⟩ hp
    obtain ⟨h1,_,h2⟩ := out_mem hs hp
    exact clipped_mem ⟨by omega,h2⟩
  have hp := TaperProjection.dimension wt limit A V ((T \ E).image monomialIndex) ha
    (fun Q hQ e he => by rw [index]; exact taper Q hQ e he)
  refine (hp ?_).trans (card_image_le.trans ?_)
  · intro Q hQ e he hw
    rw [index,grade] at hw
    obtain ⟨h1,h2⟩ := fit Q hQ e he
    rw [grade] at h1
    refine mem_image.mpr ⟨⟨e 3,e 2,e 1,e 0⟩,mem_sdiff.mpr ⟨?_,?_⟩,?_⟩
    · exact clipped_mem ⟨by omega,h2⟩
    · intro bad
      have hh := (out_mem hs bad).2.1
      exact hh.not_ge (hw.trans (anti (by omega)))
    · ext i
      have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases hi with rfl|rfl|rfl|rfl <;> rfl
  · rw [card_sdiff_of_subset hE,← clipped_card h]
    exact le_of_eq (congrArg (fun n => T.card - n) (out_card delta y z u v hs))

end Duo
