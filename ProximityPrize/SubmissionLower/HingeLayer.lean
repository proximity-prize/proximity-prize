import ProximityPrize.SubmissionLower.HingeEdges
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Aster71.Hinge
open Finset
variable {a m C R E d f B J i j t b : ℕ}

def budget (E f : ℕ) := f+min E f

theorem active_eq (i b C R E f : ℕ) :
    active C R E f (budget E f) b i =
      Tickets.pairedGain i b (C-f) (R+2*f-b) E f := by
  have he : min E (budget E f/2) = min E f := by
    unfold budget;omega
  unfold active
  dsimp only
  rw [he]
  unfold budget Tickets.pairedGain Tickets.gain Tickets.limit
  dsimp only
  simp only [Nat.add_assoc]

theorem bump (hf : f<C) :
    slice a m (C-1) (R+2) E d f (budget E f) =
      slice a m C R E d (f+1) (budget E f) := by
  have e : R+2+2*f=R+2*(f+1) := by omega
  have g : C-1-f=C-(f+1) := by omega
  simp only [slice,active,e,g]

def before (a m P C R J : ℕ) :=
  ∑ j ∈ range J, saving a m P C R (j+1)

theorem bump_total (hC : 2≤C) (hr : R≤E) (he : E≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m)
    (hf : f<C) :
    slice a m (C-1) (R+2) E d f (budget E f) + before a m (C+d) C R (budget E f) =
    slice a m C R E d (f+1) (budget E (f+1)) + before a m (C+d) C R (budget E (f+1)) := by
  rw [bump hf]
  have hj : ∀ j, budget E f≤j → j<budget E (f+1) →
      slice a m C R E d (f+1) j =
      slice a m C R E d (f+1) (j+1) + saving a m (C+d) C R (j+1) := by
    intro j hl hu
    have phase : Phase C R E (f+1) (j+1) := by
      unfold budget at hl hu
      exact ⟨hr,he,by omega,by omega,by omega,by omega⟩
    have hg := slice_fee phase hC ha hm
    rw [Nat.add_sub_cancel] at hg
    exact hg
  have hx := hj _ le_rfl (by unfold budget;omega)
  have hp : ∀ j, before a m (C+d) C R (j+1) =
      before a m (C+d) C R j + saving a m (C+d) C R (j+1) := fun j => sum_range_succ _ _
  have h₀ : budget E (f+1)=budget E f+1 ∨ budget E (f+1)=budget E f+2 := by
    unfold budget;omega
  rcases h₀ with h | h
  · rw [h,hp,hx];omega
  · have hy := hj (budget E f+1) (by omega) (by omega)
    rw [h,show budget E f+2=budget E f+1+1 by rfl,hp,hp,hx,hy];omega

def total (a m C R E d : ℕ) :=
  ∑ f ∈ range (C+1), slice a m C R E d f (budget E f)

theorem total_step (hC : 2≤C) (hr : R≤E) (he : E≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    total a m C R E d + before a m (C+d) C R (budget E C) =
      total a m (C-1) (R+2) E d + slice a m C R E d 0 0 := by
  let G := fun j => before a m (C+d) C R (budget E j)
  let B := fun j => slice a m (C-1) (R+2) E d j (budget E j)
  let F := fun j => slice a m C R E d j (budget E j)
  have aux : ∀ n≤C, (∑ i ∈ range n, F (i+1)) + G n = ∑ i ∈ range n, B i := by
    intro n
    induction n with
    | zero => intro _;simp [G,budget,before]
    | succ n ih =>
      intro hn
      have hi : B n + G n = F (n+1) + G (n+1) := bump_total hC hr he ha hm hn
      specialize ih (by omega)
      rw [sum_range_succ,sum_range_succ]
      omega
  have h := aux C le_rfl
  have h0 : budget E 0=0 := by simp [budget]
  unfold total
  rw [sum_range_succ',show C-1+1=C by omega,h0]
  change (∑ i ∈ range C,F (i+1)) + _ + G C = (∑ i ∈ range C,B i) + _
  omega

theorem before_formula (hr : R ≤ E) (he : E ≤ C) (a m P : ℕ) :
    before a m P C R (budget E C) =
      ∑ t ∈ range (R+1), ∑ x ∈ range (C+R-t), payout a m P R (x+1) t := by
  unfold before saving
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro t ht
  rw [←sum_filter]
  have h : (range (budget E C)).filter (fun j => j+1+t ≤ C+R) = range (C+R-t) := by
    ext j
    simp only [mem_filter,mem_range,budget]
    omega
  rw [h]
end Aster71.Hinge
