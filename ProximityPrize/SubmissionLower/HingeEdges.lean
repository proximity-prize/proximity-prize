import ProximityPrize.SubmissionLower.HingeFrame

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace Aster71.Hinge
open Finset
variable {a m C R E d f B J i j t b : ℕ}

def slice (a m C R E d f J : ℕ) :=
  ∑ b ∈ range (R+2*f+1), ∑ i ∈ range (a-b-(C-f)-d+1), (m-i-active C R E f J b i)

abbrev Point := Σ (_ : ℕ), Σ (_ : ℕ), ℕ

def stepsAt (a m C R E d f J : ℕ) : Finset Point :=
  (range (R+2*f+1)).sigma fun b => (range (a-b-(C-f)-d+1)).sigma fun i =>
    Ioc (active C R E f (J-1) b i) (min (active C R E f J b i) (m-i))

theorem in_steps :
    (⟨b,i,j⟩ : Point) ∈ stepsAt a m C R E d f J ↔
    b ≤ R+2*f ∧ i ≤ a-b-(C-f)-d ∧
      (Seat C R E f J i b j ∧ ¬ Seat C R E f (J-1) i b j) ∧ j ≤ m-i := by
  simp only [stepsAt,mem_sigma,mem_range,Nat.lt_succ_iff,mem_Ioc,Nat.le_min,seats,
    show active C R E f (J-1) b i < j ↔ ¬ Seat C R E f (J-1) i b j from
      lt_iff_not_ge.trans (not_congr seats)]
  tauto

theorem slice_step (a m C R E d f J : ℕ) :
    slice a m C R E d f (J-1) =
      slice a m C R E d f J + (stepsAt a m C R E d f J).card := by
  simp only [slice,stepsAt,card_sigma,Nat.card_Ioc,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  have ht : active C R E f (J-1) b i ≤ active C R E f J b i :=
    seats.mpr (Seat.raise (seats.mp le_rfl))
  omega

def rowTop (a m C R d f J t : ℕ) :=
  min (m-(f+J+t)) (a-brim R f J t-(C-f)-d)

def stair (B s n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (B+1)).sigma fun b => Icc s (if b=B then n else s)

theorem stair_card (B s n : ℕ) : (stair B s n).card = B+(n+1-s) := by
  rw [stair,card_sigma,sum_range_succ]
  simp only [Nat.card_Icc,ite_true]
  have h : (∑ b ∈ range B, ((if b=B then n else s)+1-s)) = B := by
    rw [sum_congr rfl (g:=fun _ => 1) (by
      intro b hb
      rw [if_neg (mem_range.mp hb).ne];omega)]
    simp
  rw [h]

def wedge (a m C R d f J : ℕ) : Finset Point :=
  ((range (R+1)).filter (fun t => J+t≤C+R)).sigma fun t =>
    stair (brim R f J t) (f+t) (rowTop a m C R d f J t)

theorem in_wedge (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    (⟨t,b,i⟩ : Point) ∈ wedge a m C R d f J ↔
      t≤R ∧ J+t≤C+R ∧ b ≤ brim R f J t ∧ f+t ≤ i ∧
      (b = brim R f J t ∨ i=f+t) ∧ i ≤ a-b-(C-f)-d ∧ i+(f+J+t)≤m := by
  simp only [wedge,stair,mem_sigma,mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc,rowTop]
  by_cases ht : t≤R
  · by_cases hz : J+t≤C+R
    · have hx := h.count hC ht hz
      generalize brim R f J t = B at *
      split <;> omega
    · simp [hz]
  · simp [ht]

def toPoint (f J : ℕ) : Point → Point
  | ⟨t,b,i⟩ => ⟨b,i,f+J+t⟩

def fromPoint (f J : ℕ) : Point → Point
  | ⟨b,i,j⟩ => ⟨j-(f+J),b,i⟩

theorem steps_wedge (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    (stepsAt a m C R E d f J).card = (wedge a m C R d f J).card := by
  symm
  refine card_nbij' (toPoint f J) (fromPoint f J) ?_ ?_ ?_ ?_
  · rintro ⟨t,b,i⟩ hx
    obtain ⟨ht,hz,hb,hi,he,h₁,h₂⟩ := (in_wedge h hC ha hm).mp hx
    have hb' := hb.trans (h.width ht).1
    exact in_steps.mpr ⟨hb',h₁,(edge h hb').mpr ⟨t,rfl,ht,hz,hi,hb,he⟩,by omega⟩
  · rintro ⟨b,i,j⟩ hx
    obtain ⟨hb,hi,hx,hj⟩ := in_steps.mp hx
    obtain ⟨t,rfl,ht,hz,hr,hu,he⟩ := (edge h hb).mp hx
    simp only [fromPoint,Nat.add_sub_cancel_left]
    have hpos := h.pos
    exact (in_wedge h hC ha hm).mpr ⟨ht,hz,hu,hr,he,hi,by omega⟩
  · rintro ⟨t,b,i⟩ _
    simp only [fromPoint,toPoint,Nat.add_sub_cancel_left]
  · rintro ⟨b,i,j⟩ hx
    obtain ⟨hb,_,hx,_⟩ := in_steps.mp hx
    obtain ⟨t,rfl,_⟩ := (edge h hb).mp hx
    simp only [fromPoint,toPoint,Nat.add_sub_cancel_left]

def payout (a m P R J t : ℕ) :=
  min (a+1-P-t) (min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t)))

def saving (a m P C R J : ℕ) :=
  ∑ t ∈ (range (R+1)).filter (fun t => J+t≤C+R), payout a m P R J t

theorem slice_fee (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    slice a m C R E d f (J-1) =
      slice a m C R E d f J + saving a m (C+d) C R J := by
  rw [slice_step,steps_wedge h hC ha hm,wedge,card_sigma,saving]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hr,hz⟩ := mem_filter.mp ht
  rw [stair_card]
  exact cap_tally h (Nat.le_of_lt_succ (mem_range.mp hr)) hz ha hm hC

end Aster71.Hinge
