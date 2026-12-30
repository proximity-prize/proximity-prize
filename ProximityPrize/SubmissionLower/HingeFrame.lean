import ProximityPrize.SubmissionLower.Arc009
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Aster71.Tickets
variable {a b c s e f k : ℕ}

/-- The extra cap is on the sum of the two highest jet exponents.
Only a double or a triple can require one unit of this cap. -/
def pairedGain (a b c s e f : ℕ) :=
  let r := min e f
  min (gain a b c s r)
    (min (min (a+f+r) (s+f+r)) ((2*s+b+f+r)/2))

theorem paired_slots (h : Fits a b c s (min e f) k)
    (hA : k ≤ a+f+min e f) (hS : k ≤ s+f+min e f)
    (hB : 2*k ≤ 2*s+b+f+min e f) :
    ∃ j n l u, j ≤ e ∧ j+n ≤ f ∧ Reserve a b c s k j n l u := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  let j := min (min e f) (k/3)
  have hj : j ≤ e := by unfold j; omega
  have hf : j ≤ f := by unfold j; omega
  have hg : 3*j ≤ k := by unfold j; omega
  have ha : k ≤ 2*a+j := by unfold j; omega
  have hs : k ≤ 2*s+j := by unfold j; omega
  have hb : k ≤ s+b+j := by unfold j; omega
  have hc : 3*k ≤ 4*s+2*b+j := by unfold j; omega
  have hx : k ≤ a+f+j := by unfold j; omega
  have hy : k ≤ s+f+j := by unfold j; omega
  have hz : 2*k ≤ 2*s+b+f+j := by unfold j; omega
  let n := min ((k-3*j)/2) (f-j)
  let l := k-3*j-2*n
  let u := k-s
  refine ⟨j,n,l,u,hj,by unfold n; omega,?_⟩
  constructor <;> simp only [u,l,n] <;> omega

theorem paired_gain_ok (a b c s e f : ℕ) :
    ∃ j n l u, j ≤ e ∧ j+n ≤ f ∧ Reserve a b c s (pairedGain a b c s e f) j n l u := by
  apply paired_slots
  · have ho : pairedGain a b c s e f ≤ gain a b c s (min e f) := min_le_left ..
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := gain_fits a b c s (min e f)
    constructor <;> omega
  all_goals unfold pairedGain; dsimp only; omega
end Aster71.Tickets
end

section
set_option autoImplicit false

section HingeFrame
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Aster71.Hinge
variable {C R E f B J i j t b : Nat}

def Seat (C R E f J i b j : Nat) : Prop :=
  let s := R+2*f-b
  let r := min E (J/2)
  j ≤ 3*i ∧ j ≤ 2*i+r ∧ j ≤ 3*s ∧ j ≤ 2*s+r ∧
  j ≤ s+b+(C-f) ∧ j ≤ s+b+r ∧ 4*j ≤ 6*s+3*b ∧
  3*j ≤ 4*s+2*b+r ∧ j ≤ i+J ∧ j ≤ s+J ∧ 2*j ≤ 2*s+b+J

structure Phase (C R E f J : Nat) : Prop where
  bound : R ≤ E
  less : E ≤ C
  set : f ≤ C
  pos : 0 < f
  first : f + min E (f-1) ≤ J
  last : J ≤ f + min E f

def brim (R f J t : Nat) := min (R+f-t) (2*R+2*f-J-2*t)

theorem advance (h : Phase C R E f J) (hb : b ≤ R+2*f)
    (hs : Seat C R E f J i b j) (hp : ¬ Seat C R E f (J-1) i b j) :
    f+J ≤ j := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  simp only [Seat] at hs hp
  apply Classical.byContradiction
  intro h
  apply hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hs
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.steps (h : Phase C R E f J) :
    0 < J ∧ f ≤ J ∧ J ≤ 2*f ∧ f+min E (f-1) ≤ J ∧ f = max ((J+1)/2) (J-E) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  omega

theorem Phase.lower (h : Phase C R E f J) (hb : b ≤ R+2*f)
    (hs : Seat C R E f J i b (f+J+t)) :
    t ≤ R ∧ J+t ≤ C+R ∧ f+t ≤ i ∧ b ≤ brim R f J t := by
  have hx := h.steps
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  simp only [Seat] at hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hs
  unfold brim
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem Phase.accept (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R)
    (hi : f+t ≤ i) (hu : b ≤ brim R f J t) :
    Seat C R E f J i b (f+J+t) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim at hu
  unfold Seat
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.previous (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R)
    (hi : f+t < i) (hu : b < brim R f J t) :
    Seat C R E f (J-1) i b (f+J+t) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim at hu
  unfold Seat
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem edge (h : Phase C R E f J) (hb : b ≤ R+2*f) :
    Seat C R E f J i b j ∧ ¬ Seat C R E f (J-1) i b j ↔
      ∃ t, j=f+J+t ∧ t ≤ R ∧ J+t ≤ C+R ∧ f+t ≤ i ∧ b ≤ brim R f J t ∧
        (b = brim R f J t ∨ i=f+t) := by
  constructor
  · rintro ⟨hs,hp⟩
    have he := advance h hb hs hp
    obtain ⟨t,rfl⟩ : ∃ t, j=f+J+t := ⟨j-(f+J),by omega⟩
    obtain ⟨ht,hz,hi,hu⟩ := h.lower hb hs
    refine ⟨t,rfl,ht,hz,hi,hu,?_⟩
    apply Classical.byContradiction
    intro hn
    exact hp (h.previous ht hz (by omega) (by omega))
  · rintro ⟨t,rfl,ht,hz,hi,hu,he⟩
    refine ⟨h.accept ht hz hi hu,?_⟩
    intro hp
    have hx := h.steps
    simp only [Seat] at hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hp
    unfold brim at he
    omega

theorem Phase.width (h : Phase C R E f J) (ht : t ≤ R) :
    brim R f J t ≤ R+2*f ∧
    brim R f J t + 2*t + 2*J = min (R+f+t+2*J) (2*R+2*f+J) := by
  have hx := h.steps
  unfold brim
  omega

theorem Phase.count (hC : 2 ≤ C) (h : Phase C R E f J) (ht : t ≤ R) (hz : J+t ≤ C+R) :
    2*(2*f+J+2*t) ≤ 3*(2*C+R) ∧
    brim R f J t + (C-f) + (f+t) ≤ 2*(2*C+R) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim
  omega

variable {m a d z : Nat}

def active (C R E f J b i : Nat) :=
  let s := R+2*f-b
  let r := min E (J/2)
  min (min (min (3*i) (2*i+r))
        (min (min (min (3*s) (2*s+r)) (min (s+b+(C-f)) (s+b+r)))
          (min ((6*s+3*b)/4) ((4*s+2*b+r)/3))))
    (min (min (i+J) (s+J)) ((2*s+b+J)/2))

theorem seats : j ≤ active C R E f J b i ↔ Seat C R E f J i b j := by
  unfold active Seat
  simp only [Nat.le_min, Nat.le_div_iff_mul_le (by decide : 0<2),
    Nat.le_div_iff_mul_le (by decide : 0<3), Nat.le_div_iff_mul_le (by decide : 0<4)]
  rw [Nat.mul_comm j 4,Nat.mul_comm j 3,Nat.mul_comm j 2]
  simp only [and_assoc]

theorem Seat.raise (h : Seat C R E f (J-1) i b j) : Seat C R E f J i b j := by
  simp only [Seat] at h ⊢
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := h
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.either (h : Phase C R E f J) :
    f=(J+1)/2 ∨ R+f ≤ J := by
  have := h.steps
  have := h.bound
  omega

theorem tally_linear (ht : t≤R) (hb : J≤2*f)
    (hf : f=(J+1)/2 ∨ R+f ≤ J) :
    let B := brim R f J t
    (B=R+f-t ∧ f=(J+1)/2 ∧ J+2*t ≤ 2*R) ∨
    (B=2*R+2*f-J-2*t ∧ 2*R ≤ J+2*t) := by
  unfold brim
  omega

theorem tally_one (f J t R m B : Nat) (h1 : t ≤ R) (h2 : J ≤ 2*f)
    (h3 : f=(J+1)/2 ∨ R+f≤J) (h4 : 2*f+J+2*t ≤ m)
    (h5 : B = brim R f J t) :
    B+(m-(f+J+t)+1)-(f+t) =
     min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t)) := by
  rw [h5]
  rcases tally_linear h1 h2 h3 with h | h <;> omega

theorem tally_two (C d a f J m t B : Nat) (hf : f ≤ C)
    (hf' : B+(C-f)+d+(f+t) ≤ a) (hm : 2*f+J+2*t ≤ m) :
    B+((min (m-(f+J+t)) (a-B-(C-f)-d)+1)-(f+t)) =
      min (a+1-(C+d)-t) (B+(m-(f+J+t)+1)-(f+t)) := by
  omega

theorem cap_tally (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R) (ha : 2*(2*C+R+3*d) ≤ a)
    (hm : 3*(2*C+R+3*d) ≤ 2*m) (hC : 2 ≤ C) :
    brim R f J t +
        ((min (m-(f+J+t)) (a-brim R f J t-(C-f)-d)+1) - (f+t)) =
      min (a+1-(C+d)-t)
        (min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t))) := by
  have hy := h.count hC ht hz
  have h₁ : 2*f+J+2*t ≤ m := by omega
  have h₂ : brim R f J t+(C-f)+d+(f+t) ≤ a := by omega
  rw [tally_two C d a f J m t _ h.set h₂ h₁,
    tally_one f J t R m _ ht h.steps.2.2.1 h.either h₁ rfl]

theorem phase_chart (h : R≤E) (h' : E≤C) (hj : 1 ≤ J) (hj' : J ≤ C+R) :
    Phase C R E (max ((J+1)/2) (J-E)) J := by
  constructor <;> omega

end Aster71.Hinge
end HingeFrame

section HingeEdges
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
end HingeEdges

section HingeLayer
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
end HingeLayer

section HingePulse
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset

variable {a m P C R d t v w s i j k n : ℕ}

def drop (s i : ℕ) := max ((3*i+1)/2) (2*i-s)
def pulse (s v i : ℕ) : ℕ := (v-i)-(v-drop s i)
def loss (s v : ℕ) : ℕ := ∑ i ∈ range v,pulse s v (i+1)

theorem pulse_add (s v i : ℕ) : pulse s v i + (v-drop s i) = v-i := by
  unfold pulse drop
  omega

theorem pulse_mono (s i : ℕ) (h : w≤v) : pulse s w i ≤ pulse s v i := by
  unfold pulse drop
  omega

theorem extend (s v n : ℕ) (h : v≤n) :
    (∑ i ∈ range n,pulse s v (i+1)) = loss s v := by
  unfold loss
  symm
  refine sum_subset (range_mono h) ?_
  intro i _ hi
  simp only [mem_range] at hi
  unfold pulse
  omega

theorem loss_mono (s : ℕ) (h : w≤v) : loss s w ≤ loss s v := by
  rw [←extend s w v h,loss]
  exact sum_le_sum fun i _ => pulse_mono _ _ h

theorem loss_lip (s v w : ℕ) : loss s v ≤ loss s w + v*(v-w) := by
  by_cases hv : v≤w
  · exact (loss_mono s hv).trans (Nat.le_add_right _ _)
  rw [←extend s w v (by omega),loss]
  have h : v*(v-w) = ∑ _i ∈ range v,(v-w) := by simp
  rw [h,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold pulse drop
  omega

def triangle (v : ℕ) := ∑ i ∈ range v, (v-i)

theorem triangle_twice (v : ℕ) : 2 * triangle v = v*(v+1) := by
  induction v with
  | zero => simp [triangle]
  | succ v ih =>
    have h : triangle (v+1) = triangle v + (v+1) := by
      unfold triangle
      rw [sum_range_succ',Nat.add_comm _ (v+1-0),Nat.sub_zero,Nat.add_comm (v+1)]
      simp
    rw [h,Nat.mul_add,ih]
    ring

theorem budget_loss (s v : ℕ) : loss s v ≤ triangle (v-1) := by
  have h : (∑ i ∈ range v,(v-(i+1))) = triangle (v-1) := by
    cases v with
    | zero => simp [triangle]
    | succ v => rw [sum_range_succ];simp [triangle]
  rw [←h,loss]
  refine sum_le_sum fun i _ => ?_
  exact Nat.sub_le _ _

theorem loss_split (s v n : ℕ) (hn : v+s≤2*(n+1)) :
    loss s v + ∑ i ∈ range n,(v-drop s (i+1)) = triangle (v-1) := by
  have hh : (∑ i ∈ range n,(v-drop s (i+1))) =
      ∑ i ∈ range v,(v-drop s (i+1)) := by
    by_cases h : n ≤ v
    · refine sum_subset (range_mono h) ?_
      intro i _ hi
      simp only [mem_range] at hi
      unfold drop
      omega
    symm
    refine sum_subset (range_mono (show v≤n by omega)) ?_
    intro i _ hi
    simp only [mem_range] at hi
    unfold drop
    omega
  rw [hh,loss,←sum_add_distrib]
  simp only [pulse_add]
  cases v with
  | zero => simp [triangle]
  | succ v => rw [sum_range_succ];simp [triangle]

def gross (m R t x : ℕ) :=
  min (m+1+R-(3*(x+2*t)+1)/2) (m+1+2*R-2*(x+2*t))

theorem edge_adjust (ht : t≤R) (ha : P+t ≤ a) (x : ℕ) :
    payout a m P R x t + (m+P+R-(a+2*t)-drop (R-t) x) =
      gross m R t x := by
  unfold payout drop gross
  omega

theorem row_adjust (ht : t≤R) (ha : P+t ≤ a)
    (hn : m+P+R-(a+2*t)+(R-t)≤2*(C+R-t+1)) :
    (∑ i ∈ range (C+R-t),payout a m P R (i+1) t)
        + triangle (m+P+R-(a+2*t)-1) =
      (∑ i ∈ range (C+R-t),gross m R t (i+1)) + loss (R-t) (m+P+R-(a+2*t)) := by
  rw [←loss_split (R-t) (m+P+R-(a+2*t)) _ hn, Nat.add_comm (loss _ _),
    ←Nat.add_assoc,←sum_add_distrib]
  simp only [edge_adjust ht ha]

end Aster71.Hinge
end HingePulse

section HingeBase
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Aster71.Hinge
open Finset
variable {a m C R E d f B J i j t b n v P : ℕ}

theorem sum_triangle (m n : ℕ) :
    (∑ i ∈ range n, (m-i)) + triangle (m-n) = triangle m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.add_assoc,←Nat.sub_sub]
    have h (x : ℕ) : x + triangle (x-1) = triangle x := by
      cases x with
      | zero => simp
      | succ x =>
        unfold triangle
        rw [Nat.succ_sub_one,sum_range_succ' (n:=x)]
        simp [Nat.add_comm]
    rw [h,ih]

theorem fixed_row (hm : 2*t≤m) (ht : t≤n) :
    (∑ i ∈ range (n+1),(m-i-min i t)) + triangle (m-t-(n+1)) =
      triangle (m-t) + triangle t := by
  have h : (∑ i ∈ range (n+1),(m-i-min i t)) =
      ∑ i ∈ range (n+1),(m-t-i+(t-i)) := by
    exact sum_congr rfl fun i _ => by omega
  have hx := sum_triangle t (n+1)
  rw [show t-(n+1)=0 by omega,show triangle 0=0 by simp [triangle],Nat.add_zero] at hx
  rw [h,sum_add_distrib,hx,add_right_comm,sum_triangle]

theorem origin_active (hb : b ≤ R) :
    active C R E 0 0 b i = min i (R-b) := by
  simp only [active,Nat.mul_zero,Nat.add_zero,Nat.zero_div,Nat.min_zero,
    Nat.sub_zero]
  omega

def head (a m P R t : ℕ) :=
  ∑ i ∈ range (a-(R-t)-P+1),(m-i-min i t)

theorem origin_total (a m C R E d : ℕ) :
    slice a m C R E d 0 0 = ∑ t ∈ range (R+1),head a m (C+d) R t := by
  simp only [slice,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
  refine sum_nbij' (fun b => R-b) (fun t => R-t) ?_ ?_ ?_ ?_ ?_
  · intro b _
    rw [mem_range];omega
  · intro t _
    rw [mem_range];omega
  · intro b hb
    rw [mem_range] at hb;omega
  · intro t ht
    rw [mem_range] at ht;omega
  · intro b hb
    rw [mem_range] at hb
    unfold head
    rw [show R-(R-b)=b by omega,←Nat.sub_sub]
    refine sum_congr rfl fun i _ => ?_
    rw [origin_active (by omega : b ≤ R)]

theorem first_row (ht : t≤R) (ha : R+P≤a) (hm : 2*R≤m) :
    head a m P R t + triangle (m+P+R-(a+2*t)-1) = triangle (m-t)+triangle t := by
  have h : m+P+R-(a+2*t)-1=m-t-(a-(R-t)-P+1) := by omega
  rw [h,head]
  exact fixed_row (by omega) (by omega)

def countAt (a m C R d : ℕ) :=
  ∑ t ∈ range (R+1), ∑ i ∈ range (C+R-t), payout a m (C+d) R (i+1) t

def unsigned (m C R : ℕ) :=
  ∑ t ∈ range (R+1), ∑ i ∈ range (C+R-t), gross m R t (i+1)

def whole (m R : ℕ) := ∑ t ∈ range (R+1), (triangle (m-t)+triangle t)

def tailLoss (a m P R : ℕ) := ∑ t ∈ range (R+1), loss (R-t) (m+P+R-(a+2*t))

theorem low_change (hC : 2 ≤ C) (hr : R≤E) (he : E≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m)
    (h₀ : m+d≤a+C) :
    total a m C R E d + unsigned m C R + tailLoss a m (C+d) R =
      total a m (C-1) (R+2) E d + whole m R := by
  have h := total_step hC hr he ha hm
  rw [before_formula hr he,origin_total] at h
  let O := fun t => triangle (m+(C+d)+R-(a+2*t)-1)
  have h₁ : countAt a m C R d + (∑ t ∈ range (R+1),O t) =
      unsigned m C R + tailLoss a m (C+d) R := by
    unfold countAt unsigned tailLoss O
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    exact row_adjust (by omega) (by omega) (by omega)
  have h₂ : (∑ t ∈ range (R+1),head a m (C+d) R t) + (∑ t ∈ range (R+1),O t) =
      whole m R := by
    rw [←sum_add_distrib,whole]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    exact first_row (by omega) (by omega) (by omega)
  unfold countAt at h₁
  rw [Nat.add_assoc,←h₁,←Nat.add_assoc,h,Nat.add_assoc,h₂]
end Aster71.Hinge
end HingeBase

section HingeGross
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable {C R m n k t d P : ℕ}

theorem front_pairs (h : 3*(2*C+R)≤2*m) (hc : R≤C) (hk : k+t≤R) :
    (∑ i ∈ range (2*k), (gross m R t (i+1):ℤ)) =
      k*(2*(m:ℤ)+2*R-6*t-3*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : (gross m R t (2*k+1):ℤ) = (m:ℤ)+1+R-(3*(k:ℤ)+2+3*t) := by
      unfold gross;omega
    have h₂ : (gross m R t (2*k+1+1):ℤ) = (m:ℤ)+1+R-(3*(k:ℤ)+3+3*t) := by
      unfold gross;omega
    rw [show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ,h₁,h₂,ih (by omega)]
    push_cast
    ring

theorem back_pairs (h : 3*(2*C+R)≤2*m) (hc : R≤C) (ht : t≤R) (hk : k+R≤C+t) :
    (∑ i ∈ range k, (gross m R t (2*(R-t)+i+1):ℤ)) =
      k*((m:ℤ)-2*R-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : (gross m R t (2*(R-t)+k+1):ℤ) = (m:ℤ)+1-2*R-2*(k+1:ℤ) := by
      unfold gross;omega
    rw [sum_range_succ,h₁,ih (by omega)]
    push_cast
    ring

def quad (m C R t : ℤ) : ℤ :=
  (R-t)*(2*m-R-3*t) + (C-R+t)*(m-C-R-t)

theorem gross_sum (hm : 3*(2*C+R)≤2*m) (hc : R≤C) (ht : t≤R) :
    (∑ i ∈ range (C+R-t), (gross m R t (i+1):ℤ)) = quad m C R t := by
  rw [show C+R-t=2*(R-t)+(C+t-R) by omega,sum_range_add,
    front_pairs hm hc (by omega),back_pairs hm hc ht (by omega)]
  rw [Nat.cast_sub ht,Nat.cast_sub (show R≤C+t by omega),Nat.cast_add,quad]
  ring

def sumPoly (m C R n : ℤ) : ℤ :=
  n*(3*(m^2 + m - 2*(R+C)*m + 2*C^2)
    + 6*(C+R)*(n-1) - (n-1)*(2*n-1))

theorem signed_sum (m C R n : ℕ) :
    6*(∑ i ∈ range n, (((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*quad m C R i)) =
      2*sumPoly m C R n := by
  induction n with
  | zero => simp [sumPoly]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold sumPoly quad
    ring

theorem signed_layer (hm : 3*(2*C+R)≤2*m) (hc : R≤C) :
    6*((whole m R:ℤ)-unsigned m C R) = sumPoly m C R (R+1) := by
  have he := signed_sum m C R (R+1)
  have ht : 2*((whole m R:ℤ)-unsigned m C R) =
      ∑ i ∈ range (R+1), (((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*quad m C R i) := by
    unfold whole unsigned
    simp only [Nat.cast_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hl : i≤m := by omega
    have hall (v : ℕ) : 2*(triangle v:ℤ)=(v:ℤ)*(v+1) := by
      exact_mod_cast triangle_twice v
    rw [gross_sum hm hc (by omega),Nat.cast_add,mul_sub,mul_add,hall,hall,Nat.cast_sub hl]
  rw [←ht,Nat.cast_add,Nat.cast_one] at he
  omega

def stepPoly (m P R : ℤ) : ℤ :=
  (R+1)*(R+2)*(2*R^2-2*R*m+2*R+3*m^2-6*m*P+3*m+6*P^2)

def partialPoly (m P R n : ℤ) : ℤ :=
  stepPoly m P R - stepPoly m (P-n) (R-n)

end Aster71.Hinge
end HingeGross
end
