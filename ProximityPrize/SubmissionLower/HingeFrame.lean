import ProximityPrize.SubmissionLower.JointSlots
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
