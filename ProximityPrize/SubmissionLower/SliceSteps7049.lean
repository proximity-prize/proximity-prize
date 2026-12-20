import ProximityPrize.SubmissionLower.SliceCounts7049
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Plucker.Sliced
open Finset
open scoped BigOperators
noncomputable section

lemma ramp_two (n : ℕ) : 2*ramp n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ramp, mul_add, ih]; ring

lemma ark_even (a : ℕ) : ark (2*a) + a = a*a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.mul_succ, ark]
    nlinarith only [ih]

lemma ark_odd (a : ℕ) : ark (2*a+1) = a*a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 2*(a+1)+1 = 2*a+1+2 by omega, ark, ih]
    ring

lemma crest_even (a : ℕ) : crest (2*a) = 3*a*a := by
  unfold crest
  nlinarith only [ramp_two (2*a),ark_even a]

lemma crest_odd (a : ℕ) : crest (2*a+1) = 3*a*(a+1)+1 := by
  unfold crest
  nlinarith only [ramp_two (2*a+1),ark_odd a]

/-- Prefix sum and first moment, in units of 1/24. -/
def recurrence (f : ℕ → ℕ) (step : ℕ) (p : ℕ → ℕ × ℕ) : Prop :=
  ∀ n, (p n).1 = (p (n-step)).1 + 24*f n ∧ (p n).2 = (p (n-step)).2 + (p (n-step)).1

def ramp1 (n : ℕ) : ℕ × ℕ :=
  let z := n*(n+1)*(n+2)
  (4*z,z*(n-1))

def crest1 (n : ℕ) : ℕ × ℕ :=
  let a := n/2
  match n%2 with
  | 0 => (12*a*(4*a*a+3*a+1),24*a*a*a*a)
  | _ => (12*(a+1)*(4*a*a+5*a+2),12*a*(a+1)*(2*a*a+2*a+1))

def crest2 (n : ℕ) : ℕ × ℕ :=
  let a := n/2
  match n%2 with
  | 0 => (12*a*(a+1)*(2*a+1),6*a*a*(a*a-1))
  | _ => (24*(a+1)*(a+1)*(a+1),6*a*a*(a+1)*(a+1))

def ark2 (n : ℕ) : ℕ × ℕ :=
  let a := n/2
  match n%2 with
  | 0 => (8*a*(a*a-1),2*a*(a-1)*(a-2)*(a+1))
  | _ => (4*a*(a+1)*(2*a+1),2*a*a*(a*a-1))

lemma ramp_rec : recurrence ramp 1 ramp1 := by
  intro n
  match n with
  | 0 | 1 => decide
  | n+2 =>
    simp only [ramp1, Nat.add_sub_cancel, show n+2-1=n+1 by omega]
    constructor
    · nlinarith only [ramp_two (n+2)]
    · ring

lemma parity (n : ℕ) : (∃ a, n = 2*a) ∨ (∃ a, n = 2*a+1) := by
  by_cases he : n%2=0
  · exact Or.inl ⟨n/2,by omega⟩
  · exact Or.inr ⟨n/2,by omega⟩

lemma crest1_rec : recurrence crest 1 crest1 := by
  intro n
  rcases parity n with ⟨a,rfl⟩|⟨a,rfl⟩
  · cases a with
    | zero => decide
    | succ a =>
      rw [crest_even, show 2*(a+1)-1=2*a+1 by omega]
      simp only [crest1, show 2*(a+1)%2=0 by omega, show 2*(a+1)/2=a+1 by omega,
        show (2*a+1)%2=1 by omega, show (2*a+1)/2=a by omega]
      constructor <;> ring
  · rw [crest_odd, Nat.add_sub_cancel]
    simp only [crest1, show 2*a%2=0 by omega, show 2*a/2=a by omega,
        show (2*a+1)%2=1 by omega, show (2*a+1)/2=a by omega]
    constructor <;> ring

lemma sq_drop (a : ℕ) : (a+1)*(a+1)-1 = a*(a+2) := by
  rw [show (a+1)*(a+1)=a*(a+2)+1 by ring, Nat.add_sub_cancel]

lemma crest2_rec : recurrence crest 2 crest2 := by
  intro n
  rcases parity n with ⟨a,rfl⟩|⟨a,rfl⟩
  · match a with
    | 0 | 1 => decide
    | a+2 =>
      rw [crest_even, show 2*(a+2)-2=2*(a+1) by omega]
      simp only [crest2, show 2*(a+2)%2=0 by omega, show 2*(a+2)/2=a+2 by omega,
        show 2*(a+1)%2=0 by omega, show 2*(a+1)/2=a+1 by omega, sq_drop,
        show (a+2)*(a+2)-1=(a+1)*(a+3) by exact sq_drop (a+1)]
      constructor <;> ring
  · cases a with
    | zero => decide
    | succ a =>
      rw [crest_odd, show 2*(a+1)+1-2=2*a+1 by omega]
      simp only [crest2, show (2*(a+1)+1)%2=1 by omega, show (2*(a+1)+1)/2=a+1 by omega,
        show (2*a+1)%2=1 by omega, show (2*a+1)/2=a by omega]
      constructor <;> ring

lemma ark2_rec : recurrence ark 2 ark2 := by
  intro n
  rcases parity n with ⟨a,rfl⟩|⟨a,rfl⟩
  · match a with
    | 0 | 1 | 2 => decide
    | a+3 =>
      rw [show 2*(a+3)-2=2*(a+2) by omega]
      simp only [ark2, show 2*(a+3)%2=0 by omega, show 2*(a+3)/2=a+3 by omega,
        show 2*(a+2)%2=0 by omega, show 2*(a+2)/2=a+2 by omega,
        show (a+2)*(a+2)-1=(a+1)*(a+3) by exact sq_drop (a+1),
        show (a+3)*(a+3)-1=(a+2)*(a+4) by exact sq_drop (a+2),
        show a+3-1=a+2 by omega, show a+3-2=a+1 by omega, show a+2-1=a+1 by omega,
        Nat.add_sub_cancel]
      constructor
      · nlinarith only [ark_even (a+3)]
      · ring
  · match a with
    | 0 | 1 => decide
    | a+2 =>
      rw [ark_odd, show 2*(a+2)+1-2=2*(a+1)+1 by omega]
      simp only [ark2, show (2*(a+2)+1)%2=1 by omega, show (2*(a+2)+1)/2=a+2 by omega,
        show (2*(a+1)+1)%2=1 by omega, show (2*(a+1)+1)/2=a+1 by omega, sq_drop,
        show (a+2)*(a+2)-1=(a+1)*(a+3) by exact sq_drop (a+1)]
      constructor <;> ring

end
end Koala7000.Plucker.Sliced
