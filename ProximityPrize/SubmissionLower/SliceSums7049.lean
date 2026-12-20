import ProximityPrize.SubmissionLower.SliceSteps7049
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Plucker.Sliced
open Finset
open scoped BigOperators
noncomputable section

def rise (s x n : ℕ) : ℕ :=
  let m := n-s
  m*(m+1)*(m+2)*(4*(x-n)+m+3)

def fall (p : ℕ → ℕ × ℕ) (d b x l n : ℕ) : ℕ :=
  let left := p (b-d*l)
  let right := p (b-d*n)
  (x-l)*left.1+right.2 - ((x-n)*right.1+left.2)

lemma rise_step (s x n : ℕ) (hx : n < x) :
    rise s x (n+1) = rise s x n + 24*((x-n)*ramp (n+1-s)) := by
  unfold rise
  by_cases h : s ≤ n
  · rw [show x-n = x-(n+1)+1 by omega, show n+1-s=n-s+1 by omega]
    set m := n-s
    set r := x-(n+1)
    have ht := congrArg (fun a => 12*(r+1)*a) (ramp_two (m+1))
    linarith only [ht]
  · simp only [show n+1-s=0 by omega, show n-s=0 by omega, ramp]
    ring

lemma rise_eq (s x n : ℕ) (h : n ≤ x) :
    rise s x n = 24 * mass (fun q => ramp (q+1-s)) x 0 n := by
  induction n with
  | zero => simp [rise,mass]
  | succ n ih =>
    rw [rise_step s x n h, ih (by omega), mass_succ _ _ _ _ (Nat.zero_le _), Nat.mul_add]

lemma fall_eq {p : ℕ → ℕ × ℕ} {f : ℕ → ℕ} {d : ℕ} (hp : recurrence f d p)
    (b x l n : ℕ) (hl : l ≤ n) (hx : n ≤ x) :
    fall p d b x l n = 24 * mass (fun q => f (b-d*q)) x l n := by
  have ha : (x-l)*(p (b-d*l)).1 + (p (b-d*n)).2 =
      24 * mass (fun q => f (b-d*q)) x l n + ((x-n)*(p (b-d*n)).1 + (p (b-d*l)).2) := by
    induction n,hl using Nat.le_induction with
    | base => simp [mass]
    | succ n hn ih =>
      have hi := ih (by omega)
      obtain ⟨h1,h2⟩ := hp (b-d*n)
      rw [Nat.mul_succ, ← Nat.sub_sub, mass_succ _ _ _ _ hn]
      rw [h2, h1, show x-n = x-(n+1)+1 by omega] at hi
      rw [show x-n = x-(n+1)+1 by omega]
      linarith only [hi]
  dsimp only [fall]
  rw [ha,Nat.add_sub_cancel]

def cap (B v x n : ℕ) : ℕ :=
  (rise 0 x n + rise (B+1) x n) - (rise v x n + rise (B+1-v) x n)

lemma cap_eq (w u L k b B v x n : ℕ) (hb : b+k = w+L) (hk : w ≤ k)
    (hB : B = min (w+1) b) (hv : v = min (u+1) ((B+1)/2)) (hx : n ≤ x) :
    cap B v x n = 24 * mass (fun q => cCount w w u L q k) x 0 n := by
  have h := funext fun q => column_identity w u L q k b B v hb hk hB hv
  have e := congrArg (fun f => mass f x 0 n) h
  simp only [mass_pair] at e
  simp only [cap,rise_eq _ _ _ hx,Nat.sub_zero]
  omega

def debit (b g x l n : ℕ) : ℕ :=
  (fall crest1 1 (b+g) x l n + fall ark2 2 (b-1) x l n) -
  (fall ramp1 1 (b-1) x l n + fall crest2 2 (b+2*g-1) x l n)

lemma debit_eq (w L g k b x l n : ℕ) (hb : b+k = w+L) (hg : 3*g+b ≤ 3*l+2)
    (hl : l ≤ n) (hx : n ≤ x) :
    debit b g x l n = 24 * mass (fun q => rCount w L g q k) x l n := by
  have he :
      mass (fun q => rCount w L g q k + ramp (b-1-q) + crest (b+2*g-1-2*q)) x l n =
      mass (fun q => crest (b+g-q) + ark (b-1-2*q)) x l n := by
    apply sum_congr rfl
    intro q hq
    have hq' := (Finset.mem_Ico.mp hq).1
    exact congrArg ((x-q)*·) (row_identity w L g q k b hb (by omega))
  simp only [mass_pair] at he
  rw [debit, fall_eq ramp_rec _ _ _ _ hl hx, fall_eq crest1_rec _ _ _ _ hl hx,
    fall_eq crest2_rec _ _ _ _ hl hx, fall_eq ark2_rec _ _ _ _ hl hx]
  simp only [one_mul]
  omega

end
end Koala7000.Plucker.Sliced
