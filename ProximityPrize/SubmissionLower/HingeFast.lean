import ProximityPrize.SubmissionLower.HingeStack
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable {a w p n m k P R : ℕ}

def atEnd (w p : ℕ) (g : ℤ → ℤ) : ℤ :=
  g ((w:ℤ)-2*p-2) - g ((w:ℤ)-2*(w/2:ℕ)-2)

theorem boundary (f : ℕ → ℕ → ℤ) (g : ℤ → ℤ) (s : ℤ)
    (hf : ∀ P R : ℕ, w=2*P+R → s*f P R = g R - g ((R:ℤ)-2)) (hp : 2*p≤w) :
    s*(∑ i ∈ range (w/2-p),f (p+1+i) (w-2*(p+1+i))) = atEnd w p g := by
  have h : ∀ n≤w/2-p, s*(∑ i ∈ range n,f (p+1+i) (w-2*(p+1+i))) =
      g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ,mul_add,ih (by omega),hf _ _ (by omega),
        show ((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
        show (w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
      omega
  specialize h (w/2-p) le_rfl
  rw [show p+(w/2-p)=w/2 by omega] at h
  exact h

def antiderivative (w m r : ℤ) : ℤ :=
  (r+2)*(r+4)*(40*m^2*r+60*m^2+10*m*r^2-40*m*r*w+60*m*r-60*m*w+60*m+
    28*r^3-30*r^2*w+97*r^2+20*r*w^2-60*r*w+54*r+30*w^2)

def rebate (w p m : ℕ) := atEnd w p (antiderivative w m) / 80

theorem rebate_eq (hp : 2*p≤w) (m : ℕ) : rebate w p m = refund w p m := by
  have h : 80*refund w p m=atEnd w p (antiderivative w m) := by
    exact boundary (fun P R => stepPoly m P R) _ _ (by
      intro P R he
      rw [he]
      push_cast
      unfold stepPoly antiderivative
      ring) hp
  rw [rebate,←h]
  omega

def tower (w p : ℕ) := ∑ i ∈ range (w/2-p),triangle (w-2*(p+1+i)+1)
def rowPoly (r : ℤ) := (r+2)*(r+4)*(2*r+3)
def rows (w p : ℕ) := (atEnd w p rowPoly / 24).toNat
def tri (n : ℕ) := n*(n+1)/2

theorem tri_eq (n : ℕ) : tri n = triangle n := by
  unfold tri
  have := triangle_twice n
  omega

theorem rows_eq (hp : 2*p≤w) : rows w p = tower w p := by
  have h : 24*(tower w p:ℤ) = atEnd w p rowPoly := by
    rw [tower,Nat.cast_sum]
    refine boundary (fun _ R => (triangle (R+1):ℤ)) _ _ ?_ hp
    intro P R _
    have hu : 2*(triangle (R+1):ℤ) = ((R:ℤ)+1)*(R+1+1) := by
      exact_mod_cast triangle_twice (R+1)
    rw [show (24:ℤ)=12*2 by rfl,mul_assoc,hu]
    unfold rowPoly
    ring
  rw [rows,←h]
  omega
end Aster71.Hinge
