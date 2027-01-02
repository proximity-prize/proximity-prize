import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i:ℕ}{x y:K}{A B:Γ}
/-- A Taylor homomorphism modulo the terms of degree greater than N.
The scale belongs to the value group and is held constant. -/
structure Jet(K Γ:Type) [Field K] [LinearOrderedCommGroupWithZero Γ] (N:ℕ) where
 v:Valuation K Γ
 ρ:Γ
 pos:0<ρ
 c:ℕ→K →+ K
 at_zero:∀x,c 0 x=x
 unit:∀i,0< i→c i 1=0
 product:∀i≤N, ∀x y,c i (x*y)= ∑j∈range (i+1),c j x*c (i-j) y
namespace Jet
variable{J:Jet K Γ N}
def size(J:Jet K Γ N)(x:K)(i:ℕ):=J.v (J.c i x)*J.ρ^i
@[simp] theorem size_zero (J:Jet K Γ N) (x:K):J.size x 0=J.v x:=by
 simp[size,J.at_zero]
theorem hOM(ht:i≤n):
  J.v (J.c i x*J.c (n-i) y)*J.ρ^n=J.size x i*J.size y (n-i):=by
 unfold size
 rw[map_mul,mul_mul_mul_comm,←pow_add,Nat.add_sub_of_le ht]
theorem mul_le(hn:n≤N)
  (h:∀i≤n,J.size x i*J.size y (n-i)≤A):
  J.size (x*y) n≤A:=by
 have hp:=pow_pos J.pos n
 rw[size,J.product n hn,←le_div_iff₀ hp]
 apply J.v.map_sum_le
 intro i hi
 have hi':i≤n:=Nat.lt_succ_iff.mp (mem_range.mp hi)
 rw[le_div_iff₀ hp,hOM hi']
 exact h i hi'
theorem rIL(hn:n≤N)(ha:0<A)
  (h:∀i≤n,J.size x i*J.size y (n-i)<A):
  J.size (x*y) n<A:=by
 have hp:=pow_pos J.pos n
 rw[size,J.product n hn,←lt_div_iff₀ hp]
 apply J.v.map_sum_lt (div_pos ha hp).ne'
 intro i hi
 have hi':i≤n:=Nat.lt_succ_iff.mp (mem_range.mp hi)
 rw[lt_div_iff₀ hp,hOM hi']
 exact h i hi'
theorem rIM(hn:n≤N)(hk:k≤n)
  (h:∀i≤n,i≠k→J.size x i*J.size y (n-i)<J.size x k*J.size y (n-k)):
  J.size (x*y) n=J.size x k*J.size y (n-k):=by
 rw[size,J.product n hn,←hOM hk]
 congr 1
 apply J.v.map_sum_eq_of_lt (mem_range.mpr (Nat.lt_succ_of_le hk))
 intro i hi
 simp only[mem_sdiff,mem_range,mem_singleton] at hi
 have hi':i≤n:=by omega
 apply lt_of_mul_lt_mul_right _ (pow_pos J.pos n).le
 rw[hOM hi',hOM hk]
 exact h i hi' hi.2
theorem sum_lt{ι:Type}{s:Finset ι}{f:ι→K}(ha:0<A)
  (h:∀j∈s,J.size (f j) i<A):
  J.size (∑j∈s,f j) i<A:=by
 have hp:=pow_pos J.pos i
 rw[size,map_sum,←lt_div_iff₀ hp]
 apply J.v.map_sum_lt (div_pos ha hp).ne'
 intro j hj
 rw[lt_div_iff₀ hp]
 exact h j hj
/-- Upper bound, with a strict bound in degrees greater than d. -/
structure Cap(J:Jet K Γ N) (x:K) (A:Γ) (d:ℕ):Prop where
 pos:0<A
 bound:∀i≤N,J.size x i≤A
 above:∀i≤N,d< i→J.size x i<A
structure Top(J:Jet K Γ N) (x:K) (A:Γ) (d:ℕ):Prop extends J.Cap x A d where
 place:d≤N
 rID:J.size x d=A
theorem Cap.agd(u:J.Cap x A k)(w:J.Cap y B l)
  (hi:i≤N)(hj:n≤N)(h:k< i∨l<n):
  J.size x i*J.size y n<A*B:=by
 rcases h with h | h
 · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (u.above i hi h) (w.bound n hj) zero_le w.pos
 exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
   (u.bound i hi) (w.above n hj h) zero_le u.pos
theorem Cap.mul(u:J.Cap x A k)(w:J.Cap y B l):J.Cap (x*y) (A*B) (k+l):=by
 refine⟨mul_pos u.pos w.pos,fun n hn=>mul_le hn ?_,fun n hn h=>rIL hn (mul_pos u.pos w.pos) ?_⟩
 · intro i hi
   exact mul_le_mul' (u.bound i (by omega)) (w.bound (n-i) (by omega))
 intro i hi
 exact u.agd w (by omega) (by omega) (by omega)
theorem Top.mul(u:J.Top x A k)(w:J.Top y B l)(hl:k+l≤N):
  J.Top (x*y) (A*B) (k+l):=by
 refine⟨u.toCap.mul w.toCap,hl,?_⟩
 rw[rIM hl (Nat.le_add_right k l),Nat.add_sub_cancel_left,u.rID,w.rID]
 intro i hi hn
 rw[Nat.add_sub_cancel_left,u.rID,w.rID]
 exact u.agd w.toCap (by omega) (by omega) (by omega)
theorem one_top(J:Jet K Γ N):J.Top 1 1 0:=by
 have h (i:ℕ) (hi:0< i):J.size 1 i<1:=by simp[size,J.unit i hi]
 refine⟨⟨zero_lt_one,?_,fun i _ hi=>h i hi⟩,Nat.zero_le _,by simp⟩
 rintro (_ | i) hi
 · simp
 exact(h _ (by omega)).le
theorem Top.pow(u:J.Top x A k)(h:k*n≤N):J.Top (x^n) (A^n) (k*n):=by
 induction n with
 | zero=>simpa using J.one_top
 | succ n ih=>
  rw[Nat.mul_succ] at h
  rw[Nat.mul_succ,pow_succ,pow_succ]
  exact(ih (by omega)).mul u h
end Jet
end aaa.rIx
