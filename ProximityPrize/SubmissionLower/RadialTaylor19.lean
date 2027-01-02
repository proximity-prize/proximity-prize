import ProximityPrize.SubmissionLower.RadialPass19
import Mathlib.RingTheory.Derivation.Basic
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{δ:Derivation ℤ K K}{v:Valuation K Γ}
theorem iterate_zero(δ:Derivation ℤ K K)(i:ℕ):δ^[i] 0=0:=by
 induction i with
 | zero=>rfl
 | succ i ih=>rw[Function.iterate_succ_apply',ih,map_zero]
theorem iterate_add(δ:Derivation ℤ K K)(i:ℕ)(x y:K):
  δ^[i] (x+y)=δ^[i] x+δ^[i] y:=by
 induction i with
 | zero=>rfl
 | succ i ih=>simp only[Function.iterate_succ_apply',ih,map_add]
def ahu(δ:Derivation ℤ K K)(i:ℕ):K →+ K where
 toFun x:=δ^[i] x/(i.factorial:K)
 map_zero':=by simp[iterate_zero]
 map_add' x y:=by rw[iterate_add,add_div]
@[simp] theorem mKC (δ:Derivation ℤ K K) (x:K):
  ahu δ 0 x=x:=by simp[ahu]
theorem rI7(δ:Derivation ℤ K K)(i:ℕ)(hi:0< i):
  ahu δ i 1=0:=by
 cases i with
 | zero=>omega
 | succ i=>
  change δ^[i+1] 1/_=_
  rw[Function.iterate_succ_apply,δ.map_one_eq_zero,iterate_zero,zero_div]
theorem rI6(δ:Derivation ℤ K K)(i:ℕ)
  (h:((i+1:ℕ):K)≠0)(x:K):
  ahu δ i (δ x)=((i+1:ℕ):K)*ahu δ (i+1) x:=by
 change δ^[i] (δ x)/_=_*(δ^[i+1] x/_)
 rw[Function.iterate_succ_apply,Nat.factorial_succ,Nat.cast_mul,←mul_div_assoc,
   mul_div_mul_left _ _ h]
theorem rI8(δ:Derivation ℤ K K)(h:∀i<N,((i+1:ℕ):K)≠0)
  (n:ℕ)(hn:n≤N)(x y:K):
  ahu δ n (x*y)= ∑i∈range (n+1),ahu δ i x*ahu δ (n-i) y:=by
 induction n generalizing x y with
 | zero=>simp
 | succ n ih=>
  have h₀:=h n hn
  apply mul_left_cancel₀ h₀
  rw[←rI6 δ n h₀,δ.leibniz,smul_eq_mul,smul_eq_mul,map_add,
   ih (by omega) x (δ y),mul_comm y,ih (by omega) (δ x) y]
  let a:=fun i=>ahu δ i x*ahu δ (n+1-i) y
  let left:=fun i=>((n+1-i:ℕ):K)*a i
  let right:=fun i:ℕ=>(i:K)*a i
  have he:((n+1:ℕ):K)*(∑i∈range (n+1+1),a i) =
    (∑i∈range (n+1+1),left i) + ∑i∈range (n+1+1),right i:=by
   rw[mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro i hi
   have hi':i≤n+1:=Nat.lt_succ_iff.mp (mem_range.mp hi)
   simp only[left,right,←add_mul,←Nat.cast_add,Nat.sub_add_cancel hi']
  rw[he,sum_range_succ left,sum_range_succ' right]
  have e0:left (n+1)=0:=by simp[left]
  have e1:right 0=0:=by simp[right]
  rw[e0,e1,add_zero,add_zero]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hi':i≤n:=Nat.lt_succ_iff.mp (mem_range.mp hi)
    change _=((n+1-i:ℕ):K)*(ahu δ i x*ahu δ (n+1-i) y)
    rw[show n+1-i=n-i+1 by omega,rI6 δ (n-i) (h _ (by omega)),mul_left_comm]
  apply sum_congr rfl
  intro i hi
  have hi':i≤n:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  change _=((i+1:ℕ):K)*(ahu δ (i+1) x*ahu δ (n+1-(i+1)) y)
  rw[Nat.add_sub_add_right,rI6 δ i (h _ (by omega)),mul_assoc]
def taylor(δ:Derivation ℤ K K)(v:Valuation K Γ)(B:Γ)(hb:0<B)
  (h:∀i<N,((i+1:ℕ):K)≠0):Jet K Γ N:=
 ⟨v,B,hb,ahu δ,mKC δ,rI7 δ,rI8 δ h⟩
end Jet
end aaa.rIx
