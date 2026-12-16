import ProximityPrize.SubmissionLower.TarExt90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical

namespace TarDX
variable {W : Type*} [Field W] (D:Derivation ℕ W W)

theorem factorial_ok [CharP W K1.p] {k:ℕ} (kp:k<K1.p) : (k.factorial:W)≠0:=by
  induction k with
  | zero =>simp
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (fun e=>(not_le_of_gt kp) (Nat.le_of_dvd (by omega)
      ((CharP.cast_eq_zero_iff W K1.p _).mp e))) (ih (by omega))
theorem flow_const [CharP W K1.p] (x y:W) (d:ℕ)
    (dx:D x=1) (sm:d<K1.p) (last:(D:W→W)^[d+1] y=0) :
    pd D (flow D x y d)=0:=by
  let t:= Polynomial.X - C x
  let a (i:ℕ) := (i.factorial:W)⁻¹*(D:W→W)^[i] y
  let b (i:ℕ) := (i.factorial:W)⁻¹*(D:W→W)^[i+1] y
  let H : ℕ→ W[X] := fun i=>if i=0 then 0 else C (b (i-1))*t^(i-1)
  have he (i:ℕ) : H (i+1)=C (b i)*t^i:=by simp [H]
  have dt:pd D t= -1:=by simp [t,pd_X,pd_C,dx]
  have da (i:ℕ) : D (a i) = b i:=by
    let DD:Derivation ℤ W W := Derivation.mk' D.toLinearMap.toAddMonoidHom.toIntLinearMap D.leibniz
    have rz:D ((i.factorial:W)⁻¹)=0:=by
      change DD _=0
      rw [DD.leibniz_inv,DD.map_natCast,smul_zero]
    simp only [a,b,D.leibniz,rz,smul_eq_mul,mul_zero,add_zero,Function.iterate_succ_apply']
  have hb (i:ℕ) (hi:i<d) : (↑(i+1:ℕ):W)*a (i+1)=b i := by
    have q:(↑(i+1:ℕ):W)≠0:=fun e=>(not_le_of_gt (show i+1<K1.p by omega)) (Nat.le_of_dvd (by omega)
      ((CharP.cast_eq_zero_iff W K1.p _).mp e))
    simp only [a,b,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev]
    rw [←mul_assoc, mul_comm ((i.factorial:W)⁻¹),←mul_assoc,mul_inv_cancel₀ q,one_mul]
  have e (i:ℕ) (hi:i∈range (d+1)) :
      pd D (C (a i)*t^i) = H (i+1)-H i := by
    rw [he,(pd D).leibniz,pd_C,da,(pd D).leibniz_pow,dt]
    cases i with
    | zero =>simp [H]
    | succ i =>
      have p:i<d:=by have:=mem_range.mp hi;omega
      rw [he,←hb i p,map_mul C (↑(i+1:ℕ):W),map_natCast]
      simp only [smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one];ring
  have E := Finset.sum_congr (s₁:=range (d+1)) rfl e
  rw [←map_sum,Finset.sum_range_sub,he] at E
  have hd : b d=0:=by simp only [b,last,mul_zero]
  have H0:H 0=0:=by simp [H]
  rw [hd,map_zero,zero_mul,H0,sub_zero] at E
  exact E
end TarDX

end Band78A1.Chart90
end

