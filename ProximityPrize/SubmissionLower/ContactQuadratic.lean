import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
namespace a6D.adI.Quadratic
open Polynomial Finset
variable{K:Type*} [Field K]{R:K[X][X]}{k h r v:ℕ}
def ddW(R:K[X][X]):K[X]:=
 R.coeff 1^2-4*R.coeff 2*R.coeff 0
theorem dWB(hr:r≤2)(hv:v≤1)
  (hh:v=1→ r=1∧(R.coeff 1).coeff 0=0)
  (hc:∀j,X^(r-j)∣R.coeff j):
  X^(r*(r-1)+v)∣ddW R:=by
 unfold ddW
 have h₀:X^r∣R.coeff 0:=by simpa using hc 0
 by_cases h:v=1
 · obtain⟨rfl,h₁⟩:=hh h
   subst v
   have hx:=X_dvd_iff.mpr h₁
   have ha:X∣R.coeff 0:=by simpa using h₀
   simpa using dvd_sub (dvd_pow hx (by decide:2≠0)) (dvd_mul_of_dvd_right ha (4*R.coeff 2))
 have hv₀:v=0:=by omega
 subst v
 by_cases h:r=2
 · subst r
   have h₁:X∣R.coeff 1:=by simpa using hc 1
   exact dvd_sub (pow_dvd_pow_of_dvd h₁ 2) (dvd_mul_of_dvd_right h₀ _)
 rw[show r-1=0 by omega,mul_zero,zero_add,pow_zero]
 exact one_dvd _
theorem ae2(hc:∀j,R.coeff j≠0→(R.coeff j).natDegree+j*k≤2*k+h):
  (ddW R).natDegree≤2*k+2*h:=by
 have hw (j:ℕ) (hj:j≤2):(R.coeff j).natDegree+j*k≤2*k+h:=by
  by_cases hn:R.coeff j=0
  · rw[hn,natDegree_zero,zero_add]
    exact(Nat.mul_le_mul_right k hj).trans (Nat.le_add_right ..)
  exact hc _ hn
 have h₀:=hw 0 (by decide)
 have h₁:=hw 1 (by decide)
 have h₂:=hw 2 (by decide)
 simp only[zero_mul,one_mul] at h₀ h₁
 refine(natDegree_sub_le ..).trans (max_le (natDegree_pow_le.trans ?_) ?_)
 · omega
 rw[mul_assoc,show(4:K[X])=C (4:K) by rw[map_ofNat]]
 refine(natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
 omega
theorem dX8(hR:R.natDegree≤2)(b:K[X]):
  taylor b R =
   C (R.coeff 2)*X^2+C (2*b*R.coeff 2+R.coeff 1)*X +
   C (b^2*R.coeff 2+b*R.coeff 1+R.coeff 0):=by
 have he:=eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.mp hR)
 conv_lhs=>rw[he]
 simp only[map_add,taylor_mul,taylor_pow,taylor_C,taylor_X,map_mul,map_pow,map_ofNat]
 ring
theorem dWE(hR:R.natDegree≤2)(b:K[X]):ddW (taylor b R)=ddW R:=by
 rw[dX8 hR b]
 simp[ddW,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,-map_pow,-map_add,-map_mul]
<;>ring
end a6D.adI.Quadratic
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
namespace a6D.adI.Quadratic
open Polynomial Finset
variable{K:Type*} [Field K]{R:K[X][X]}{k h r v:ℕ}
theorem dWD(ht:(2:K)≠0)(hP:Prime R)(hR:R.natDegree=2):ddW R≠0:=by
 intro hzero
 let A:=R.coeff 2
 let B:=R.coeff 1
 let D:=R.coeff 0
 have hA:A≠0:=by
  unfold A
  rw[←hR,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hP.ne_zero
 have h2:(2:K[X])≠0:=by
  rw[show(2:K[X])=C (2:K) by rw[map_ofNat]]
  exact C_ne_zero.mpr ht
 let L:=C (2*A)*X+C B
 have hL:L.natDegree=1:=natDegree_linear (mul_ne_zero h2 hA)
 have h:L^2=R*C (4*A):=by
  have he:R=C A*X^2+C B*X+C D:=
   eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.mp hR.le)
  have hd:=congrArg (C:K[X] →+* K[X][X]) hzero
  change C (B^2-4*A*D)=_ at hd
  rw[map_sub,map_pow,map_mul,map_mul,map_ofNat,map_zero] at hd
  unfold L
  rw[he,map_mul,map_ofNat,map_mul,map_ofNat]
  linear_combination hd
 have hh:=natDegree_le_of_dvd (hP.dvd_of_dvd_pow (show R∣L^2 from ⟨_,h⟩))
  (show L≠0 from fun he=>by rw[he,natDegree_zero] at hL;omega)
 omega
theorem dWC(a:K):
  ddW (R.map (taylorAlgHom a).toRingHom)=taylor a (ddW R):=by
 change _=(taylorAlgHom a).toRingHom (ddW R)
 simp only[ddW,coeff_map,map_sub,map_pow,map_mul,map_ofNat]
end a6D.adI.Quadratic
end
