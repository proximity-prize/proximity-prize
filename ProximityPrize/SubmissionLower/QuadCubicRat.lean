import ProximityPrize.SubmissionLower.QuadReliefGrade
import ProximityPrize.SubmissionLower.QuadTopRecur
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.MvPolynomial.Basic
import ProximityPrize.SubmissionLower.QuadFiberCount
import ProximityPrize.SubmissionLower.QuadEulerGrid
import Mathlib.Algebra.BigOperators.Fin
import ProximityPrize.SubmissionLower.QuadFineCompare
import ProximityPrize.SubmissionLower.QuadQuarticCommon
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.Cubic.Top
set_option Elab.async false
open MvPolynomial Finset
open Grid (Bi)
open QuadTaylor.Euler
variable {k ι κ : Type} [Field k] {D G : Bi k} {i : Fin 2}
set_option maxHeartbeats 280000
namespace Axis

/-- A nonconstant polynomial has a variable of positive degree. -/
theorem some_axis (h : ¬∃ t, G = C t) : ∃ i, degreeOf i G ≠ 0 := by
  by_contra! bad
  refine h ⟨_,vars_eq_empty_iff_eq_C.mp ?_⟩
  exact Finset.eq_empty_of_forall_notMem fun i hi =>
    (mem_vars_iff_degreeOf_ne_zero.mp hi) (bad i)

/-- The separate degree bounds exclude repeated prime factors. -/
theorem linear_dvd (hn : D ≠ 0) (hd : ∀ j, degreeOf j D ≤ 1)
    (hall : ∀ L, Prime L → L ∣ D → L ∣ G) : D ∣ G := by
  induction D using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ Q hQ => exact hQ.dvd
  | h₃ Q L hQ hL ih =>
    have h (j : Fin 2) : degreeOf j L + degreeOf j Q ≤ 1 := by
      rw [← degreeOf_mul_eq hL.ne_zero hQ]
      exact hd j
    have hlq : ¬ L ∣ Q := by
      obtain ⟨j,hj⟩ := some_axis (G:=L) (by
        rintro ⟨t,rfl⟩
        have ht : t ≠ 0 := fun e => hL.ne_zero (by rw [e,map_zero])
        exact hL.not_isUnit ((isUnit_iff_ne_zero.mpr ht).map C))
      rintro ⟨W,rfl⟩
      have hw : W ≠ 0 := right_ne_zero_of_mul hQ
      have hj' := h j
      rw [degreeOf_mul_eq hL.ne_zero hw] at hj'
      omega
    exact (hL.irreducible.isRelPrime_iff_not_dvd.mpr hlq).mul_dvd
      (hall L hL (dvd_mul_right _ _))
      (ih hQ (fun j => (Nat.le_add_left _ _).trans (h j))
        (fun p hp hpq => hall p hp (dvd_mul_of_dvd_right hpq L)))

def slice (i : Fin 2) (x : k) : Bi k →+* Bi k :=
  eval₂Hom C (fun j => if j=i then C x else «X» j)

theorem slice_degree (P : Bi k) (i j : Fin 2) (x : k) :
    degreeOf j (slice i x P) ≤ if j=i then 0 else degreeOf j P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun d hd => ?_)
  rw [slice,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_two]
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  refine (degreeOf_mul_le ..).trans ?_
  refine (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)).trans ?_
  have h := monomial_le_degreeOf j hd
  fin_cases i <;> fin_cases j <;> simp_all [degreeOf_X_of_ne]

theorem slice_fixed {P : Bi k} (hP : degreeOf i P = 0) (x : k) :
    slice i x P = P := by
  rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d i = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf i hd).trans hP.le)
  rw [slice,eval₂Hom_monomial,monomial_eq,Finsupp.prod_pow,Finsupp.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases he : j=i
  · simp [he,h]
  · simp [he]

theorem slice_affine {P : Bi k} (hP : degreeOf i P ≤ 1) :
    P = slice i 0 P + «X» i * (slice i 1 P - slice i 0 P) := by
  rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := (monomial_le_degreeOf i hd).trans hP
  rw [slice,slice,eval₂Hom_monomial,eval₂Hom_monomial,monomial_eq,
    Finsupp.prod_pow,Finsupp.prod_pow,Finsupp.prod_pow,
    Fin.prod_univ_two,Fin.prod_univ_two,Fin.prod_univ_two]
  rcases (show d i = 0 ∨ d i = 1 by omega) with he | he <;>
    fin_cases i <;> simp_all <;> ring

/-- Homogenized substitution along one axis, replacing s by r+1/s. -/
def shiftAxis (i : Fin 2) (r : k) : Bi k →+ Bi k where
  toFun P := «X» i * slice i 0 P + (1+C r * «X» i) * (slice i 1 P - slice i 0 P)
  map_zero' := by simp
  map_add' P Q := by simp only [map_add]; ring




theorem axis_eval (i : Fin 2) (r : k) (P : Bi k)
    (hp : degreeOf i P ≤ 1) (x : Fin 2 → k) (hr : x i ≠ r) :
    eval (Function.update x i ((x i-r)⁻¹)) (shiftAxis i r P) =
      (x i-r)⁻¹ * eval x P := by
  let y := Function.update x i ((x i-r)⁻¹)
  have hy (t : k) : eval y (slice i t P) = eval x (slice i t P) := by
    have hh : (eval y).comp (slice i t) = (eval x).comp (slice i t) := by
      apply MvPolynomial.ringHom_ext
      · intro s; simp [slice]
      intro j
      by_cases h : j=i
      · simp [slice,h]
      · simp [slice,h,y,Function.update_of_ne]
    exact DFunLike.congr_fun hh P
  have hx : y i = (x i-r)⁻¹ := Function.update_self ..
  have ht : (1+r*(x i-r)⁻¹) = (x i-r)⁻¹ * x i := by
    rw [← mul_inv_cancel₀ (sub_ne_zero.mpr hr), sub_mul]
    ring
  change eval y («X» i * slice i 0 P + (1+C r * «X» i) * (slice i 1 P - slice i 0 P)) = _
  conv_rhs => rw [slice_affine hp]
  simp only [map_add,map_mul,map_one,map_sub,eval_C,eval_X,hx,hy,ht]
  ring

end Axis
open Axis

variable {Γ : Finset ι} {S T v : ι → k} {δ : ι → Polynomial k}
    {R : κ → Bi k} {a b c : κ → ℕ} {γ : Finset κ}




end Aster71.Plane.Cubic.Top
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open MvPolynomial
variable {k : Type} [Field k]
def loom (i : Fin 4) (v : k) : Form k →+* Form k :=
  eval₂Hom C ![«X» 0,«X» 1,C v,«X» i]

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
open Polynomial
variable {K : Type} [Field K]
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
/-- For a factored cubic discriminant, remove the common fixed factor of
its two square-root descriptions before selecting the physical root. -/
theorem RatioAt.of_cubic_factor {F G d «Z» Z' L B : K[X]} {x : K}
    (hn : F≠0) (h₀ : F.eval x=0) (hu : G.eval x≠0) (hG : G.natDegree≤6)
    (hd : d≠0) (he : d*F=(«Z»-Z')*(«Z»+Z'))
    (hg : G=L*(«Z»+Z')-F*Z') (hBd : B∣d) (hBZ : B∣«Z»-Z')
    (hdeg : («Z»-Z').natDegree ≤ B.natDegree+1) : RatioAt F G x := by
  let T := «Z»-Z'
  let V := «Z»+Z'
  have ht : T≠0 := left_ne_zero_of_mul (he ▸ mul_ne_zero hd hn)
  have hV : V.eval x≠0 := by
    intro hv
    apply hu
    rw [hg,eval_sub,eval_mul,eval_mul,h₀,hv,mul_zero,zero_mul,sub_self]
  obtain ⟨d₀,hd₀⟩ := hBd
  obtain ⟨T₀,hT₀⟩ := hBZ
  change T=B*T₀ at hT₀
  change d*F=T*V at he
  have hB : B≠0 := left_ne_zero_of_mul (hd₀ ▸ hd)
  have hT : T₀≠0 := right_ne_zero_of_mul (hT₀ ▸ ht)
  have hD : d₀≠0 := right_ne_zero_of_mul (hd₀ ▸ hd)
  have hstep : d₀*F=T₀*V := by
    apply mul_left_cancel₀ hB
    rw [←mul_assoc,←mul_assoc,←hd₀,←hT₀]
    exact he
  have hTdeg : T₀.natDegree≤1 := by
    change T.natDegree≤B.natDegree+1 at hdeg
    rw [hT₀,natDegree_mul hB hT] at hdeg
    omega
  have hx : T₀.eval x=0 := by
    have h := congrArg (eval x) hstep
    rw [eval_mul,eval_mul,h₀,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hV
  obtain ⟨u,heq⟩ := dvd_iff_isRoot.mpr hx
  have hun : u≠0 := right_ne_zero_of_mul (heq ▸ hT)
  rw [heq,natDegree_mul (X_sub_C_ne_zero x) hun,natDegree_X_sub_C] at hTdeg
  let a := u.coeff 0
  have ha : u=C a := eq_C_of_natDegree_eq_zero (by omega)
  have han : a≠0 := fun e => hun (ha.trans (by rw [e,map_zero]))
  have hdiv : F∣(«X»-C x)*V := by
    refine ⟨d₀*C a⁻¹,?_⟩
    have hE := calc
      C a*((«X»-C x)*V) = T₀*V := by rw [heq,ha]; ring
      _ = d₀*F := hstep.symm
    calc
      («X»-C x)*V = C a⁻¹*(C a*((«X»-C x)*V)) := by
        rw [←mul_assoc,←map_mul,inv_mul_cancel₀ han,map_one,one_mul]
      _ = F*(d₀*C a⁻¹) := by rw [hE]; ring
  refine ⟨hn,h₀,?_,hu,hG⟩
  rw [hg,mul_sub,mul_left_comm _ L,mul_left_comm _ F]
  exact dvd_sub (dvd_mul_of_dvd_right hdiv _) (dvd_mul_right F _)

end Aster71.Plane.QuadTaylor.Singular.Fine
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433]
set_option maxHeartbeats 1550000
set_option maxRecDepth 15000
private theorem two_ne : (2:K)≠0 := by
  simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp (by decide))
private theorem four_ne : (4:K)≠0 := by
  simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp (by decide))

private theorem monic_shape (a b c : K) (ha : a≠0) :
    ∃ r s t u : K, (t≠0 ∨ u≠0) ∧ ∀ F G : K[X],
      (F^2+C r*F*G+C s*G^2)^2+4*(C t*F*G^3+C u*G^4) =
        F^4+C c*(F^3*G)+C b*(F^2*G^2)+C a*(F*G^3) := by
  let r := c/2
  let s := (b-r^2)/2
  let t := (a-2*r*s)/4
  let u := -s^2/4
  have hr : 2*r=c := by dsimp [r]; field_simp [two_ne (K:=K)]
  have hs : r^2+2*s=b := by dsimp [s]; field_simp [two_ne (K:=K)]; ring
  have ht : 2*r*s+4*t=a := by dsimp [t]; field_simp [four_ne (K:=K)]; ring
  have hu : s^2+4*u=0 := by dsimp [u]; field_simp [four_ne (K:=K)]; ring
  have hn : t≠0 ∨ u≠0 := by
    by_contra! hh
    rw [hh.2,mul_zero,add_zero] at hu
    have hs₀ := eq_zero_of_pow_eq_zero hu
    rw [hh.1,hs₀,mul_zero,mul_zero,zero_add] at ht
    exact ha ht.symm
  refine ⟨r,s,t,u,hn,?_⟩
  intro F G
  have hr' := congrArg C hr
  have hs' := congrArg C hs
  have ht' := congrArg C ht
  have hu' := congrArg C hu
  simp only [map_add,map_mul,map_pow,map_ofNat,map_zero] at hr' hs' ht' hu'
  linear_combination (F^3*G)*hr' + (F^2*G^2)*hs' + (F*G^3)*ht' + G^4*hu'

def cubicDisc (a b c d : K) : K[X] := C a*«X»^3+C b*«X»^2+C c*«X»+C d

/-- A cubic pencil has a repeated root whenever its homogenized discriminant
is square. The finite point used for inversion has a nonzero square value. -/
theorem cubic_pencil (a b c d e : K) (ha : a≠0) (he : e≠0) (hd : e^2=d)
    (F G «Z» : K[X]) (hg : G≠0) (hcop : IsCoprime F G)
    (hn : F.derivative*G-F*G.derivative≠0)
    (hZ : «Z»^2 = C a*(F^3*G)+C b*(F^2*G^2)+C c*(F*G^3)+C d*G^4) :
    ∃ w : K, (cubicDisc a b c d).eval w=0 ∧ (cubicDisc a b c d).derivative.eval w=0 := by
  have hd₀ : d≠0 := hd ▸ pow_ne_zero _ he
  have hf : F≠0 := fun h => hn (by simp [h])
  have hn' : G.derivative*F-G*F.derivative≠0 := fun h => hn (by linear_combination -h)
  have hae : a/d≠0 := div_ne_zero ha hd₀
  obtain ⟨r,s,t,u,hr,hform⟩ := monic_shape (a/d) (b/d) (c/d) hae
  let Δ : K[X] := «X»^4+C (c/d)*«X»^3+C (b/d)*«X»^2+C (a/d)*«X»
  have hΔ : Δ=(«X»^2+C r*«X»+C s)^2+4*(C t*«X»+C u) := by
    simpa [Δ] using (hform «X» 1).symm
  have hnorm (x : K) (B : K[X]) : C d⁻¹*(C x*B)=C (x/d)*B := by
    rw [←mul_assoc,←map_mul,div_eq_mul_inv,mul_comm d⁻¹]
  have hp₀ : (C e⁻¹*«Z»)^2=C d⁻¹*«Z»^2 := by rw [mul_pow,←map_pow,inv_pow,hd]
  have hZ' : (C e⁻¹*«Z»)^2 = (G^2+C r*G*F+C s*F^2)^2+4*(C t*G*F^3+C u*F^4) := by
    rw [hp₀,hform G F,hZ,mul_add,mul_add,mul_add,hnorm,hnorm,hnorm,hnorm,
      div_self hd₀,map_one,one_mul]
    ring
  obtain ⟨w,hw,hw'⟩ := quartic_pencil t u r s hr Δ hΔ G F (C e⁻¹*«Z») hf hcop.symm hn' hZ'
  have hEq : w^4+(c/d)*w^3+(b/d)*w^2+(a/d)*w=0 := by
    simpa only [Δ,eval_add,eval_mul,eval_pow,eval_C,eval_X] using hw
  have hDe : 4*w^3+3*(c/d)*w^2+2*(b/d)*w+a/d=0 := by
    unfold Δ at hw'
    simp only [derivative_add,derivative_mul,derivative_pow,derivative_X,derivative_C,
      eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_zero,eval_one,eval_natCast,eval_ofNat,
      zero_mul,one_mul,mul_one,zero_add,add_zero] at hw'
    linear_combination hw'
  have hW : w≠0 := by
    intro hz
    apply hae
    simpa [hz] using hDe
  refine ⟨w⁻¹,?_,?_⟩
  · simp only [cubicDisc,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    have hx : w^4*(a*(w⁻¹)^3+b*(w⁻¹)^2+c*w⁻¹+d)=
        d*(w^4+(c/d)*w^3+(b/d)*w^2+(a/d)*w) := by
      field_simp [hW,hd₀]
      ring
    rw [hEq,mul_zero] at hx
    exact mul_left_cancel₀ (pow_ne_zero 4 hW) (hx.trans (mul_zero _).symm)
  · simp only [cubicDisc,derivative_add,derivative_mul,derivative_pow,derivative_X,derivative_C,
      eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_zero,eval_one,eval_natCast,eval_ofNat,
      zero_mul,mul_one,one_mul,zero_add,add_zero]
    have hx : w^3*(a*(3*(w⁻¹)^2)+b*(2*w⁻¹)+c)=
        d*(4*(w^4+(c/d)*w^3+(b/d)*w^2+(a/d)*w)-w*(4*w^3+3*(c/d)*w^2+2*(b/d)*w+a/d)) := by
      field_simp [hW,hd₀]
      ring
    rw [hEq,hDe,mul_zero,mul_zero,sub_zero,mul_zero] at hx
    apply mul_left_cancel₀ (pow_ne_zero 3 hW)
    rw [mul_zero,←hx]
    ring

end Aster71.Plane.QuadTaylor.Singular
end
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433]

private theorem cubic_translate (a b c d u : K) :
    (cubicDisc a b c d).comp («X»+C u)=
      cubicDisc a (3*a*u+b) (3*a*u^2+2*b*u+c) ((cubicDisc a b c d).eval u) := by
  simp only [cubicDisc,add_comp,mul_comp,pow_comp,C_comp,X_comp,eval_add,eval_mul,eval_C,
    eval_X,eval_pow,map_add,map_mul,map_pow,map_ofNat]
  ring

/-- A nonconstant rational label on a cubic discriminant forces a repeated
root. The shift is any point where the discriminant is a nonzero square. -/
theorem cubic_ratfunc_at (a b c d : K) (ha : a≠0) (u e : K) (he : e≠0)
    (hd : e^2 = (cubicDisc a b c d).eval u)
    (N «Y» : RatFunc K) (ht : ¬IsAlgebraic K N)
    (hN₁ : N.num.natDegree<2130706433) (hN₂ : N.denom.natDegree<2130706433)
    (hY : «Y»^2=aeval N (cubicDisc a b c d)) :
    ∃ w : K, (cubicDisc a b c d).eval w=0 ∧ (cubicDisc a b c d).derivative.eval w=0 := by
  let ψ := algebraMap K[X] (RatFunc K)
  let ι := algebraMap K (RatFunc K)
  let G := N.denom
  let F := N.num-C u*G
  let b₀ := 3*a*u+b
  let c₀ := 3*a*u^2+2*b*u+c
  let d₀ := (cubicDisc a b c d).eval u
  have hW := quartic_wronskian N ht hN₁ hN₂
  have hn : F.derivative*G-F*G.derivative≠0 := by
    intro h
    apply hW
    dsimp only [F] at h
    rw [derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add] at h
    exact (show _ from by dsimp only [G] at h; linear_combination h)
  obtain ⟨L,M,hcop⟩ := N.isCoprime_num_denom
  have hcop' : IsCoprime F G := by
    refine ⟨L,M+L*C u,?_⟩
    dsimp only [F,G]
    linear_combination hcop
  have hG : G≠0 := N.denom_ne_zero
  have hψ : ψ N.num=N*ψ G := (div_eq_iff (RatFunc.algebraMap_ne_zero hG)).mp N.num_div_denom
  have hC (c : K) : ψ (C c)=ι c := RatFunc.algebraMap_C _
  have hF : ψ F = (N-ι u)*ψ G := by
    simp only [F,map_sub,map_mul,hC,hψ]
    ring
  have hY' : «Y»^2=aeval (N-ι u) (cubicDisc a b₀ c₀ d₀) := by
    rw [← cubic_translate a b c d u,aeval_comp,hY]
    congr 1
    simp [ι]
  let Z₀ := C a*(F^3*G)+C b₀*(F^2*G^2)+C c₀*(F*G^3)+C d₀*G^4
  have hz : («Y»*ψ G^2)^2=ψ Z₀ := by
    rw [mul_pow,hY']
    simp only [Z₀,cubicDisc,map_mul,map_add,map_pow,aeval_X,aeval_C,hC,hF]
    ring
  have hi : IsIntegral K[X] ((«Y»*ψ G^2)^2) :=
    IsIntegrallyClosed.isIntegral_iff.mpr ⟨Z₀,hz.symm⟩
  obtain ⟨«Z»,hZ⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0<2) hi
  have heq : «Z»^2=Z₀ := RatFunc.algebraMap_injective K (by rw [map_pow,hZ,hz])
  obtain ⟨w,hw,hw'⟩ := cubic_pencil a b₀ c₀ d₀ e ha he hd F G «Z» hG hcop' hn heq
  have htr : (cubicDisc a b c d).comp («X»+C u) = cubicDisc a b₀ c₀ d₀ := cubic_translate a b c d u
  have h₁ := congrArg (eval w) htr
  have h₂ := congrArg (fun p : K[X] => p.derivative.eval w) htr
  rw [eval_comp,eval_add,eval_X,eval_C,hw] at h₁
  rw [derivative_comp,derivative_add,derivative_X,derivative_C,add_zero,one_mul,
    eval_comp,eval_add,eval_X,eval_C,hw'] at h₂
  exact ⟨w+u,h₁,h₂⟩

end Aster71.Plane.QuadTaylor.Singular
