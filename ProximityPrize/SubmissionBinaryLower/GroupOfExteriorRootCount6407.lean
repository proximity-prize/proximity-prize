import Mathlib.Algebra.Polynomial.HasseDeriv
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearDivisibility6407
import Mathlib.FieldTheory.Separable

-- Source unit ExteriorSimpleRoots6407.lean
section UnitOfExteriorSimpleRoots6407
set_option Elab.async false

-- merged module ExteriorHasse6407
section Merged_ExteriorHasse6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

theorem hasse2_mul (P Q : K[X]) :
    hasseDeriv 2 (P*Q)=hasseDeriv 2 P*Q+P.derivative*Q.derivative+P*hasseDeriv 2 Q := by
  rw [hasseDeriv_mul]
  have e : Finset.antidiagonal 2={(0,2),(1,1),(2,0)} := by decide
  rw [e]
  simp [hasseDeriv_zero,hasseDeriv_one] <;> ring

theorem derivative_square (P : K[X]) : (P^2).derivative=0 := by
  rw [pow_two, derivative_mul, mul_comm (derivative P) P]
  exact CharTwo.add_self_eq_zero _

theorem hasse2_square (P : K[X]) : hasseDeriv 2 (P^2)=(P.derivative)^2 := by
  rw [pow_two,hasse2_mul]
  have htwo : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  linear_combination htwo*P*hasseDeriv 2 P

theorem derivative_fourth (P : K[X]) : (P^4).derivative=0 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,derivative_square]

theorem hasse2_fourth (P : K[X]) : hasseDeriv 2 (P^4)=0 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,hasse2_square,derivative_square]
  simp

/-- Polynomial numerator of the second-order Hasse condition applied to
the quotient with spatial denominator a. -/
noncomputable def op (a κ J : K[X]) : K[X] :=
  a^2*hasseDeriv 2 J+(a*a.derivative+κ*a^2)*J.derivative+
    (a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative)*J

theorem op_add (a κ U V : K[X]) : op a κ (U+V)=op a κ U+op a κ V := by
  unfold op
  rw [map_add,derivative_add]
  ring

theorem op_mul_flat (a κ U V : K[X]) (d : U.derivative=0) (h : hasseDeriv 2 U=0) :
    op a κ (U*V)=U*op a κ V := by
  unfold op
  simp only [hasse2_mul,derivative_mul,d,h,zero_mul,zero_add]
  ring

theorem op_fourth_dvd (a κ U V : K[X]) (h : U^4∣V) : U^4∣op a κ V := by
  obtain ⟨Q,e⟩ := h
  rw [e,op_mul_flat a κ _ _ (derivative_fourth U) (hasse2_fourth U)]
  exact dvd_mul_right _ _

theorem op_aM (a κ M : K[X]) (h : hasseDeriv 2 M=κ*M.derivative) :
    op a κ (a*M)=0 := by
  unfold op
  rw [hasse2_mul,derivative_mul,h]
  have htwo : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  linear_combination htwo*(a^2*hasseDeriv 2 a*M+a^2*a.derivative*M.derivative+
    κ*a^2*a.derivative*M+a*a.derivative^2*M+κ*a^3*M.derivative)

theorem op_eval_at_root (a κ J : K[X]) (x : K) (hx : a.eval x=0) :
    (op a κ J).eval x=(a.derivative.eval x)^2*J.eval x := by
  simp [op,hx]

theorem op_degree (a κ J : K[X]) (T D : ℕ)
    (ha : a.natDegree≤ T) (hk : κ.natDegree≤0) (hJ : J.natDegree≤ D) :
    (op a κ J).natDegree≤2*T+D := by
  have ad := (natDegree_derivative_le a).trans (Nat.sub_le _ _) |>.trans ha
  have hd := (natDegree_hasseDeriv_le a 2).trans (Nat.sub_le _ _) |>.trans ha
  have jd := (natDegree_derivative_le J).trans (Nat.sub_le _ _) |>.trans hJ
  have jh := (natDegree_hasseDeriv_le J 2).trans (Nat.sub_le _ _) |>.trans hJ
  have a2 := natDegree_pow_le_of_le 2 ha
  have k2 : (κ*a^2).natDegree≤2*T := natDegree_mul_le.trans (by omega)
  have ka : (κ*a*a.derivative).natDegree≤2*T := by
    have aa : (κ*a).natDegree≤ T := natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by omega)
  have mul1 : (a*a.derivative).natDegree≤2*T := natDegree_mul_le.trans (by omega)
  have mul2 : (a*hasseDeriv 2 a).natDegree≤2*T := natDegree_mul_le.trans (by omega)
  have dg1 : (a*a.derivative+κ*a^2).natDegree≤2*T := (natDegree_add_le _ _).trans (max_le mul1 k2)
  have dg2 : (a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative).natDegree≤2*T := by
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le mul2 (natDegree_pow_le_of_le 2 ad))) ka
  have q1 : (a^2*hasseDeriv 2 J).natDegree≤2*T+D := natDegree_mul_le.trans (by omega)
  have q2 : ((a*a.derivative+κ*a^2)*J.derivative).natDegree≤2*T+D := natDegree_mul_le.trans (by omega)
  have q3 : ((a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative)*J).natDegree≤2*T+D :=
    natDegree_mul_le.trans (by omega)
  unfold op
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le q1 q2)) q3)

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

end Merged_ExteriorHasse6407

-- merged module ExteriorDivisibility6407
section Merged_ExteriorDivisibility6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

theorem square_dvd_of_root_derivative_zero (δ : K[X]) (x : K)
    (root : δ.eval x=0) (flat : δ.derivative=0) :
    (X-C x)^2∣δ := by
  obtain ⟨p,h⟩ := dvd_iff_isRoot.mpr (show IsRoot δ x from root)
  have dd := congrArg (fun q : K[X] => q.eval x) flat
  rw [h,derivative_mul] at dd
  have pz : p.eval x=0 := by simpa using dd
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot p x from pz)
  refine ⟨q,?_⟩
  rw [h,hq,pow_two,mul_assoc]

theorem on_plane_cube (a b c δ B : K[X]) (x y : K)
    (plane : B.eval x=δ.eval x*y) (xb : b.eval x=0)
    (root : (X-C x)^3∣a*(C y)^4+b*(C y)^2+c) :
    (X-C x)^3∣a*B^4+δ^2*(b*B^2+c*δ^2) := by
  let ℓ := X-C x
  let q := B-δ*C y
  have q0 : q.eval x=0 := by simp [q,plane]
  have dq : ℓ∣q := dvd_iff_isRoot.mpr (show IsRoot q x from q0)
  have db : ℓ∣b := dvd_iff_isRoot.mpr (show IsRoot b x from xb)
  have B_eq : B=δ*C y+q := by unfold q; ring
  have δtwo : (δ*C y+q)^2=(δ*C y)^2+q^2 := add_pow_char _ _ 2
  have δfour : (δ*C y+q)^4=(δ*C y)^4+q^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,δtwo,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  have eq : a*B^4+δ^2*(b*B^2+c*δ^2)=
      δ^4*(a*(C y)^4+b*(C y)^2+c)+a*q^4+δ^2*(b*q^2) := by
    rw [B_eq,δtwo,δfour]
    ring
  have cubeB : ℓ^3∣b*q^2 := by
    rw [show ℓ^3=ℓ*ℓ^2 by ring]
    exact mul_dvd_mul db (pow_dvd_pow_of_dvd dq _)
  rw [eq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right root _)
    (dvd_mul_of_dvd_right ((pow_dvd_pow ℓ (by decide : 3≤4)).trans (pow_dvd_pow_of_dvd dq 4)) _))
    (dvd_mul_of_dvd_right cubeB _)

theorem op_plane (a b c δ B M κ : K[X]) (hκ : hasseDeriv 2 M=κ*M.derivative)
    (δflat : δ.derivative=0) :
    op a κ (M*(a*B^4+δ^2*(b*B^2+c*δ^2)))=
      δ^2*op a κ (M*(b*B^2+c*δ^2)) := by
  have eq : M*(a*B^4+δ^2*(b*B^2+c*δ^2))=
      B^4*(a*M)+δ^2*(M*(b*B^2+c*δ^2)) := by ring
  have flat : hasseDeriv 2 (δ^2)=0 := by rw [hasse2_square,δflat]; simp
  rw [eq,op_add,op_mul_flat _ _ (B^4) _ (derivative_fourth B) (hasse2_fourth B),op_aM a κ M hκ,
    mul_zero,zero_add,op_mul_flat _ _ (δ^2) _ (derivative_square δ) flat]

theorem op_local_dvd (a b c δ B M κ : K[X]) (hκ : hasseDeriv 2 M=κ*M.derivative)
    (δflat : δ.derivative=0) (x y : K) (dom : M.eval x=0)
    (plane : B.eval x=δ.eval x*y) (xb : b.eval x=0)
    (root : (X-C x)^3∣a*(C y)^4+b*(C y)^2+c) :
    (X-C x)^4∣op a κ (M*(b*B^2+c*δ^2)) := by
  let ℓ := X-C x
  have Md : ℓ∣M := dvd_iff_isRoot.mpr (show IsRoot M x from dom)
  by_cases ndz : δ.eval x=0
  · have Bz : B.eval x=0 := by simp [plane,ndz]
    have Bd : ℓ∣B := dvd_iff_isRoot.mpr (show IsRoot B x from Bz)
    have bd : ℓ∣b := dvd_iff_isRoot.mpr (show IsRoot b x from xb)
    have hd1 : ℓ^3∣b*B^2 := by
      rw [show ℓ^3=ℓ*ℓ^2 by ring]
      exact mul_dvd_mul bd (pow_dvd_pow_of_dvd Bd 2)
    have hd2 : ℓ^3∣c*δ^2 := by
      apply dvd_mul_of_dvd_right
      apply (pow_dvd_pow ℓ (by decide : 3≤4)).trans
      rw [show ℓ^4=(ℓ^2)^2 by ring]
      exact pow_dvd_pow_of_dvd (square_dvd_of_root_derivative_zero δ x ndz δflat) 2
    apply op_fourth_dvd
    rw [show ℓ^4=ℓ*ℓ^3 by ring]
    exact mul_dvd_mul Md (dvd_add hd1 hd2)
  · have cop : IsCoprime ℓ δ := (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
      (fun h => ndz (dvd_iff_isRoot.mp h))
    have ml : ℓ^4∣M*(a*B^4+δ^2*(b*B^2+c*δ^2)) := by
      rw [show ℓ^4=ℓ*ℓ^3 by ring]
      exact mul_dvd_mul Md (on_plane_cube a b c δ B x y plane xb root)
    have dd := op_fourth_dvd a κ ℓ _ ml
    rw [op_plane a b c δ B M κ hκ δflat] at dd
    exact (show IsCoprime (ℓ^4) (δ^2) from cop.pow).dvd_of_dvd_mul_left dd

/-- The elementary global closure through the uniform weight band. All supplied
plane sites contribute four spatial roots, including zeros of the syzygy
denominator. The degree budget comes from the native syzygy estimates. -/
theorem op_zero_band (a b c δ B M κ : K[X]) (hκ : hasseDeriv 2 M=κ*M.derivative)
    (δflat : δ.derivative=0) (good : Finset K) (y : K→ K) (l e : ℕ)
    (count : good.card+l=2097152) (low : e+2*l≤537845)
    (aDeg : a.natDegree≤268925) (bDeg : b.natDegree≤2366075) (cDeg : c.natDegree≤4463225)
    (δDeg : δ.natDegree≤ e) (BDeg : B.natDegree≤1048575+e)
    (MDeg : M.natDegree≤2097152) (kDeg : κ.natDegree≤0)
    (dom : ∀ x∈good,M.eval x=0)
    (plane : ∀ x∈good,B.eval x=δ.eval x*y x)
    (xb : ∀ x∈good,b.eval x=0)
    (cube : ∀ x∈good,(X-C x)^3∣a*(C (y x))^4+b*(C (y x))^2+c) :
    op a κ (M*(b*B^2+c*δ^2))=0 := by
  let P := op a κ (M*(b*B^2+c*δ^2))
  have dB := natDegree_pow_le_of_le 2 BDeg
  have dδ := natDegree_pow_le_of_le 2 δDeg
  have bB : (b*B^2).natDegree≤4463225+2*e := natDegree_mul_le.trans (by omega)
  have cδ : (c*δ^2).natDegree≤4463225+2*e := natDegree_mul_le.trans (by omega)
  have H : (b*B^2+c*δ^2).natDegree≤4463225+2*e := (natDegree_add_le _ _).trans (max_le bB cδ)
  have MH : (M*(b*B^2+c*δ^2)).natDegree≤6560377+2*e := natDegree_mul_le.trans (by omega)
  have budget : P.natDegree≤2*268925+(6560377+2*e) := op_degree a κ _ _ _ aDeg kDeg MH
  have prod : (∏ x∈good,(X-C x)^4)∣P := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ z _ diff
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr diff))).pow
    · intro x hx
      exact op_local_dvd a b c δ B M κ hκ δflat x (y x) (dom x hx) (plane x hx) (xb x hx) (cube x hx)
  by_contra ne
  have d := natDegree_le_of_dvd prod ne
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at d
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,Finset.sum_const,nsmul_eq_mul] at d
  norm_num at d
  omega

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

end Merged_ExteriorDivisibility6407

-- merged module ExteriorSimpleRoots6407
section Merged_ExteriorSimpleRoots6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

theorem derivative_comp_square (P : K[X]) : (P.comp (X^2)).derivative=0 := by
  rw [derivative_comp,derivative_square,zero_mul]

theorem syzygy_numerator_derivative (b c : K[X]) :
    (b.comp (X^2)+X*c.comp (X^2)).derivative=c.comp (X^2) := by
  rw [derivative_add,derivative_mul,derivative_comp_square,derivative_comp_square,
    derivative_X,one_mul,mul_zero,add_zero,zero_add]

theorem no_joint_syzygy_zero (p b c : K[X])
    (primitive : ∀ z : K,¬(p.eval z=0 ∧ b.eval z=0 ∧ c.eval z=0)) :
    let δ := p.comp (X^2)
    let B := b.comp (X^2)+X*c.comp (X^2)
    ∀ x,δ.eval x=0 → B.eval x=0 → B.derivative.eval x≠0 := by
  intro δ B x d hb hb'
  have hC : (c.comp (X^2)).eval x=0 := by rwa [syzygy_numerator_derivative] at hb'
  have hB : (b.comp (X^2)).eval x=0 := by simpa [B,hC] using hb
  exact primitive (x^2) ⟨by simpa [δ,eval_comp] using d,by simpa [eval_comp] using hB,
    by simpa [eval_comp] using hC⟩

theorem denominator_nonzero_at_simple_root (a b c δ B p₀ p₁ p₂ : K[X])
    (x : K) (a0 : a.eval x=0) (ad : a.derivative.eval x≠0)
    (offContent : ¬(b.eval x=0 ∧ c.eval x=0))
    (prim : δ.eval x=0 → B.eval x=0 → B.derivative.eval x≠0)
    (sa : (a*B).derivative=δ*p₀) (sb : (b*B).derivative=δ*p₁) (sc : (c*B).derivative=δ*p₂) :
    δ.eval x≠0 := by
  intro dz
  have va := congrArg (fun q : K[X] => q.eval x) sa
  have bz : B.eval x=0 := by
    simp only [derivative_mul,eval_add,eval_mul,a0,zero_mul,add_zero,dz] at va
    exact (mul_eq_zero.mp va).resolve_left ad
  have vanishes (g pg : K[X]) (s : (g*B).derivative=δ*pg) : g.eval x=0 := by
    have e := congrArg (fun q : K[X] => q.eval x) s
    simp only [derivative_mul,eval_add,eval_mul,bz,dz,mul_zero,zero_mul,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_right (prim dz bz)
  exact offContent ⟨vanishes b p₁ sb,vanishes c p₂ sc⟩

theorem exterior_quadratic (a b c δ B M κ : K[X]) (x : K)
    (opZero : op a κ (M*(b*B^2+c*δ^2))=0)
    (a0 : a.eval x=0) (ad : a.derivative.eval x≠0)
    (outside : M.eval x≠0) (denom : δ.eval x≠0)
    (offContent : ¬(b.eval x=0 ∧ c.eval x=0)) :
    b.eval x≠0 ∧ b.eval x*(B.eval x/δ.eval x)^2+c.eval x=0 := by
  have e := op_eval_at_root a κ (M*(b*B^2+c*δ^2)) x a0
  rw [opZero,eval_zero,eval_mul] at e
  have h := (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ ad)
  have h' := (mul_eq_zero.mp h).resolve_left outside
  simp only [eval_add,eval_mul,eval_pow] at h'
  have eq : b.eval x*(B.eval x/δ.eval x)^2+c.eval x=0 := by
    field_simp
    linear_combination h'
  refine ⟨?_,eq⟩
  intro z
  exact offContent ⟨z,by simpa [z] using eq⟩

/-- The slope-free value at the chosen exterior ordinate follows from the
same syzygy whenever the slope fibre vanishes there. -/
theorem exterior_slope_free {ι : Type*} [Fintype ι]
    (h p : ι→ K[X]) (ex : ι→ℕ) (δ B : K[X]) (x : K) (denom : δ.eval x≠0)
    (syzygy : ∀ i,(h i*B).derivative=δ*p i)
    (slope : (∑ i,(h i).eval x*(B.eval x/δ.eval x)^(ex i))=0) :
    (∑ i,((p i).eval x+(h i).derivative.eval x*(B.eval x/δ.eval x))*
      (B.eval x/δ.eval x)^(ex i))=0 := by
  have rel (i : ι) :
      (p i).eval x+(h i).derivative.eval x*(B.eval x/δ.eval x)=
        (B.derivative.eval x/δ.eval x)*(h i).eval x := by
    have e := congrArg (fun q : K[X] => q.eval x) (syzygy i)
    simp only [derivative_mul,eval_add,eval_mul] at e
    field_simp
    have htwo : (2:K)=0 := CharP.cast_eq_zero _ 2
    linear_combination -e+htwo*((h i).derivative.eval x*B.eval x)
  simp_rw [rel,mul_assoc,←Finset.mul_sum,slope,mul_zero]

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

end Merged_ExteriorSimpleRoots6407
end UnitOfExteriorSimpleRoots6407

-- Source unit ExteriorRootCount6407.lean
section UnitOfExteriorRootCount6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

open Polynomial B6407ScaledShearPullback B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

theorem flat_roots_card (g : K[X]) (gn : g≠0) (flat : g.derivative=0) :
    g.roots.toFinset.card≤ g.natDegree/2 := by
  have prod : (∏ x∈g.roots.toFinset,(X-C x)^2)∣g := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ z _ ne
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow
    · intro x hx
      have root := (mem_roots gn).mp (Multiset.mem_toFinset.mp hx)
      exact square_dvd_of_root_derivative_zero g x root flat
  have deg := natDegree_le_of_dvd prod gn
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at deg
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at deg
  omega

theorem denominator_factor (a : K[X]) (an : a≠0) :
    ∃ g : K[X],g≠0 ∧ g.derivative=0 ∧ g*denominator a=a := by
  let d := denominator a
  let g := EuclideanDomain.gcd a a.derivative
  have ga : g∣a := EuclideanDomain.gcd_dvd_left _ _
  have gn : g≠0 := fun z => an (by simpa [z] using ga)
  have fact : g*d=a := EuclideanDomain.mul_div_cancel' gn ga
  obtain ⟨dn,rel⟩ := denominator_nonzero_and_relation a an
  have df : d*a.derivative=d.derivative*a := rel
  have dg := congrArg derivative fact
  rw [derivative_mul] at dg
  have flat : g.derivative=0 := by
    have zero : g.derivative*d*d=0 := by
      have e : d.derivative*(g*d)=d.derivative*a := congrArg (d.derivative * ·) fact
      linear_combination d*dg+df-e
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right dn)).resolve_right dn)
  exact ⟨g,gn,flat,fact⟩

theorem simple_roots_of_factorization (a D g d : K[X]) (an : a≠0) (Dn : D≠0)
    (gn : g≠0) (dn : d≠0) (flat : g.derivative=0) (fact : g*d=a) (cop : IsCoprime d d.derivative)
    (T H : ℕ) (aDeg : a.natDegree≤ T) (DDeg : D.natDegree≤ H)
    (split : d.Splits) :
    ∃ S : Finset K,d.natDegree-(T-d.natDegree)/2-H≤ S.card ∧
      ∀ x∈S,a.eval x=0 ∧ a.derivative.eval x≠0 ∧ D.eval x≠0 := by
  have gt : g.natDegree≤ T-d.natDegree := by
    have e := congrArg natDegree fact
    rw [natDegree_mul gn (show d≠0 from dn)] at e
    omega
  have dsep : d.Separable := cop
  have dcard : d.roots.toFinset.card=d.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots dsep)]
    exact split.natDegree_eq_card_roots.symm
  let bad := g.roots.toFinset∪D.roots.toFinset
  let S := d.roots.toFinset \ bad
  have badg := (flat_roots_card _ gn flat).trans (Nat.div_le_div_right gt)
  have badD := (Multiset.toFinset_card_le D.roots).trans ((card_roots' _).trans DDeg)
  have boundBad : bad.card≤(T-d.natDegree)/2+H :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add badg badD)
  have covering : d.roots.toFinset⊆S∪bad := by
    intro x hx
    by_cases hb : x∈bad
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hb⟩)
  have count := (Finset.card_le_card covering).trans (Finset.card_union_le _ _)
  rw [dcard] at count
  refine ⟨S,?_,?_⟩
  · change d.natDegree-(T-d.natDegree)/2-H≤ S.card
    omega
  intro x hx
  obtain ⟨dr,notBad⟩ := Finset.mem_sdiff.mp hx
  have dx : d.eval x=0 := (mem_roots dn).mp (Multiset.mem_toFinset.mp dr)
  have gx : g.eval x≠0 := fun h => notBad (Finset.mem_union_left _
    (Multiset.mem_toFinset.mpr ((mem_roots gn).mpr h)))
  have Dnz : D.eval x≠0 := fun h => notBad (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((mem_roots Dn).mpr h)))
  have dp : d.derivative.eval x≠0 := by
    intro z
    obtain ⟨P,Q,e⟩ := cop
    have ev := congrArg (fun u : K[X] => u.eval x) e
    change (P*d+Q*d.derivative).eval x=(1:K[X]).eval x at ev
    simpa [dx,z] using ev
  refine ⟨?_,?_,Dnz⟩
  · rw [←fact,eval_mul,dx,mul_zero]
  · rw [←fact,derivative_mul,flat,zero_mul,zero_add,eval_mul]
    exact mul_ne_zero gx dp


end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse
end UnitOfExteriorRootCount6407
