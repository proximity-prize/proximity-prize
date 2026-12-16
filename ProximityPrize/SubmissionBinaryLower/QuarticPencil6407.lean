import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorRootCount6407
import Mathlib.RingTheory.EuclideanDomain
set_option Elab.async false

-- merged module ZeroMiddleDenominator6407
section Merged_ZeroMiddleDenominator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

open Polynomial B6407ExteriorHasse
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

/-- The received congruences kill the second-order operator globally. -/
theorem operator_zero {I : Type*} [Fintype I] (x : I↪K) (y : I→ K)
    (a c M κ : K[X]) (hκ : hasseDeriv 2 M=κ*M.derivative)
    (kDeg : κ.natDegree≤0)
    (localCube : ∀ i,(X-C (x i))^3∣a*(C (y i))^4+c)
    (dom : ∀ i,M.eval (x i)=0)
    (degree : 2*a.natDegree+M.natDegree+c.natDegree<4*Fintype.card I) :
    op a κ (M*c)=0 := by
  classical
  let u (i : I) := X-C (x i)
  have atNode (i : I) : (u i)^4∣op a κ (M*c) := by
    have Md : u i∣M := dvd_iff_isRoot.mpr (dom i)
    have mult : (u i)^4∣M*(a*(C (y i))^4+c) := by
      rw [show (u i)^4=u i*(u i)^3 by ring]
      exact mul_dvd_mul Md (localCube i)
    have kill := op_fourth_dvd a κ (u i) _ mult
    rw [show M*(a*(C (y i))^4+c)=(C (y i))^4*(a*M)+M*c by ring,
      op_add,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),op_aM _ _ _ hκ,
      mul_zero,zero_add] at kill
    exact kill
  have prod : (∏ i : I,(u i)^4)∣op a κ (M*c) := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ diff
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e => diff (x.injective e))))).pow
    · intro i _
      exact atNode i
  by_contra nonzero
  have dg := natDegree_le_of_dvd prod nonzero
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at dg
  simp only [u,natDegree_pow,natDegree_X_sub_C,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at dg
  have bd := op_degree a κ (M*c) _ (M.natDegree+c.natDegree) le_rfl kDeg natDegree_mul_le
  omega

/-- The operator identity gives a divisibility in the original integral
coefficient ring after testing it over a larger field. -/
theorem dvd_of_mapped_op {R : Type*} [CommRing R] (j : R→+*K) (inj : Function.Injective j)
    (a c M κ : R[X])
    (kill : op (a.map j) (κ.map j) ((M*c).map j)=0) :
    a∣a.derivative^2*(M*c) := by
  let b := a*hasseDeriv 2 (M*c)+(a.derivative+κ*a)*(M*c).derivative+
    (hasseDeriv 2 a+κ*a.derivative)*(M*c)
  have eq : (a*b+a.derivative^2*(M*c)).map j=0 := by
    unfold b
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      ←hasseDeriv_map,←derivative_map]
    rw [Polynomial.map_mul] at kill
    unfold op at kill
    linear_combination kill
  have o : a*b+a.derivative^2*(M*c)=0 := (Polynomial.map_injective j inj)
    (eq.trans (Polynomial.map_zero j).symm)
  exact ⟨-b,by linear_combination o⟩

theorem operator_dvd {R I : Type*} [CommRing R] [IsDomain R] [CharP R 2] [Fintype I]
    (x : I↪R) (y : I→ R) (a c M κ : R[X]) (hκ : hasseDeriv 2 M=κ*M.derivative)
    (kDeg : κ.natDegree≤0)
    (localCube : ∀ i,(X-C (x i))^3∣a*(C (y i))^4+c)
    (dom : ∀ i,M.eval (x i)=0)
    (degree : 2*a.natDegree+M.natDegree+c.natDegree<4*Fintype.card I) :
    a∣a.derivative^2*(M*c) := by
  let j := algebraMap R (FractionRing R)
  have ji : Function.Injective j := IsFractionRing.injective _ _
  letI : CharP (FractionRing R) 2 := charP_of_injective_ringHom ji 2
  let x' : I↪FractionRing R := ⟨j ∘ x,ji.comp x.injective⟩
  have kd : hasseDeriv 2 (M.map j)=(κ.map j)*(M.map j).derivative := by
    rw [hasseDeriv_map,hκ,Polynomial.map_mul,derivative_map]
  have dc (i : I) : (X-C (x' i))^3∣(a.map j)*(C (j (y i)))^4+c.map j := by
    have h := map_dvd (Polynomial.mapRingHom j) (localCube i)
    simpa only [x',Function.Embedding.coeFn_mk,Function.comp_apply,Polynomial.coe_mapRingHom,
      Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_C,
      Polynomial.map_X] using h
  have dm (i : I) : (M.map j).eval (x' i)=0 := by
    change (M.map j).eval (j (x i))=0
    simp [eval_map_apply,dom]
  have sz : 2*(a.map j).natDegree+(M.map j).natDegree+(c.map j).natDegree<4*Fintype.card I := by
    simpa only [natDegree_map_eq_of_injective ji] using degree
  apply dvd_of_mapped_op j ji a c M κ
  rw [Polynomial.map_mul]
  exact operator_zero x' (j ∘ y) (a.map j) (c.map j) (M.map j) (κ.map j) kd
    (natDegree_map_le.trans kDeg) dc dm sz

/-- A flat discarded gcd contributes twice to spatial degree wherever the
reduced denominator has roots outside the common divisor with c. -/
theorem reduced_bound_of_dvd {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R[X]] (g d c M : R[X]) (gn : g≠0) (dn : d≠0)
    (flat : g.derivative=0) (simple : IsRelPrime d d.derivative) (away : IsRelPrime d M)
    (da : g*d∣(g*d).derivative^2*(M*c)) :
    ∃ e : R[X], e≠0 ∧ e∣d ∧ e∣c ∧ 3*d.natDegree≤(g*d).natDegree+2*e.natDegree := by
  let a := g*d
  change a∣a.derivative^2*(M*c) at da
  have ad : a.derivative=g*d.derivative := by
    unfold a
    rw [derivative_mul,flat,zero_mul,zero_add]
  rw [ad,show (g*d.derivative)^2*(M*c)=g*((g*c)*(d.derivative^2*M)) by ring] at da
  have div : d∣(g*c)*(d.derivative^2*M) := (mul_dvd_mul_iff_left gn).mp da
  have cd : d∣g*c := ((show IsRelPrime d (d.derivative^2) by rw [pow_two]; exact simple.mul_right simple).mul_right away).dvd_of_dvd_mul_right div
  let e := gcd d c
  obtain ⟨v,w,dv,cw,rel⟩ := extract_gcd d c
  change d=e*v at dv
  change c=e*w at cw
  have en : e≠0 := fun h => dn (by rw [dv,h,zero_mul])
  have vn : v≠0 := fun h => dn (by rw [dv,h,mul_zero])
  have cw' := cd
  rw [dv,cw,show g*(e*w)=e*(g*w) by ring] at cw'
  have vgw : v∣g*w := (mul_dvd_mul_iff_left en).mp cw'
  have vcp : IsRelPrime v w := gcd_isUnit_iff_isRelPrime.mp rel
  obtain ⟨g',gg⟩ := vcp.dvd_of_dvd_mul_right vgw
  have vd : v∣d := ⟨e,by rw [dv,mul_comm]⟩
  have sep : IsRelPrime v v.derivative := by
    intro h hv hd
    apply simple (hv.trans vd)
    rw [dv,derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hd _)
  have gg' := congrArg derivative gg
  rw [flat,derivative_mul] at gg'
  have ms : v∣v.derivative*g' := by
    refine ⟨-g'.derivative,?_⟩
    linear_combination -gg'
  have vd' : v∣g' := sep.dvd_of_dvd_mul_left ms
  have sq : v^2∣g := by
    rw [gg,pow_two]
    exact mul_dvd_mul_left v vd'
  have deg := natDegree_le_of_dvd sq gn
  rw [natDegree_pow] at deg
  refine ⟨e,en,gcd_dvd_left d c,gcd_dvd_right d c,?_⟩
  rw [natDegree_mul gn dn]
  change 3*d.natDegree≤ g.natDegree+d.natDegree+2*e.natDegree
  have redDeg : d.natDegree=e.natDegree+v.natDegree := by rw [dv,natDegree_mul en vn]
  omega

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

end Merged_ZeroMiddleDenominator6407

-- merged module QuarticPencil6407
section Merged_QuarticPencil6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]

noncomputable def numerator (a b c d p : R[X]) : R[X] := a*p^4+b*p^2*d^2+c*d^4

theorem numerator_degree (a b c d p : R[X]) (W w e : ℕ) (hw : 1≤ w) (hW : 5*w-1≤ W)
    (ad : a.natDegree≤ W-(5*w-1)) (bd : b.natDegree≤ W-(3*w-1))
    (cd : c.natDegree≤ W-(w-1)) (dd : d.natDegree≤ e) (pd : p.natDegree≤ w+e) :
    (numerator a b c d p).natDegree≤ W-(w-1)+4*e := by
  have p4 := natDegree_pow_le_of_le 4 pd
  have p2 := natDegree_pow_le_of_le 2 pd
  have d4 := natDegree_pow_le_of_le 4 dd
  have d2 := natDegree_pow_le_of_le 2 dd
  have fi : (a*p^4).natDegree≤ W-(w-1)+4*e := natDegree_mul_le.trans (by omega)
  have sec : (b*p^2*d^2).natDegree≤ W-(w-1)+4*e := by
    have h : (b*p^2).natDegree≤ b.natDegree+(p^2).natDegree := natDegree_mul_le
    exact natDegree_mul_le.trans (by omega)
  have th : (c*d^4).natDegree≤ W-(w-1)+4*e := natDegree_mul_le.trans (by omega)
  unfold numerator
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le fi sec)) th)

theorem local_load (a b c d p : R[X]) (x y : R) (m : ℕ) (hm : m≤3)
    (fit : p.eval x=d.eval x*y)
    (root : (X-C x)^m∣a*(C y)^4+b*(C y)^2+c)
    (high : 2< m → b.eval x=0) :
    (X-C x)^m∣numerator a b c d p := by
  let ℓ := X-C x
  let v := p-d*C y
  have vd : ℓ∣v := dvd_iff_isRoot.mpr (by simp [IsRoot,v,fit])
  have pp : p=d*C y+v := by unfold v; ring
  have q2 : (d*C y+v)^2=(d*C y)^2+v^2 := add_pow_char _ _ 2
  have q4 : (d*C y+v)^4=(d*C y)^4+v^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,q2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  have e : numerator a b c d p=
      d^4*(a*(C y)^4+b*(C y)^2+c)+a*v^4+(b*v^2)*d^2 := by
    unfold numerator
    rw [pp,q2,q4]
    ring
  have f4 : ℓ^m∣v^4 := (pow_dvd_pow _ (by omega : m≤4)).trans (pow_dvd_pow_of_dvd vd _)
  have mid : ℓ^m∣b*v^2 := by
    by_cases small : m≤2
    · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ small).trans (pow_dvd_pow_of_dvd vd _)) _
    · have ee : m=3 := by omega
      rw [ee,show ℓ^3=ℓ*ℓ^2 by ring]
      exact mul_dvd_mul (dvd_iff_isRoot.mpr (high (by omega))) (pow_dvd_pow_of_dvd vd _)
  rw [e]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right root _) (dvd_mul_of_dvd_right f4 _))
    (dvd_mul_of_dvd_left mid _)

theorem numerator_zero {I : Type*} [Fintype I] (x : I↪R)
    (distinct : ∀ i j : I,i≠j → IsUnit (x i-x j))
    (a b c d p : R[X]) (W : ℕ) (cap : (numerator a b c d p).natDegree≤ W)
    (sites : Finset I) (m : I→ℕ)
    (load : W<∑ i∈sites,m i)
    (powers : ∀ i∈sites,(X-C (x i))^(m i)∣numerator a b c d p) :
    numerator a b c d p=0 := by
  classical
  have div : (∏ i∈sites,(X-C (x i))^(m i))∣numerator a b c d p := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj ne
      exact (isCoprime_X_sub_C_of_isUnit_sub (distinct i j ne)).pow
    · exact powers
  by_contra hz
  have q := natDegree_le_of_dvd div hz
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at q
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at q
  exact (Nat.not_le_of_gt load) (q.trans cap)

private theorem derivative_sq (p : R[X]) : (p^2).derivative=0 := by
  rw [pow_two,derivative_mul,mul_comm p p.derivative]
  exact CharTwo.add_self_eq_zero _

private theorem derivative_four (p : R[X]) : (p^4).derivative=0 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,derivative_sq]

theorem numerator_derivative (a b c d p : R[X]) :
    (numerator a b c d p).derivative=numerator a.derivative b.derivative c.derivative d p := by
  unfold numerator
  simp only [derivative_add,derivative_mul,derivative_four,derivative_sq,mul_zero,add_zero]

theorem rational_root {L : Type*} [Field L] (j : R[X]→+*L) (a b c d p : R[X])
    (dn : j d≠0) (van : numerator a b c d p=0) :
    j a*(j p/j d)^4+j b*(j p/j d)^2+j c=0 ∧
    j a.derivative*(j p/j d)^4+j b.derivative*(j p/j d)^2+j c.derivative=0 := by
  have point (A B C : R[X]) (v : numerator A B C d p=0) :
      j A*(j p/j d)^4+j B*(j p/j d)^2+j C=0 := by
    have ev := congrArg j v
    simp only [numerator,map_add,map_mul,map_pow,map_zero] at ev
    field_simp [dn]
    linear_combination ev
  refine ⟨point a b c van,point _ _ _ ?_⟩
  have der := congrArg derivative van
  rwa [numerator_derivative,derivative_zero] at der

end ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil

end Merged_QuarticPencil6407
