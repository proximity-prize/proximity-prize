import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareMass6407

-- Source unit NativePlaceGeneralPoleNative6407.lean
section UnitOfNativePlaceGeneralPoleNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open B6407ProfileTowerMinors B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3500
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun e => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem native_shifted_quotient_nonzero {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (q r : K[X])
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    nativeShiftedQuotient S q r≠0 := by
  have z := mapped_native_shifted_minor S (planeMap q) (planeMap r) (planeMap Ndom)
    (nativeShiftedQuotient S q r) Mn (by rw [←map_pow,q2]) (by rw [←map_pow,r2]) rfl
  intro zz
  simp only [zz,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at z
  exact nz _ (mt (comp_X_sq_eq_zero_iff _).mp p0) z.symm

theorem shifted_mixture_of_extension {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (qn : q≠0) (bn : D.gj 1≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (i : I) (hi : 2≤ D.k i) (cap : D.k i≤3) (x : L) (ix : x=jK (BinaryIRSProfile.domain i)) :
    let V := ext (planeValue S+planeMap (C (D.y i)))
    let P := ext (planeMap (p+q*C (D.y i)))
    let Q := ext (planeMap q)
    let R := ext (planeMap (r+q*(C (D.y i))^2))
    (R=0 ∨ 2≤ ord x R) ∧
    (V≠0 → ord x V≤0 → (P=0 ∨ 3≤2*ord x P+ord x V) ∧
      (1≤2*ord x Q+ord x V) ∧ (R=0 ∨ 5≤2*ord x R+ord x V)) := by
  let x₀ := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let V := planeValue S+planeMap y
  let P := planeMap (p+q*y)
  let Q := planeMap q
  let R := planeMap (r+q*y^2)
  have localOrd (u : E) (un : u≠0) : ord x (ext u)=ord x₀ u := by
    rw [ix,ord_extend jK x₀ u un]
  have regular : ext R=0 ∨ 2≤ ord x (ext R) := by
    rw [ix]
    apply extended_order_at_least x₀ R 2
    have gr := native_high_shifted_r_order_two i hi bn p q r p2 q2 r2
    exact gr.imp (by intro z; change planeMap (r+q*y^2)=0; rw [z,map_zero])
      (by intro h; change (2:ℤ)≤ ord x₀ (planeMap (r+q*y^2)); rw [ord_algebraMap]; exact_mod_cast h)
  refine ⟨regular,?_⟩
  intro vn _
  change ext V≠0 at vn
  have Vn : V≠0 := fun z => vn (by rw [z,map_zero])
  obtain ⟨ap,mq,br⟩ := native_high_shifted_three_wronskians S i hi cap bn p q r qn p2 q2 r2 Vn
  change (ext P=0 ∨ 3≤2*ord x (ext P)+ord x (ext V)) ∧
    (1≤2*ord x (ext Q)+ord x (ext V)) ∧
    (ext R=0 ∨ 5≤2*ord x (ext R)+ord x (ext V))
  refine ⟨?_,?_,?_⟩
  · change P=0 ∨ 3≤2*ord x₀ P+ord x₀ V at ap
    rcases ap with z|l
    · exact Or.inl (by rw [z,map_zero])
    by_cases z : P=0
    · exact Or.inl (by rw [z,map_zero])
    exact Or.inr (by rw [localOrd P z,localOrd V Vn]; exact l)
  · rw [localOrd Q (nz _ qn),localOrd V Vn]
    exact mq
  · change R=0 ∨ 5≤2*ord x₀ R+ord x₀ V at br
    rcases br with z|l
    · exact Or.inl (by rw [z,map_zero])
    by_cases z : R=0
    · exact Or.inl (by rw [z,map_zero])
    exact Or.inr (by rw [localOrd R z,localOrd V Vn]; exact l)

theorem shifted_mixture_three41 {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (qn : q≠0) (bn : D.gj 1≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (i : I) (hi : 2≤ D.k i) (cap : D.k i=3) (x : L) (ix : x=jK (BinaryIRSProfile.domain i)) :
    let V := ext (planeValue S+planeMap (C (D.y i)))
    let P := ext (planeMap (p+q*C (D.y i)))
    let Q := ext (planeMap q)
    let R := ext (planeMap (r+q*(C (D.y i))^2))
    (R=0 ∨ 2≤ ord x R) ∧
    (V≠0 → ord x V≤0 → (P=0 ∨ 7≤2*ord x P+ord x V) ∧
      (5≤2*ord x Q+ord x V) ∧ (R=0 ∨ 9≤2*ord x R+ord x V)) := by
  let x₀ := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let V := planeValue S+planeMap y
  let P := planeMap (p+q*y)
  let Q := planeMap q
  let R := planeMap (r+q*y^2)
  have localOrd (u : E) (un : u≠0) : ord x (ext u)=ord x₀ u := by
    rw [ix,ord_extend jK x₀ u un]
  have regular : ext R=0 ∨ 2≤ ord x (ext R) := by
    rw [ix]
    apply extended_order_at_least x₀ R 2
    have gr := native_high_shifted_r_order_two i hi bn p q r p2 q2 r2
    exact gr.imp (by intro z; change planeMap (r+q*y^2)=0; rw [z,map_zero])
      (by intro h; change (2:ℤ)≤ ord x₀ (planeMap (r+q*y^2)); rw [ord_algebraMap]; exact_mod_cast h)
  refine ⟨regular,?_⟩
  intro vn _
  change ext V≠0 at vn
  have Vn : V≠0 := fun z => vn (by rw [z,map_zero])
  obtain ⟨ap,mq,br⟩ := native_high_shifted_three_wronskians_three S i cap bn p q r qn p2 q2 r2 Vn
  change (ext P=0 ∨ 7≤2*ord x (ext P)+ord x (ext V)) ∧
    (5≤2*ord x (ext Q)+ord x (ext V)) ∧
    (ext R=0 ∨ 9≤2*ord x (ext R)+ord x (ext V))
  refine ⟨?_,?_,?_⟩
  · change P=0 ∨ 7≤2*ord x₀ P+ord x₀ V at ap
    rcases ap with z|l
    · exact Or.inl (by rw [z,map_zero])
    by_cases z : P=0
    · exact Or.inl (by rw [z,map_zero])
    exact Or.inr (by rw [localOrd P z,localOrd V Vn]; exact l)
  · rw [localOrd Q (nz _ qn),localOrd V Vn]
    exact mq
  · change R=0 ∨ 9≤2*ord x₀ R+ord x₀ V at br
    rcases br with z|l
    · exact Or.inl (by rw [z,map_zero])
    by_cases z : R=0
    · exact Or.inl (by rw [z,map_zero])
    exact Or.inr (by rw [localOrd R z,localOrd V Vn]; exact l)

theorem translated_sums {F : Type*} [Field F] [CharP F 2] (q p r v y : F) :
    q*(v+y)+(p+q*y)=q*v+p ∧
    (p+q*y)^2+q*(r+q*y^2)=p^2+q*r ∧
    (r+q*y^2)+q*(v+y)^2=r+q*v^2 := by
  constructor
  · linear_combination (q*y)*CharTwo.two_eq_zero (R:=F)
  constructor
  · rw [add_pow_char _ _ 2,mul_pow]
    linear_combination (q^2*y^2)*CharTwo.two_eq_zero (R:=F)
  · rw [add_pow_char _ _ 2]
    linear_combination (q*y^2)*CharTwo.two_eq_zero (R:=F)

private theorem low_odd_bound (x : L) (f O : G) (fn : f≠0) (On : O≠0)
    (fd : rationalDerivative f=O^2) (e : ℤ) (e01 : e=0 ∨ e=1)
    (lower : -e≤ ord x f) : -e≤ ord x O := by
  have fdn : rationalDerivative f≠0 := fd.symm ▸ pow_ne_zero _ On
  have d := rational_derivative_lower_of_bound x fn fdn (-e) lower
  rw [fd,ord_pow x On] at d
  change -e-(-e)%2≤2*ord x O at d
  rcases e01 with z|z <;> omega

/-- The geometric product D_s·E/q has finite poles only at actual low
domain points, with at most four orders at each such point. -/
theorem native_general_differentiated_place_three41 {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (Ds : nativeDifferentiatedProduct D q≠0) (i : I) (hk3 : D.k i=3) (x : L) (ix : x=jK (BinaryIRSProfile.domain i)) :
    1≤ ord x (ext (nativeDifferentiatedProduct D q*nativeShiftedQuotient S q r)) := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let v := ext (planeValue S)
  let P := ext (planeMap p)
  let Q := ext (planeMap q)
  let B := ext (planeMap r)
  let M := ext (planeMap Ndom)
  let f := ext (nativeBetaCoefficient D)
  let O := ext (rationalOdd (nativeBetaCoefficient D))
  let R₀ := ext R
  let lam := ext (planeMap (C (Ndom.coeff 1)))
  let k₀ := ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2
  let k := ext k₀
  let U := ext (nativeShiftedQuotient S q r)
  have an : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bn' : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have qn' : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have Mn' : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have ln : lam≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have ku : (planeMap Ndom)^2*k₀=(planeMap p)^2+planeMap q*planeMap r := by
    unfold k₀
    rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  have kn₀ : k₀≠0 := by
    have form := mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) k₀
      (by rw [←map_pow,p2]) (by rw [←map_pow,q2]) (by rw [←map_pow,r2]) ku
    intro z
    simp only [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at form
    exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)))
      (nz _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)) form.symm
  have kn : k≠0 := (_root_.map_ne_zero ext).mpr kn₀
  have Un : U≠0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero S p0 q r q2 r2)
  have DsEq : rationalDerivative (Q*O)=ext (nativeDifferentiatedProduct D q) := by
    dsimp only [Q,O,nativeDifferentiatedProduct]
    rw [←map_mul,rationalDerivative_extend]
  have ds : rationalDerivative (Q*O)≠0 := DsEq.symm ▸ (_root_.map_ne_zero ext).mpr Ds
  have On : O≠0 := fun z => ds (by rw [z,mul_zero,general_derivative_zero])
  have ksq : M^2*k=P^2+Q*B := by
    simpa only [M,k,P,Q,B,map_mul,map_add,map_pow] using congrArg ext ku
  have usq : M^2*U=B+Q*v^2 := by
    have b : ((planeMap Ndom)^2)*nativeShiftedQuotient S q r=planeMap r+planeMap q*(planeValue S)^2 := by
      unfold nativeShiftedQuotient
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext b
  have fEq : f=a*b/M := by
    dsimp only [f,a,b,M,nativeBetaCoefficient]
    rw [map_div₀,map_mul,map_mul]
  have fd : rationalDerivative f=O^2 := by
    dsimp only [f,O]
    rw [rationalDerivative_extend]
    exact map_pow ext _ _
  have fn : f≠0 := fEq.symm ▸ div_ne_zero (mul_ne_zero an bn') Mn'
  have fdn : rationalDerivative f≠0 := fd.symm ▸ pow_ne_zero _ On
  have md : rationalDerivative M=lam := by
    dsimp only [M,lam]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
  have l0 : ord x lam=0 := extended_constant_order x _
  have qr : Q^2=lam*f+M*O^2 := by
    have abEq : a*b=M*f := by rw [fEq,mul_comm M,div_mul_cancel₀ _ Mn']
    have u : rationalDerivative (a*b)=Q^2 := by
      dsimp only [a,b,Q]
      rw [←map_mul,rationalDerivative_extend,←map_mul,rationalDerivative_algebraMap,←q2,map_pow,map_pow]
    rw [←u,abEq,rationalDerivative_mul,md,fd]
  have com : rationalDerivative k₀=nativeDifferentiatedProduct D q*R^2 :=
    (native_general_companion S p q r p2 q2 r2 R T norm).2.2
  have kd : rationalDerivative k=rationalDerivative (Q*O)*R₀^2 := by
    dsimp only [k]
    rw [rationalDerivative_extend]
    change ext (rationalDerivative k₀)=_
    rw [com,map_mul,map_pow,←DsEq]
  obtain ⟨gamma,gamma4,line⟩ := native_normalized_plane_fourth S p q p2 q2 R T norm
  let g := ext (planeMap (C gamma))
  have gn : g≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr
    (fun z => locator_structure.2.1 (by rw [←gamma4,z,zero_pow (by decide)]))))
  have g0 : ord x g=0 := extended_constant_order x _
  have lin : Q*v+P=M*a*(g*R₀)^2 := by
    simpa only [Q,v,P,M,a,g,R₀,map_add,map_mul,map_pow] using congrArg ext line
  have a0 : 0≤ ord x a := by dsimp only [a]; rw [extended_polynomial_order]; positivity
  have b0 : 0≤ ord x b := by dsimp only [b]; rw [extended_polynomial_order]; positivity
  have p0' : 0≤ ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have q0 : 0≤ ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have bW : 0≤ ord x B := by dsimp only [B]; rw [extended_polynomial_order]; positivity
  have fDegreeOrder : ord x f=ord x a+ord x b-ord x M := by
    rw [fEq,ord_div x (mul_ne_zero an bn') Mn',ord_mul x an bn']
  rw [map_mul,←DsEq]
  have hi : 2≤ D.k i := by omega
  have mo : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
  have b3 : 3≤ ord x b := by
    dsimp only [b]
    rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
    have h := (le_rootMultiplicity_iff bn).mpr (B6407HighThreeProfile.native_middle_contact i)
    change 2*D.k i-3≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at h
    omega
  have f2 : 2≤ ord x f := by rw [fDegreeOrder,mo]; omega
  have o1 : 1≤ ord x O := by
    have hd := rational_derivative_lower_of_bound x fn fdn 2 f2
    rw [fd,ord_pow x On] at hd
    change 2≤2*ord x O at hd
    omega
  have q1 : 1≤ ord x Q := by
    have fa : 2≤ ord x (lam*f) := by rw [ord_mul x ln fn,l0]; omega
    have fb : 3≤ ord x (M*O^2) := by
      rw [ord_mul x Mn' (pow_ne_zero _ On), ord_pow x On,mo]
      omega
    have bound := general_ord_add_lower x (qr ▸ pow_ne_zero 2 qn') (Or.inr fa) (Or.inr fb)
    rw [←qr,ord_pow x qn'] at bound
    omega
  let yy := C (D.y i)
  let V := ext (planeValue S+planeMap yy)
  let P₀ := ext (planeMap (p+q*yy))
  let B₀ := ext (planeMap (r+q*yy^2))
  have b1 : 1≤ ord x b := by
    dsimp only [b]
    rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
    have e := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site i hi)
    omega
  have O0 : 0≤ ord x O := by
    have raw : 0≤ ord x f := by rw [fDegreeOrder,mo]; linarith only [a0,b1]
    have hd := rational_derivative_lower_of_bound x fn fdn 0 raw
    rw [fd,ord_pow x On] at hd
    change 0≤2*ord x O at hd
    linarith only [hd]
  have Vdef : V=v+ext (planeMap yy) := by
    simp only [V,v,map_add]
  have Pdef : P₀=P+Q*ext (planeMap yy) := by
    simp only [P₀,P,Q,map_add,map_mul]
  have Bdef : B₀=B+Q*(ext (planeMap yy))^2 := by
    simp only [B₀,B,Q,map_add,map_mul,map_pow]
  obtain ⟨c₁,c₂,c₃⟩ := translated_sums Q P B v (ext (planeMap yy))
  have lp : Q*V+P₀=M*a*(g*R₀)^2 := by
    rw [Vdef,Pdef,c₁]
    exact lin
  have kp : M^2*k=P₀^2+Q*B₀ := by
    rw [Pdef,Bdef,c₂]
    exact ksq
  have up : M^2*U=B₀+Q*V^2 := by
    rw [Bdef,Vdef,c₃]
    exact usq
  obtain ⟨rg,three⟩ := shifted_mixture_three41 S p q r qn bn p2 q2 r2 i hi hk3 x ix
  exact general_pole_high_three x an bn' qn' Mn' gn ln kn Un g0 l0 ds lp kp kd up
    fEq qr mo a0 b1 q1 o1 rg three

theorem native_general_differentiated_place {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (Ds : nativeDifferentiatedProduct D q≠0) (cap : ∀ i,D.k i≤3) (x : L) :
    -4*squarePolarAllowance D x≤ ord x (ext (nativeDifferentiatedProduct D q*nativeShiftedQuotient S q r)) := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let v := ext (planeValue S)
  let P := ext (planeMap p)
  let Q := ext (planeMap q)
  let B := ext (planeMap r)
  let M := ext (planeMap Ndom)
  let f := ext (nativeBetaCoefficient D)
  let O := ext (rationalOdd (nativeBetaCoefficient D))
  let R₀ := ext R
  let lam := ext (planeMap (C (Ndom.coeff 1)))
  let k₀ := ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2
  let k := ext k₀
  let U := ext (nativeShiftedQuotient S q r)
  have an : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bn' : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have qn' : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have Mn' : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have ln : lam≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have ku : (planeMap Ndom)^2*k₀=(planeMap p)^2+planeMap q*planeMap r := by
    unfold k₀
    rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  have kn₀ : k₀≠0 := by
    have form := mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) k₀
      (by rw [←map_pow,p2]) (by rw [←map_pow,q2]) (by rw [←map_pow,r2]) ku
    intro z
    simp only [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at form
    exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)))
      (nz _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)) form.symm
  have kn : k≠0 := (_root_.map_ne_zero ext).mpr kn₀
  have Un : U≠0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero S p0 q r q2 r2)
  have DsEq : rationalDerivative (Q*O)=ext (nativeDifferentiatedProduct D q) := by
    dsimp only [Q,O,nativeDifferentiatedProduct]
    rw [←map_mul,rationalDerivative_extend]
  have ds : rationalDerivative (Q*O)≠0 := DsEq.symm ▸ (_root_.map_ne_zero ext).mpr Ds
  have On : O≠0 := fun z => ds (by rw [z,mul_zero,general_derivative_zero])
  have ksq : M^2*k=P^2+Q*B := by
    simpa only [M,k,P,Q,B,map_mul,map_add,map_pow] using congrArg ext ku
  have usq : M^2*U=B+Q*v^2 := by
    have b : ((planeMap Ndom)^2)*nativeShiftedQuotient S q r=planeMap r+planeMap q*(planeValue S)^2 := by
      unfold nativeShiftedQuotient
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext b
  have fEq : f=a*b/M := by
    dsimp only [f,a,b,M,nativeBetaCoefficient]
    rw [map_div₀,map_mul,map_mul]
  have fd : rationalDerivative f=O^2 := by
    dsimp only [f,O]
    rw [rationalDerivative_extend]
    exact map_pow ext _ _
  have fn : f≠0 := fEq.symm ▸ div_ne_zero (mul_ne_zero an bn') Mn'
  have fdn : rationalDerivative f≠0 := fd.symm ▸ pow_ne_zero _ On
  have md : rationalDerivative M=lam := by
    dsimp only [M,lam]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
  have l0 : ord x lam=0 := extended_constant_order x _
  have qr : Q^2=lam*f+M*O^2 := by
    have abEq : a*b=M*f := by rw [fEq,mul_comm M,div_mul_cancel₀ _ Mn']
    have u : rationalDerivative (a*b)=Q^2 := by
      dsimp only [a,b,Q]
      rw [←map_mul,rationalDerivative_extend,←map_mul,rationalDerivative_algebraMap,←q2,map_pow,map_pow]
    rw [←u,abEq,rationalDerivative_mul,md,fd]
  have com : rationalDerivative k₀=nativeDifferentiatedProduct D q*R^2 :=
    (native_general_companion S p q r p2 q2 r2 R T norm).2.2
  have kd : rationalDerivative k=rationalDerivative (Q*O)*R₀^2 := by
    dsimp only [k]
    rw [rationalDerivative_extend]
    change ext (rationalDerivative k₀)=_
    rw [com,map_mul,map_pow,←DsEq]
  obtain ⟨gamma,gamma4,line⟩ := native_normalized_plane_fourth S p q p2 q2 R T norm
  let g := ext (planeMap (C gamma))
  have gn : g≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr
    (fun z => locator_structure.2.1 (by rw [←gamma4,z,zero_pow (by decide)]))))
  have g0 : ord x g=0 := extended_constant_order x _
  have lin : Q*v+P=M*a*(g*R₀)^2 := by
    simpa only [Q,v,P,M,a,g,R₀,map_add,map_mul,map_pow] using congrArg ext line
  have a0 : 0≤ ord x a := by dsimp only [a]; rw [extended_polynomial_order]; positivity
  have b0 : 0≤ ord x b := by dsimp only [b]; rw [extended_polynomial_order]; positivity
  have p0' : 0≤ ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have q0 : 0≤ ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have bW : 0≤ ord x B := by dsimp only [B]; rw [extended_polynomial_order]; positivity
  have fDegreeOrder : ord x f=ord x a+ord x b-ord x M := by
    rw [fEq,ord_div x (mul_ne_zero an bn') Mn',ord_mul x an bn']
  rw [map_mul,←DsEq]
  have pP : 0≤ ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
  have qP : 0≤ ord x (Q^2*v) := polynomial_product_regular S 2 1 q q2 x
  have bP : 0≤ ord x (B^2*v) := polynomial_product_regular S 1 0 r r2 x
  have areg : rationalDerivative (a*v)=0 ∨ 0≤ ord x (rationalDerivative (a*v)) :=
    Or.inr (coefficient_derivative_regular S 2 x)
  have breg : rationalDerivative (b*v)=0 ∨ 0≤ ord x (rationalDerivative (b*v)) :=
    Or.inr (coefficient_derivative_regular S 1 x)
  have off (e : ℤ) (e01 : e=0 ∨ e=1) (mo : ord x M=e) (allow : squarePolarAllowance D x=e) :
      -4*squarePolarAllowance D x≤ ord x (rationalDerivative (Q*O)*U) := by
    rw [allow]
    have lower : -e≤ ord x f := by
      rw [fDegreeOrder,mo]
      linarith only [a0,b0]
    exact general_pole_off_high (a:=a) (b:=b) (p:=P) (q:=Q) (r:=B) (v:=v) (M:=M)
      (f:=f) (O:=O) (g:=g) (R:=R₀) (k:=k) (U:=U)
      x an bn' qn' Mn' gn kn Un g0 ds lin ksq kd usq fEq fd e mo e01 a0 b0 p0' q0 bW
      (low_odd_bound x f O fn On fd e e01 lower) pP qP bP areg breg
  by_cases site : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := site
    have mo : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
    by_cases hi : 2≤ D.k i
    · have allow : squarePolarAllowance D x=0 := by
        unfold squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨z,mz,eq⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain z)=x at eq
        have zi := BinaryIRSProfile.domain.injective ((jK).injective (eq.trans ix))
        have bad := (Finset.mem_filter.mp mz).2
        rw [zi] at bad
        omega
      rw [allow]
      let yy := C (D.y i)
      let V := ext (planeValue S+planeMap yy)
      let P₀ := ext (planeMap (p+q*yy))
      let B₀ := ext (planeMap (r+q*yy^2))
      have b1 : 1≤ ord x b := by
        dsimp only [b]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        have e := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site i hi)
        omega
      have O0 : 0≤ ord x O := by
        have raw : 0≤ ord x f := by rw [fDegreeOrder,mo]; linarith only [a0,b1]
        have hd := rational_derivative_lower_of_bound x fn fdn 0 raw
        rw [fd,ord_pow x On] at hd
        change 0≤2*ord x O at hd
        linarith only [hd]
      have Vdef : V=v+ext (planeMap yy) := by
        simp only [V,v,map_add]
      have Pdef : P₀=P+Q*ext (planeMap yy) := by
        simp only [P₀,P,Q,map_add,map_mul]
      have Bdef : B₀=B+Q*(ext (planeMap yy))^2 := by
        simp only [B₀,B,Q,map_add,map_mul,map_pow]
      obtain ⟨c₁,c₂,c₃⟩ := translated_sums Q P B v (ext (planeMap yy))
      have lp : Q*V+P₀=M*a*(g*R₀)^2 := by
        rw [Vdef,Pdef,c₁]
        exact lin
      have kp : M^2*k=P₀^2+Q*B₀ := by
        rw [Pdef,Bdef,c₂]
        exact ksq
      have up : M^2*U=B₀+Q*V^2 := by
        rw [Bdef,Vdef,c₃]
        exact usq
      obtain ⟨rg,three⟩ := shifted_mixture_of_extension S p q r qn bn p2 q2 r2 i hi (cap i) x ix
      simpa only [mul_zero] using general_pole_high x an bn' qn' Mn' gn ln kn Un g0 l0 ds lp kp kd up
        fEq qr mo a0 b1 q0 O0 rg three
    · have allow : squarePolarAllowance D x=1 := by
        unfold squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      exact off 1 (Or.inr rfl) mo allow
  · have mo := square_polar_order_locator_exterior x site
    have allow : squarePolarAllowance D x=0 := by
      unfold squarePolarAllowance
      apply if_neg
      intro hx
      obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hx
      exact site ⟨i,eq.symm⟩
    exact off 0 (Or.inl rfl) mo allow


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceGeneralPoleNative6407

-- Source unit NativePlaceGeneralPolarMassLocal6407.lean
section UnitOfNativePlaceGeneralPolarMassLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

theorem general_determinant_order_off_high (x : F) {p q r v M k : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0) (det : M^2*k=p^2+q*r)
    (p0 : 0≤ ord x p) (q0 : 0≤ ord x q) (r0 : 0≤ ord x r)
    (p2v : 0≤ ord x (p^2*v)) (q2v : 0≤ ord x (q^2*v)) (r2v : 0≤ ord x (r^2*v)) :
    max 0 (-ord x v)-2*ord x M≤ ord x k := by
  let m := max 0 (-ord x v)
  have p2 : p^2=0 ∨ m≤ ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    by_cases pole : 0> ord x v
    · have vn : v≠0 := fun e => by rw [e,general_ord_zero] at pole; omega
      rw [ord_mul x (pow_ne_zero _ z) vn] at p2v
      refine Or.inr ?_
      unfold m
      rw [max_eq_right (by omega)]
      omega
    · right
      unfold m
      rw [max_eq_left (by omega),ord_pow x z]
      simp only [Nat.cast_ofNat]
      omega
  have qr : q*r=0 ∨ m≤ ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    by_cases pole : 0> ord x v
    · have vn : v≠0 := fun e => by rw [e,general_ord_zero] at pole; omega
      rw [ord_mul x (pow_ne_zero _ qn) vn,ord_pow x qn] at q2v
      rw [ord_mul x (pow_ne_zero _ z) vn,ord_pow x z] at r2v
      right
      unfold m
      rw [max_eq_right (by omega),ord_mul x qn z]
      omega
    · right
      unfold m
      rw [max_eq_left (by omega),ord_mul x qn z]
      omega
  have kmin := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) p2 qr
  rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn] at kmin
  change m-2*ord x M≤ ord x k
  omega

theorem general_determinant_order_high (x : F) {p q r V M k : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0) (det : M^2*k=p^2+q*r) (me : ord x M=1)
    (q0 : 0≤ ord x q) (p1 : p=0 ∨ 1≤ ord x p) (r2 : r=0 ∨ 2≤ ord x r)
    (mixed : V≠0 → ord x V≤0 →
      (p=0 ∨ 3≤2*ord x p+ord x V) ∧ (1≤2*ord x q+ord x V) ∧
      (r=0 ∨ 5≤2*ord x r+ord x V)) :
    0≤ ord x k ∧ (V≠0 → ord x V≤0 → 1-ord x V≤ ord x k) := by
  have cost (m : ℤ) (pB : p=0 ∨ m+2≤2*ord x p)
      (rB : r=0 ∨ m+2≤ ord x q+ord x r) : m≤ ord x k := by
    have p2 : p^2=0 ∨ m+2≤ ord x (p^2) := by
      by_cases z : p=0
      · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
      rw [ord_pow x z]
      exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
    have rb : q*r=0 ∨ m+2≤ ord x (q*r) := by
      by_cases z : r=0
      · exact Or.inl (by rw [z,mul_zero])
      rw [ord_mul x qn z]
      exact Or.inr (rB.resolve_left z)
    have h := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) p2 rb
    rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,me] at h
    omega
  refine ⟨cost 0 (p1.imp_right (by omega)) (r2.imp_right (by omega)),?_⟩
  intro vn vo
  obtain ⟨pB,qB,rB⟩ := mixed vn vo
  exact cost (1-ord x V) (pB.imp_right (by omega)) (rB.imp_right (by omega))

/-- Cost of the polar divisor off the high nodes, including the two
denominator orders at low original sites. -/
theorem general_polar_mass_off_high (x : F) {p q r v M J k : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0)
    (line : M*J=q*v+p) (det : M^2*k=p^2+q*r)
    (e : ℤ) (e0 : 0≤ e) (me : ord x M=e)
    (p0 : 0≤ ord x p) (q0 : 0≤ ord x q) (r0 : 0≤ ord x r)
    (p2v : 0≤ ord x (p^2*v)) (q2v : 0≤ ord x (q^2*v)) (r2v : 0≤ ord x (r^2*v)) :
    2*max 0 (-ord x J)≤ ord x k+4*e := by
  let m := max 0 (-ord x v)
  let θ := ord x q
  have m0 : 0≤ m := le_max_left _ _
  have vBound : -m≤ ord x v := by have h := le_max_right (0:ℤ) (-ord x v); omega
  have qV : q*v=0 ∨ θ-m≤ ord x (q*v) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (by unfold θ; omega)
  have kmin := general_determinant_order_off_high x qn Mn kn det p0 q0 r0 p2v q2v r2v
  change m-2*ord x M≤ ord x k at kmin
  rw [me] at kmin
  by_cases jz : J=0
  · rw [jz,general_ord_zero,neg_zero,max_self,mul_zero]
    omega
  have jmin := general_ord_add_lower x (line ▸ mul_ne_zero Mn jz) qV (Or.inr p0)
  rw [←line,ord_mul x Mn jz,me] at jmin
  have q2 : m≤2*θ := by
    by_cases pole : 0> ord x v
    · have vn : v≠0 := fun e => by rw [e,general_ord_zero] at pole; omega
      rw [ord_mul x (pow_ne_zero _ qn) vn,ord_pow x qn] at q2v
      unfold m θ
      rw [max_eq_right (by omega)]
      omega
    · unfold m θ
      rw [max_eq_left (by omega)]
      omega
  by_cases pole : 0> ord x J
  · rw [max_eq_right (by omega)]
    rcases le_total (θ-m) 0 with z|z
    · rw [min_eq_left z] at jmin
      omega
    · rw [min_eq_right z] at jmin
      omega
  · rw [max_eq_left (by omega),mul_zero]
    omega

/-- No low-site allowance is needed at a high original point. -/
theorem general_polar_mass_high (x : F) {p q r V M J k : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0)
    (line : M*J=q*V+p) (det : M^2*k=p^2+q*r) (me : ord x M=1)
    (q0 : 0≤ ord x q) (p1 : p=0 ∨ 1≤ ord x p) (r2 : r=0 ∨ 2≤ ord x r)
    (mixed : V≠0 → ord x V≤0 →
      (p=0 ∨ 3≤2*ord x p+ord x V) ∧ (1≤2*ord x q+ord x V) ∧
      (r=0 ∨ 5≤2*ord x r+ord x V)) :
    2*max 0 (-ord x J)≤ ord x k := by
  let m := -ord x V
  have p2min : p^2=0 ∨ 2≤ ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    rw [ord_pow x z]
    exact Or.inr (by have p := p1.resolve_left z; omega)
  have qr2min : q*r=0 ∨ 2≤ ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (by have r := r2.resolve_left z; omega)
  have knn := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) p2min qr2min
  rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,me] at knn
  by_cases jz : J=0
  · rw [jz,general_ord_zero,neg_zero,max_self,mul_zero]
    omega
  have close (h : V=0 ∨ 1≤ ord x V) : 0≤ ord x J := by
    have qV : q*V=0 ∨ 1≤ ord x (q*V) := by
      by_cases z : V=0
      · exact Or.inl (by rw [z,mul_zero])
      rw [ord_mul x qn z]
      exact Or.inr (by have h := h.resolve_left z; omega)
    have o := general_ord_add_lower x (line ▸ mul_ne_zero Mn jz) qV p1
    rw [min_self,←line,ord_mul x Mn jz,me] at o
    omega
  by_cases e : V=0 ∨ 1≤ ord x V
  · rw [max_eq_left (by have h := close e; omega),mul_zero]
    omega
  have Vn : V≠0 := fun z => e (Or.inl z)
  have v0 : ord x V≤0 := by by_contra! h; exact e (Or.inr (by omega))
  obtain ⟨pp,qq,rr⟩ := mixed Vn v0
  have vm : ord x V= -m := by simp only [m,neg_neg]
  rw [vm] at pp qq rr
  have pmin : p^2=0 ∨ m+3≤ ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    rw [ord_pow x z]
    exact Or.inr (by have p := pp.resolve_left z; omega)
  have qrmin : q*r=0 ∨ m+3≤ ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (by have r := rr.resolve_left z; omega)
  have kk := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pmin qrmin
  rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,me] at kk
  have qV : q*V=0 ∨ ord x q-m≤ ord x (q*V) := by
    rw [ord_mul x qn Vn,vm]
    exact Or.inr (by omega)
  have jj := general_ord_add_lower x (line ▸ mul_ne_zero Mn jz) qV p1
  rw [←line,ord_mul x Mn jz,me] at jj
  by_cases pole : ord x J<0
  · rw [max_eq_right (by omega)]
    have g : ord x q-m≤1 := by
      by_contra! contr
      rw [min_eq_right contr.le] at jj
      omega
    rw [min_eq_left g] at jj
    omega
  · rw [max_eq_left (by omega),mul_zero]
    omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceGeneralPolarMassLocal6407
