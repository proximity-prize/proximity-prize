import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPolarMass6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralTPoleLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem native_quartic_at_scalar (D : KerD45Data) (y : K) :
    D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0 := by
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  simp [eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem quartic_translate_unchanged {F : Type*} [Field F] [CharP F 2] (a b c v y : F) :
    a*(v+y)^4+b*(v+y)^2+(a*y^4+b*y^2+c)=a*v^4+b*v^2+c := by
  have fourth : (v+y)^4=v^4+y^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  rw [fourth,add_pow_char _ _ 2]
  linear_combination (a*y^4+b*y^2)*CharTwo.two_eq_zero (R:=F)

/-- The companion and fourth-power pole budgets at every geometric point
of the actual quartic. -/
theorem native_general_companion_places {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (x : L) :
    let a := ext (planeMap (D.gj 2))
    let j := ext (nativePolarQuotient S p q)
    let k := ext (nativeDeterminantValue p q r)
    let u := ext (nativeShiftedQuotient S q r)
    let low := squarePolarAllowance D x
    (-4*low≤ord x k+max 0 (-ord x j)+ord x u ∧
      2*max 0 (-ord x (ext T))≤2*ord x k+ord x a+6*low) := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let c := ext (planeMap (D.gj 0))
  let v := ext (planeValue S)
  let P := ext (planeMap p)
  let Q := ext (planeMap q)
  let B := ext (planeMap r)
  let M := ext (planeMap Ndom)
  let H := ext ((D.f1.map planeMap).eval (planeValue S))
  let k := ext (nativeDeterminantValue p q r)
  let J := ext (nativePolarQuotient S p q)
  let U := ext (nativeShiftedQuotient S q r)
  let R₀ := ext R
  let T₀ := ext T
  let low := squarePolarAllowance D x
  have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have qN : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have mN : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have kN : k≠0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero S p q r p2 q2 r2)
  have uN : U≠0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero S p0 q r q2 r2)
  have tN : T₀≠0 := (_root_.map_ne_zero ext).mpr Tn
  have Lder : rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))) := by
    dsimp only [M]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
  have md : rationalDerivative M≠0 := Lder.symm ▸
    (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have unit : ord x (rationalDerivative M)=0 := by rw [Lder,extended_constant_order]
  have eq : H/a=M^3*R₀^4+M^4*T₀^4 := by
    simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
  have form : H=a*v^4+b*v^2+c := by
    have e := (mapped_native_contact_forms S).1
    have Q : (D.f1.map planeMap).eval (planeValue S)=
        planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
        planeMap (D.gj 0) := by
      rw [e]
      simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    simpa only [H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q
  have line : M*J=Q*v+P := by
    have h : planeMap Ndom*nativePolarQuotient S p q=planeMap q*planeValue S+planeMap p := by
      unfold nativePolarQuotient
      rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
    simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
  have det : M^2*k=P^2+Q*B := by
    have h : (planeMap Ndom)^2*nativeDeterminantValue p q r=(planeMap p)^2+planeMap q*planeMap r := by
      unfold nativeDeterminantValue
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
  have quot : M^2*U=B+Q*v^2 := by
    have h : (planeMap Ndom)^2*nativeShiftedQuotient S q r=planeMap r+planeMap q*(planeValue S)^2 := by
      unfold nativeShiftedQuotient
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
  have a0 : 0≤ord x a := by dsimp only [a]; rw [extended_polynomial_order]; positivity
  have b0 : 0≤ord x b := by dsimp only [b]; rw [extended_polynomial_order]; positivity
  have c0 : 0≤ord x c := by dsimp only [c]; rw [extended_polynomial_order]; positivity
  have P0 : 0≤ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have Q0 : 0≤ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have B0 : 0≤ord x B := by dsimp only [B]; rw [extended_polynomial_order]; positivity
  have Pv : 0≤ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
  have Qv : 0≤ord x (Q^2*v) := polynomial_product_regular S 2 1 q q2 x
  have Bv : 0≤ord x (B^2*v) := polynomial_product_regular S 1 0 r r2 x
  have kBound : max 0 (-ord x v)-2*ord x M≤ord x k :=
    general_determinant_order_off_high (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
      x qN mN kN det P0 Q0 B0 Pv Qv Bv
  change -4*low≤ord x k+max 0 (-ord x J)+ord x U ∧
    2*max 0 (-ord x T₀)≤2*ord x k+ord x a+6*low
  have off (e : ℤ) (e01 : e=0 ∨ e=1) (me : ord x M=e) (el : low=e) :
      -4*low≤ord x k+max 0 (-ord x J)+ord x U ∧
      2*max 0 (-ord x T₀)≤2*ord x k+ord x a+6*low := by
    simpa only [el] using general_companion_T_poles_off_high (a:=a) (b:=b) (c:=c)
      (p:=P) (q:=Q) (r:=B) (v:=v) (H:=H) (M:=M) (J:=J) (k:=k) (U:=U) (R:=R₀) (T:=T₀)
      x aN qN mN tN uN md unit eq form line quot a0 b0 c0 P0 Q0 B0 e e01 me kBound
  by_cases site : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := site
    have me : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
    by_cases hi : 2≤D.k i
    · have lo : low=0 := by
        unfold low squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨j,h,e⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain j)=x at e
        have ij := BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
        have bad := (Finset.mem_filter.mp h).2
        rw [ij] at bad
        omega
      let y := D.y i
      let Y₀ := ext (planeMap (C y))
      let V := ext (planeValue S+planeMap (C y))
      let P₀ := ext (planeMap (p+q*C y))
      let B₀ := ext (planeMap (r+q*(C y)^2))
      let cy := D.f1.eval (C y)
      let C₀ := ext (planeMap cy)
      have Ve : V=v+Y₀ := by simp only [V,v,Y₀,map_add]
      have Pe : P₀=P+Q*Y₀ := by simp only [P₀,P,Q,Y₀,map_add,map_mul]
      have Be : B₀=B+Q*Y₀^2 := by simp only [B₀,B,Q,Y₀,map_add,map_mul,map_pow]
      obtain ⟨e₁,e₂,e₃⟩ := translated_sums Q P B v Y₀
      have line' : M*J=Q*V+P₀ := by rw [Ve,Pe,e₁]; exact line
      have det' : M^2*k=P₀^2+Q*B₀ := by rw [Pe,Be,e₂]; exact det
      have quot' : M^2*U=B₀+Q*V^2 := by rw [Be,Ve,e₃]; exact quot
      have P1 : P₀=0 ∨ 1≤ord x P₀ := by
        rw [ix]
        apply extended_order_at_least _ _ 1
        have d := (native_high_shifted_wronskian_orders i hi p q r p2 q2 r2).1
        exact d.imp (by intro z; rw [z,map_zero]) (by intro z; rw [ord_algebraMap]; exact_mod_cast z)
      obtain ⟨B2,mixed⟩ := shifted_mixture_of_extension S p q r qn bn p2 q2 r2 i hi (cap i) x ix
      obtain ⟨k0,km⟩ := general_determinant_order_high (p:=P₀) (q:=Q) (r:=B₀) (V:=V) (M:=M)
        (k:=k) x qN mN kN det' me Q0 P1 B2 mixed
      have Cform : C₀=a*Y₀^4+b*Y₀^2+c := by
        dsimp only [C₀,cy]
        rw [native_quartic_at_scalar]
        simp only [a,b,c,Y₀,map_add,map_mul,map_pow]
      have Hform : H=a*V^4+b*V^2+C₀ := by
        rw [Ve,Cform,quartic_translate_unchanged]
        exact form
      have b1 : 1≤ord x b := by
        dsimp only [b]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        have d := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site i hi)
        omega
      have c3 : C₀=0 ∨ 3≤ord x C₀ := by
        by_cases z : cy=0
        · exact Or.inl (by dsimp only [C₀]; rw [z,map_zero,map_zero])
        have t : 2*D.k i-1≤cy.rootMultiplicity (BinaryIRSProfile.domain i) :=
          (le_rootMultiplicity_iff z).mpr (native_shifted_slope_contact i)
        right
        dsimp only [C₀]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        omega
      rw [lo,mul_zero,mul_zero,add_zero]
      refine ⟨general_companion_pole_high (p:=P₀) (q:=Q) (r:=B₀) (V:=V) (M:=M)
        (J:=J) (k:=k) (U:=U) x qN mN uN line' quot' me Q0 B2 k0 ?_,?_⟩
      · intro n o
        exact ⟨(mixed n o).1, km n o⟩
      · exact general_T_pole_high (a:=a) (b:=b) (c:=C₀) (V:=V) (H:=H) (M:=M)
          (R:=R₀) (T:=T₀) (k:=k) x aN mN tN md unit eq Hform a0 b1 c3 me k0 km
    · have lo : low=1 := by
        unfold low squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      exact off 1 (Or.inr rfl) me lo
  · have me := square_polar_order_locator_exterior x site
    have lo : low=0 := by
      unfold low squarePolarAllowance
      apply if_neg
      intro h
      obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
      exact site ⟨i,eq.symm⟩
    exact off 0 (Or.inl rfl) me lo

theorem native_general_T_place_tight {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (x : L) :
    let a := ext (planeMap (D.gj 2))
    let k := ext (nativeDeterminantValue p q r)
    let low := squarePolarAllowance D x
    3*max 0 (-ord x (ext T))≤3*ord x k+ord x a+9*low := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let c := ext (planeMap (D.gj 0))
  let v := ext (planeValue S)
  let P := ext (planeMap p)
  let Q := ext (planeMap q)
  let B := ext (planeMap r)
  let M := ext (planeMap Ndom)
  let H := ext ((D.f1.map planeMap).eval (planeValue S))
  let k := ext (nativeDeterminantValue p q r)
  let J := ext (nativePolarQuotient S p q)
  let U := ext (nativeShiftedQuotient S q r)
  let R₀ := ext R
  let T₀ := ext T
  let low := squarePolarAllowance D x
  have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have qN : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have mN : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have kN : k≠0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero S p q r p2 q2 r2)
  have uN : U≠0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero S p0 q r q2 r2)
  have tN : T₀≠0 := (_root_.map_ne_zero ext).mpr Tn
  have Lder : rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))) := by
    dsimp only [M]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
  have md : rationalDerivative M≠0 := Lder.symm ▸
    (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have unit : ord x (rationalDerivative M)=0 := by rw [Lder,extended_constant_order]
  have eq : H/a=M^3*R₀^4+M^4*T₀^4 := by
    simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
  have form : H=a*v^4+b*v^2+c := by
    have e := (mapped_native_contact_forms S).1
    have Q : (D.f1.map planeMap).eval (planeValue S)=
        planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
        planeMap (D.gj 0) := by
      rw [e]
      simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    simpa only [H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q
  have line : M*J=Q*v+P := by
    have h : planeMap Ndom*nativePolarQuotient S p q=planeMap q*planeValue S+planeMap p := by
      unfold nativePolarQuotient
      rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
    simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
  have det : M^2*k=P^2+Q*B := by
    have h : (planeMap Ndom)^2*nativeDeterminantValue p q r=(planeMap p)^2+planeMap q*planeMap r := by
      unfold nativeDeterminantValue
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
  have quot : M^2*U=B+Q*v^2 := by
    have h : (planeMap Ndom)^2*nativeShiftedQuotient S q r=planeMap r+planeMap q*(planeValue S)^2 := by
      unfold nativeShiftedQuotient
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
  have a0 : 0≤ord x a := by dsimp only [a]; rw [extended_polynomial_order]; positivity
  have b0 : 0≤ord x b := by dsimp only [b]; rw [extended_polynomial_order]; positivity
  have c0 : 0≤ord x c := by dsimp only [c]; rw [extended_polynomial_order]; positivity
  have P0 : 0≤ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have Q0 : 0≤ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have B0 : 0≤ord x B := by dsimp only [B]; rw [extended_polynomial_order]; positivity
  have Pv : 0≤ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
  have Qv : 0≤ord x (Q^2*v) := polynomial_product_regular S 2 1 q q2 x
  have Bv : 0≤ord x (B^2*v) := polynomial_product_regular S 1 0 r r2 x
  have kBound : max 0 (-ord x v)-2*ord x M≤ord x k :=
    general_determinant_order_off_high (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
      x qN mN kN det P0 Q0 B0 Pv Qv Bv
  change 3*max 0 (-ord x T₀)≤3*ord x k+ord x a+9*low
  have off (e : ℤ) (e01 : e=0 ∨ e=1) (me : ord x M=e) (el : low=e) :
      3*max 0 (-ord x T₀)≤3*ord x k+ord x a+9*low := by
    simpa only [el] using (general_companion_T_poles_off_high_tight (a:=a) (b:=b) (c:=c)
      (p:=P) (q:=Q) (r:=B) (v:=v) (H:=H) (M:=M) (J:=J) (k:=k) (U:=U) (R:=R₀) (T:=T₀)
      x aN qN mN tN uN md unit eq form line quot a0 b0 c0 P0 Q0 B0 e e01 me kBound).2
  by_cases site : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := site
    have me : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
    by_cases hi : 2≤D.k i
    · have lo : low=0 := by
        unfold low squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨j,h,e⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain j)=x at e
        have ij := BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
        have bad := (Finset.mem_filter.mp h).2
        rw [ij] at bad
        omega
      let y := D.y i
      let Y₀ := ext (planeMap (C y))
      let V := ext (planeValue S+planeMap (C y))
      let P₀ := ext (planeMap (p+q*C y))
      let B₀ := ext (planeMap (r+q*(C y)^2))
      let cy := D.f1.eval (C y)
      let C₀ := ext (planeMap cy)
      have Ve : V=v+Y₀ := by simp only [V,v,Y₀,map_add]
      have Pe : P₀=P+Q*Y₀ := by simp only [P₀,P,Q,Y₀,map_add,map_mul]
      have Be : B₀=B+Q*Y₀^2 := by simp only [B₀,B,Q,Y₀,map_add,map_mul,map_pow]
      obtain ⟨_,e₂,_⟩ := translated_sums Q P B v Y₀
      have det' : M^2*k=P₀^2+Q*B₀ := by rw [Pe,Be,e₂]; exact det
      have P1 : P₀=0 ∨ 1≤ord x P₀ := by
        rw [ix]
        apply extended_order_at_least _ _ 1
        have d := (native_high_shifted_wronskian_orders i hi p q r p2 q2 r2).1
        exact d.imp (by intro z; rw [z,map_zero]) (by intro z; rw [ord_algebraMap]; exact_mod_cast z)
      obtain ⟨B2,mixed⟩ := shifted_mixture_of_extension S p q r qn bn p2 q2 r2 i hi (cap i) x ix
      obtain ⟨k0,km⟩ := general_determinant_order_high (p:=P₀) (q:=Q) (r:=B₀) (V:=V) (M:=M)
        (k:=k) x qN mN kN det' me Q0 P1 B2 mixed
      have Cform : C₀=a*Y₀^4+b*Y₀^2+c := by
        dsimp only [C₀,cy]
        rw [native_quartic_at_scalar]
        simp only [a,b,c,Y₀,map_add,map_mul,map_pow]
      have Hform : H=a*V^4+b*V^2+C₀ := by
        rw [Ve,Cform,quartic_translate_unchanged]
        exact form
      have b1 : 1≤ord x b := by
        dsimp only [b]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        have d := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site i hi)
        omega
      have c3 : C₀=0 ∨ 3≤ord x C₀ := by
        by_cases z : cy=0
        · exact Or.inl (by dsimp only [C₀]; rw [z,map_zero,map_zero])
        have t : 2*D.k i-1≤cy.rootMultiplicity (BinaryIRSProfile.domain i) :=
          (le_rootMultiplicity_iff z).mpr (native_shifted_slope_contact i)
        right
        dsimp only [C₀]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        omega
      rw [lo,mul_zero,add_zero]
      exact general_T_pole_high_tight (a:=a) (b:=b) (c:=C₀) (V:=V) (H:=H) (M:=M)
        (R:=R₀) (T:=T₀) (k:=k) x aN mN tN md unit eq Hform a0 b1 c3 me k0 km
    · have lo : low=1 := by
        unfold low squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      exact off 1 (Or.inr rfl) me lo
  · have me := square_polar_order_locator_exterior x site
    have lo : low=0 := by
      unfold low squarePolarAllowance
      apply if_neg
      intro h
      obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
      exact site ⟨i,eq.symm⟩
    exact off 0 (Or.inl rfl) me lo


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
