import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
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
    (-4*low≤ ord x k+max 0 (-ord x j)+ord x u ∧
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
  have a0 : 0≤ ord x a := by dsimp only [a]; rw [extended_polynomial_order]; positivity
  have b0 : 0≤ ord x b := by dsimp only [b]; rw [extended_polynomial_order]; positivity
  have c0 : 0≤ ord x c := by dsimp only [c]; rw [extended_polynomial_order]; positivity
  have P0 : 0≤ ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have Q0 : 0≤ ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have B0 : 0≤ ord x B := by dsimp only [B]; rw [extended_polynomial_order]; positivity
  have Pv : 0≤ ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
  have Qv : 0≤ ord x (Q^2*v) := polynomial_product_regular S 2 1 q q2 x
  have Bv : 0≤ ord x (B^2*v) := polynomial_product_regular S 1 0 r r2 x
  have kBound : max 0 (-ord x v)-2*ord x M≤ ord x k :=
    general_determinant_order_off_high (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
      x qN mN kN det P0 Q0 B0 Pv Qv Bv
  change -4*low≤ ord x k+max 0 (-ord x J)+ord x U ∧
    2*max 0 (-ord x T₀)≤2*ord x k+ord x a+6*low
  have off (e : ℤ) (e01 : e=0 ∨ e=1) (me : ord x M=e) (el : low=e) :
      -4*low≤ ord x k+max 0 (-ord x J)+ord x U ∧
      2*max 0 (-ord x T₀)≤2*ord x k+ord x a+6*low := by
    simpa only [el] using general_companion_T_poles_off_high (a:=a) (b:=b) (c:=c)
      (p:=P) (q:=Q) (r:=B) (v:=v) (H:=H) (M:=M) (J:=J) (k:=k) (U:=U) (R:=R₀) (T:=T₀)
      x aN qN mN tN uN md unit eq form line quot a0 b0 c0 P0 Q0 B0 e e01 me kBound
  by_cases site : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := site
    have me : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
    by_cases hi : 2≤ D.k i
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
      have P1 : P₀=0 ∨ 1≤ ord x P₀ := by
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
      have b1 : 1≤ ord x b := by
        dsimp only [b]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        have d := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site i hi)
        omega
      have c3 : C₀=0 ∨ 3≤ ord x C₀ := by
        by_cases z : cy=0
        · exact Or.inl (by dsimp only [C₀]; rw [z,map_zero,map_zero])
        have t : 2*D.k i-1≤ cy.rootMultiplicity (BinaryIRSProfile.domain i) :=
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
  have a0 : 0≤ ord x a := by dsimp only [a]; rw [extended_polynomial_order]; positivity
  have b0 : 0≤ ord x b := by dsimp only [b]; rw [extended_polynomial_order]; positivity
  have c0 : 0≤ ord x c := by dsimp only [c]; rw [extended_polynomial_order]; positivity
  have P0 : 0≤ ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have Q0 : 0≤ ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have B0 : 0≤ ord x B := by dsimp only [B]; rw [extended_polynomial_order]; positivity
  have Pv : 0≤ ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
  have Qv : 0≤ ord x (Q^2*v) := polynomial_product_regular S 2 1 q q2 x
  have Bv : 0≤ ord x (B^2*v) := polynomial_product_regular S 1 0 r r2 x
  have kBound : max 0 (-ord x v)-2*ord x M≤ ord x k :=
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
    by_cases hi : 2≤ D.k i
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
      have P1 : P₀=0 ∨ 1≤ ord x P₀ := by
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
      have b1 : 1≤ ord x b := by
        dsimp only [b]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        have d := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site i hi)
        omega
      have c3 : C₀=0 ∨ 3≤ ord x C₀ := by
        by_cases z : cy=0
        · exact Or.inl (by dsimp only [C₀]; rw [z,map_zero,map_zero])
        have t : 2*D.k i-1≤ cy.rootMultiplicity (BinaryIRSProfile.domain i) :=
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

private theorem char2_poly_deriv_rootMultiplicity (x : L) (u : L[X]) (un : u.derivative ≠ 0) :
    2 * (u.rootMultiplicity x / 2) ≤ u.derivative.rootMultiplicity x := by
  set d := u.rootMultiplicity x
  obtain ⟨f, hf⟩ := pow_rootMultiplicity_dvd u x
  have hder : u.derivative = (C (d : L) * (Polynomial.X - C x) ^ (d - 1)) * f + (Polynomial.X - C x) ^ d * f.derivative := by
    rw [hf, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  have hdvd : (Polynomial.X - C x) ^ (2 * (d / 2)) ∣ u.derivative := by
    rw [hder]
    rcases Nat.even_or_odd d with ⟨s, hs⟩ | ⟨s, hs⟩
    · have h2 : (d : L) = 0 := by
        rw [hs, Nat.cast_add, CharTwo.add_self_eq_zero]
      rw [h2, map_zero, zero_mul, zero_mul, zero_add]
      have hds : 2 * (d / 2) = d := by omega
      rw [hds]
      exact dvd_mul_right _ _
    · have hds : 2 * (d / 2) = d - 1 := by omega
      rw [hds]
      refine dvd_add ?_ ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · have hle : d - 1 ≤ d := by omega
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _
  exact (le_rootMultiplicity_iff un).mpr hdvd

private theorem char2_sq_deriv_order (x : L) (z u w : K[X]) (sq : z ^ 2 = (u * w).derivative) :
    ext (planeMap z) = 0 ∨
      (ord x (ext (planeMap u)) + ord x (ext (planeMap w))) / 2 ≤ ord x (ext (planeMap z)) := by
  by_cases zn : z = 0
  · exact Or.inl (by rw [zn, map_zero, map_zero])
  right
  have uwn : (u * w).derivative ≠ 0 := fun h => pow_ne_zero 2 zn (sq.trans h)
  have uw_nz : u * w ≠ 0 := fun h => uwn (by rw [h, derivative_zero])
  have u_nz : u ≠ 0 := left_ne_zero_of_mul uw_nz
  have w_nz : w ≠ 0 := right_ne_zero_of_mul uw_nz
  have umap_nz : u.map jK ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr u_nz
  have wmap_nz : w.map jK ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr w_nz
  have uw_map_der : ((u * w).map jK).derivative ≠ 0 := by
    rw [derivative_map]
    exact (Polynomial.map_ne_zero_iff (jK).injective).mpr uwn
  have hsq_map : (z.map jK) ^ 2 = ((u * w).map jK).derivative := by
    rw [← Polynomial.map_pow, sq, ← derivative_map]
  have hrm := char2_poly_deriv_rootMultiplicity x ((u * w).map jK) uw_map_der
  rw [← hsq_map, pow_two, rootMultiplicity_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff (jK).injective).mpr zn)
    ((Polynomial.map_ne_zero_iff (jK).injective).mpr zn)), Polynomial.map_mul,
    rootMultiplicity_mul (mul_ne_zero umap_nz wmap_nz)] at hrm
  rw [extended_polynomial_order, extended_polynomial_order, extended_polynomial_order]
  omega

private theorem char2_shifted_P0_sq (a b c p q : K[X]) (y : K)
    (p2 : p ^ 2 = (a * c).derivative) (q2 : q ^ 2 = (a * b).derivative) :
    (p + q * C y) ^ 2 = (a * (a * (C y) ^ 4 + b * (C y) ^ 2 + c)).derivative := by
  have h1 : (p + q * C y) ^ 2 = p ^ 2 + q ^ 2 * (C y) ^ 2 := by
    rw [add_pow_char _ _ 2, mul_pow]
  have hsq : ((a * (C y) ^ 2) ^ 2).derivative = 0 := by
    rw [pow_two, derivative_mul, mul_comm (derivative _) _, CharTwo.add_self_eq_zero]
  have h2 : a * (a * (C y) ^ 4 + b * (C y) ^ 2 + c) = (a * (C y) ^ 2) ^ 2 + a * b * (C y) ^ 2 + a * c := by ring
  have hcy : ((C y : K[X]) ^ 2).derivative = 0 := by
    rw [← map_pow, derivative_C]
  rw [h1, h2, derivative_add, derivative_add, hsq, zero_add, derivative_mul, hcy, mul_zero, add_zero, p2, q2, add_comm]

theorem native_general_T_place_no_a {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (x : L) :
    let k := ext (nativeDeterminantValue p q r)
    let low := squarePolarAllowance D x
    max 0 (-ord x (ext T))≤ ord x k+3*low := by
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
  let R₀ := ext R
  let T₀ := ext T
  let low := squarePolarAllowance D x
  have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have qN : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have mN : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have kN : k≠0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero S p q r p2 q2 r2)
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
    have Q' : (D.f1.map planeMap).eval (planeValue S)=
        planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
        planeMap (D.gj 0) := by
      rw [e]
      simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    simpa only [H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q'
  have det : M^2*k=P^2+Q*B := by
    have h : (planeMap Ndom)^2*nativeDeterminantValue p q r=(planeMap p)^2+planeMap q*planeMap r := by
      unfold nativeDeterminantValue
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
  have a0 : 0≤ ord x a := by dsimp only [a]; rw [extended_polynomial_order]; positivity
  have b0 : 0≤ ord x b := by dsimp only [b]; rw [extended_polynomial_order]; positivity
  have c0 : 0≤ ord x c := by dsimp only [c]; rw [extended_polynomial_order]; positivity
  have P0 : 0≤ ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have Q0 : 0≤ ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have B0 : 0≤ ord x B := by dsimp only [B]; rw [extended_polynomial_order]; positivity
  have Pv : 0≤ ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
  have Qv : 0≤ ord x (Q^2*v) := polynomial_product_regular S 2 1 q q2 x
  have Bv : 0≤ ord x (B^2*v) := polynomial_product_regular S 1 0 r r2 x
  have kBound : max 0 (-ord x v)-2*ord x M≤ ord x k :=
    general_determinant_order_off_high (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
      x qN mN kN det P0 Q0 B0 Pv Qv Bv
  have pA : P = 0 ∨ ord x a / 2 ≤ ord x P := by
    rcases char2_sq_deriv_order x p (D.gj 2) (D.gj 0) p2 with h | h
    · exact Or.inl h
    · right; change (ord x a + ord x c) / 2 ≤ ord x P at h; omega
  have qA : Q = 0 ∨ ord x a / 2 ≤ ord x Q := by
    rcases char2_sq_deriv_order x q (D.gj 2) (D.gj 1) q2 with h | h
    · exact Or.inl h
    · right; change (ord x a + ord x b) / 2 ≤ ord x Q at h; omega
  have kA_off (e : ℤ) (me : ord x M = e) : ord x a / 2 - 2 * e ≤ ord x k := by
    have hP2 : P ^ 2 = 0 ∨ ord x a / 2 ≤ ord x (P ^ 2) := by
      rcases pA with h | h
      · exact Or.inl (by rw [h, zero_pow (by decide)])
      · by_cases pz : P = 0
        · exact Or.inl (by rw [pz, zero_pow (by decide)])
        · right; rw [ord_pow x pz]; omega
    have hQB : Q * B = 0 ∨ ord x a / 2 ≤ ord x (Q * B) := by
      rcases qA with h | h
      · exact Or.inl (by rw [h, zero_mul])
      · by_cases bz : B = 0
        · exact Or.inl (by rw [bz, mul_zero])
        · right; rw [ord_mul x qN bz]; omega
    have hmk := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ mN) kN) hP2 hQB
    rw [min_self, ← det, ord_mul x (pow_ne_zero _ mN) kN, ord_pow x mN, me] at hmk
    omega
  change max 0 (-ord x T₀)≤ ord x k+3*low
  have off (e : ℤ) (e01 : e=0 ∨ e=1) (me : ord x M=e) (el : low=e) :
      max 0 (-ord x T₀)≤ ord x k+3*low := by
    rw [el]
    exact general_T_pole_off_high_no_a (a:=a) (b:=b) (c:=c) (v:=v) (H:=H) (M:=M)
      (R:=R₀) (T:=T₀) (k:=k) x aN mN tN md unit eq form a0 b0 c0 e e01 me
      (by rwa [me] at kBound) (kA_off e me)
  by_cases site : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := site
    have me : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
    by_cases hi : 2≤ D.k i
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
      have P1 : P₀=0 ∨ 1≤ ord x P₀ := by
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
      have b1 : 1≤ ord x b := by
        dsimp only [b]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        have d := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site i hi)
        omega
      have c3 : C₀=0 ∨ 3≤ ord x C₀ := by
        by_cases z : cy=0
        · exact Or.inl (by dsimp only [C₀]; rw [z,map_zero,map_zero])
        have t : 2*D.k i-1≤ cy.rootMultiplicity (BinaryIRSProfile.domain i) :=
          (le_rootMultiplicity_iff z).mpr (native_shifted_slope_contact i)
        right
        dsimp only [C₀]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        omega
      have qHigh : (ord x a + 1) / 2 ≤ ord x Q := by
        rcases char2_sq_deriv_order x q (D.gj 2) (D.gj 1) q2 with h | h
        · exact (qN h).elim
        · change (ord x a + ord x b) / 2 ≤ ord x Q at h; omega
      have pHigh : P₀ = 0 ∨ (ord x a + 3) / 2 ≤ ord x P₀ := by
        have hsq := char2_shifted_P0_sq (D.gj 2) (D.gj 1) (D.gj 0) p q y p2 q2
        rw [← native_quartic_at_scalar D y] at hsq
        change (p + q * C y) ^ 2 = (D.gj 2 * cy).derivative at hsq
        rcases c3 with hc0 | hc3
        · have hcy0 : cy = 0 := by
            by_contra hne
            exact ((_root_.map_ne_zero ext).mpr (nz _ hne)) hc0
          rw [hcy0, mul_zero, derivative_zero] at hsq
          have hp0 : p + q * C y = 0 := by
            by_contra hne
            exact pow_ne_zero 2 hne hsq
          exact Or.inl (by dsimp only [P₀]; rw [hp0, map_zero, map_zero])
        · rcases char2_sq_deriv_order x (p + q * C y) (D.gj 2) cy hsq with h | h
          · exact Or.inl h
          · right; change (ord x a + ord x C₀) / 2 ≤ ord x P₀ at h; omega
      have kA_high : (ord x a + 1) / 2 ≤ ord x k := by
        have hP2 : P₀ ^ 2 = 0 ∨ (ord x a + 1) / 2 + 2 ≤ ord x (P₀ ^ 2) := by
          rcases pHigh with h | h
          · exact Or.inl (by rw [h, zero_pow (by decide)])
          · by_cases pz : P₀ = 0
            · exact Or.inl (by rw [pz, zero_pow (by decide)])
            · right; rw [ord_pow x pz]; omega
        have hQB : Q * B₀ = 0 ∨ (ord x a + 1) / 2 + 2 ≤ ord x (Q * B₀) := by
          have B2' : B₀ = 0 ∨ 2 ≤ ord x B₀ := B2
          rcases B2' with h | h
          · exact Or.inl (by rw [h, mul_zero])
          · by_cases bz : B₀ = 0
            · exact Or.inl (by rw [bz, mul_zero])
            · right; rw [ord_mul x qN bz]; omega
        have hmk := general_ord_add_lower x (det' ▸ mul_ne_zero (pow_ne_zero _ mN) kN) hP2 hQB
        rw [min_self, ← det', ord_mul x (pow_ne_zero _ mN) kN, ord_pow x mN, me] at hmk
        omega
      rw [lo,mul_zero,add_zero]
      exact general_T_pole_high_no_a (a:=a) (b:=b) (c:=C₀) (V:=V) (H:=H) (M:=M)
        (R:=R₀) (T:=T₀) (k:=k) x aN mN tN md unit eq Hform a0 b1 c3 me k0 km kA_high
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

theorem native_general_companion_place_low_neg_J {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (x : L)
    (low1 : squarePolarAllowance D x=1)
    (jneg : ord x (ext (nativePolarQuotient S p q))<0) :
    let j := ext (nativePolarQuotient S p q)
    let k := ext (nativeDeterminantValue p q r)
    let u := ext (nativeShiftedQuotient S q r)
    (-3 : ℤ) ≤ ord x k + (-ord x j) + ord x u := by
  let v := ext (planeValue S)
  let P := ext (planeMap p)
  let Q := ext (planeMap q)
  let B := ext (planeMap r)
  let M := ext (planeMap Ndom)
  let k := ext (nativeDeterminantValue p q r)
  let J := ext (nativePolarQuotient S p q)
  let U := ext (nativeShiftedQuotient S q r)
  have qN : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have mN : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have kN : k≠0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero S p q r p2 q2 r2)
  have uN : U≠0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero S p0 q r q2 r2)
  have hxLow : x∈squarePolarLowNodes D := by
    by_contra h
    unfold squarePolarAllowance at low1
    rw [if_neg h] at low1
    omega
  obtain ⟨i,_,ix'⟩ := Finset.mem_map.mp hxLow
  have me : ord x M=1 := square_polar_order_locator x ⟨i,ix'.symm⟩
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
  have P0 : 0≤ ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have Q0 : 0≤ ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have B0 : 0≤ ord x B := by dsimp only [B]; rw [extended_polynomial_order]; positivity
  have Pv : 0≤ ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
  have Qv : 0≤ ord x (Q^2*v) := polynomial_product_regular S 2 1 q q2 x
  have Bv : 0≤ ord x (B^2*v) := polynomial_product_regular S 1 0 r r2 x
  have kBound : max 0 (-ord x v)-2≤ ord x k := by
    have h := general_determinant_order_off_high (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
      x qN mN kN det P0 Q0 B0 Pv Qv Bv
    rw [me] at h
    omega
  exact general_companion_pole_off_high_neg_J x qN mN uN line quot me P0 Q0 B0 kBound jneg

noncomputable def threePolarNodes (D : KerD45Data) : Finset L :=
  ((Finset.univ : Finset I).filter fun i => D.k i=3).map
    ⟨fun i => jK (BinaryIRSProfile.domain i),fun _ _ h =>
      BinaryIRSProfile.domain.injective ((jK).injective h)⟩

noncomputable def threeSiteIndicator (D : KerD45Data) (x : L) : ℤ :=
  if x∈threePolarNodes D then 1 else 0

theorem threePolarNodes_card (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) : (threePolarNodes D).card=D.n3 := by
  unfold threePolarNodes KerD45Data.n3
  rw [Finset.card_map]
  exact congrArg Finset.card (by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := cap i
    omega)

theorem sum_threeSiteIndicator_eq (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3)
    (S : Finset L) (h : threePolarNodes D⊆S) :
    (∑ x∈S,threeSiteIndicator D x)=(D.n3:ℤ) := by
  unfold threeSiteIndicator
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  have eq : S.filter (·∈threePolarNodes D)=threePolarNodes D := by
    ext x
    simp only [Finset.mem_filter,and_iff_right_iff_imp]
    exact fun hx => h hx
  rw [eq,threePolarNodes_card D cap]

theorem native_general_T_place_no_a_three {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (x : L) :
    let k := ext (nativeDeterminantValue p q r)
    let low := squarePolarAllowance D x
    max 0 (-ord x (ext T))+4*threeSiteIndicator D x≤ ord x k+3*low := by
  by_cases h3 : x∈threePolarNodes D
  · obtain ⟨i,hi3,ix'⟩ := Finset.mem_map.mp h3
    have hk3 : D.k i=3 := (Finset.mem_filter.mp hi3).2
    have ix : x=jK (BinaryIRSProfile.domain i) := ix'.symm
    have ind1 : threeSiteIndicator D x=1 := by unfold threeSiteIndicator; simp [h3]
    have lo : squarePolarAllowance D x=0 := by
      unfold squarePolarAllowance
      have hnot : x∉squarePolarLowNodes D := by
        intro hx
        obtain ⟨j,h,e⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain j)=x at e
        have ij := BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
        have bad := (Finset.mem_filter.mp h).2
        rw [ij] at bad
        omega
      simp [hnot]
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
    let R₀ := ext R
    let T₀ := ext T
    have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
    have qN : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
    have mN : M≠0 := (_root_.map_ne_zero ext).mpr Mn
    have kN : k≠0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero S p q r p2 q2 r2)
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
      have Q' : (D.f1.map planeMap).eval (planeValue S)=
          planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
          planeMap (D.gj 0) := by
        rw [e]
        simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
      simpa only [H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q'
    have det : M^2*k=P^2+Q*B := by
      have h : (planeMap Ndom)^2*nativeDeterminantValue p q r=(planeMap p)^2+planeMap q*planeMap r := by
        unfold nativeDeterminantValue
        rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
      simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
    have me : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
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
    have Cform : C₀=a*Y₀^4+b*Y₀^2+c := by
      dsimp only [C₀,cy]
      rw [native_quartic_at_scalar]
      simp only [a,b,c,Y₀,map_add,map_mul,map_pow]
    have Hform : H=a*V^4+b*V^2+C₀ := by
      rw [Ve,Cform,quartic_translate_unchanged]
      exact form
    have a1 : 1≤ ord x a := by
      dsimp only [a]
      rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
      have h := (le_rootMultiplicity_iff D.g2_ne_zero).mpr (D.pow_dvd_g2_of_k i)
      omega
    have b3 : 3≤ ord x b := by
      dsimp only [b]
      rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
      have h := (le_rootMultiplicity_iff bn).mpr (B6407HighThreeProfile.native_middle_contact i)
      omega
    have c5 : C₀=0 ∨ 5≤ ord x C₀ := by
      by_cases z : cy=0
      · exact Or.inl (by dsimp only [C₀]; rw [z,map_zero,map_zero])
      have t : 2*D.k i-1≤ cy.rootMultiplicity (BinaryIRSProfile.domain i) :=
        (le_rootMultiplicity_iff z).mpr (native_shifted_slope_contact i)
      right
      dsimp only [C₀]
      rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
      omega
    have B4 : B₀=0 ∨ 4≤ ord x B₀ := by
      rw [ix]
      apply extended_order_at_least (BinaryIRSProfile.domain i) (planeMap (r+q*(C y)^2)) 4
      have gr := native_high_shifted_r_order_four_three i hk3 bn p q r p2 q2 r2
      exact gr.imp (by intro z; rw [z,map_zero])
        (by intro h; rw [ord_algebraMap]; exact_mod_cast h)
    have qHigh : (ord x a+3)/2≤ ord x Q := by
      rcases char2_sq_deriv_order x q (D.gj 2) (D.gj 1) q2 with h|h
      · exact (qN h).elim
      · change (ord x a+ord x b)/2≤ ord x Q at h; omega
    have pHigh : P₀=0 ∨ (ord x a+5)/2≤ ord x P₀ := by
      have hsq := char2_shifted_P0_sq (D.gj 2) (D.gj 1) (D.gj 0) p q y p2 q2
      rw [←native_quartic_at_scalar D y] at hsq
      change (p+q*C y)^2=(D.gj 2*cy).derivative at hsq
      rcases c5 with hc0|hc5
      · have hcy0 : cy=0 := by
          by_contra hne
          exact ((_root_.map_ne_zero ext).mpr (nz _ hne)) hc0
        rw [hcy0,mul_zero,derivative_zero] at hsq
        have hp0 : p+q*C y=0 := by
          by_contra hne
          exact pow_ne_zero 2 hne hsq
        exact Or.inl (by dsimp only [P₀]; rw [hp0,map_zero,map_zero])
      · rcases char2_sq_deriv_order x (p+q*C y) (D.gj 2) cy hsq with h|h
        · exact Or.inl h
        · right; change (ord x a+ord x C₀)/2≤ ord x P₀ at h; omega
    have ka : (ord x a+3)/2+2≤ ord x k := by
      have hP2 : P₀^2=0 ∨ (ord x a+3)/2+4≤ ord x (P₀^2) := by
        rcases pHigh with h|h
        · exact Or.inl (by rw [h,zero_pow (by decide)])
        · by_cases pz : P₀=0
          · exact Or.inl (by rw [pz,zero_pow (by decide)])
          · right; rw [ord_pow x pz]; omega
      have hQB : Q*B₀=0 ∨ (ord x a+3)/2+4≤ ord x (Q*B₀) := by
        rcases B4 with h|h
        · exact Or.inl (by rw [h,mul_zero])
        · by_cases bz : B₀=0
          · exact Or.inl (by rw [bz,mul_zero])
          · right; rw [ord_mul x qN bz]; omega
      have hmk := general_ord_add_lower x (det' ▸ mul_ne_zero (pow_ne_zero _ mN) kN) hP2 hQB
      rw [min_self,←det',ord_mul x (pow_ne_zero _ mN) kN,ord_pow x mN,me] at hmk
      omega
    have k4 : 4≤ ord x k := by omega
    have km : V≠0 → ord x V≤0 → 5-ord x V≤ ord x k := by
      intro Vn _
      let x₀ := BinaryIRSProfile.domain i
      let V0 := planeValue S+planeMap (C y)
      have V0n : V0≠0 := fun z => Vn (by dsimp only [V]; rw [show planeValue S+planeMap (C y)=V0 from rfl,z,map_zero])
      obtain ⟨ap,mq,br⟩ := native_high_shifted_three_wronskians_three S i hk3 bn p q r qn p2 q2 r2 V0n
      have localOrd (u : E) (un : u≠0) : ord x (ext u)=ord x₀ u := by
        rw [ix,ord_extend jK x₀ u un]
      have hP7 : P₀=0 ∨ 7≤2*ord x P₀+ord x V := by
        rcases ap with z|l
        · exact Or.inl (by dsimp only [P₀]; rw [z,map_zero])
        by_cases z : planeMap (p+q*C y)=0
        · exact Or.inl (by dsimp only [P₀]; rw [z,map_zero])
        exact Or.inr (by dsimp only [P₀,V]; rw [localOrd _ z,localOrd V0 V0n]; exact l)
      have hQ5 : 5≤2*ord x Q+ord x V := by
        dsimp only [Q,V]
        rw [localOrd _ (nz _ qn),localOrd V0 V0n]
        exact mq
      have hB9 : B₀=0 ∨ 9≤2*ord x B₀+ord x V := by
        rcases br with z|l
        · exact Or.inl (by dsimp only [B₀]; rw [z,map_zero])
        by_cases z : planeMap (r+q*(C y)^2)=0
        · exact Or.inl (by dsimp only [B₀]; rw [z,map_zero])
        exact Or.inr (by dsimp only [B₀,V]; rw [localOrd _ z,localOrd V0 V0n]; exact l)
      have hP2 : P₀^2=0 ∨ 7-ord x V≤ ord x (P₀^2) := by
        rcases hP7 with h|h
        · exact Or.inl (by rw [h,zero_pow (by decide)])
        · by_cases pz : P₀=0
          · exact Or.inl (by rw [pz,zero_pow (by decide)])
          · right; rw [ord_pow x pz]; omega
      have hQB : Q*B₀=0 ∨ 7-ord x V≤ ord x (Q*B₀) := by
        rcases hB9 with h|h
        · exact Or.inl (by rw [h,mul_zero])
        · by_cases bz : B₀=0
          · exact Or.inl (by rw [bz,mul_zero])
          · right; rw [ord_mul x qN bz]; omega
      have hmk := general_ord_add_lower x (det' ▸ mul_ne_zero (pow_ne_zero _ mN) kN) hP2 hQB
      rw [min_self,←det',ord_mul x (pow_ne_zero _ mN) kN,ord_pow x mN,me] at hmk
      omega
    have res := general_T_pole_high_no_a_three (a:=a) (b:=b) (c:=C₀) (V:=V) (H:=H) (M:=M)
      (R:=R₀) (T:=T₀) (k:=k) x aN mN tN md unit eq Hform a1 b3 c5 me k4 km ka
    dsimp only [k, T₀] at res
    dsimp only
    rw [ind1,lo]
    omega
  · have ind0 : threeSiteIndicator D x=0 := by unfold threeSiteIndicator; simp [h3]
    have h := native_general_T_place_no_a S p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
    dsimp only at h ⊢
    rw [ind0]
    omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
