import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.CrossObjective6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4200
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem companion_three6430 {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (x : L) (mem : x∈threePolarNodes D) :
    4 ≤ ord x (ext (nativeDeterminantValue p q r)) +
        max 0 (-ord x (ext (nativePolarQuotient S p q))) +
        ord x (ext (nativeShiftedQuotient S q r)) := by
  obtain ⟨i,hi3,ix'⟩ := Finset.mem_map.mp mem
  have hk3 : D.k i=3 := (Finset.mem_filter.mp hi3).2
  have ix : x=jK (BinaryIRSProfile.domain i) := ix'.symm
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
  let y := D.y i
  let Y₀ := ext (planeMap (C y))
  let V := ext (planeValue S+planeMap (C y))
  let P₀ := ext (planeMap (p+q*C y))
  let B₀ := ext (planeMap (r+q*(C y)^2))
  have Ve : V=v+Y₀ := by simp only [V,v,Y₀,map_add]
  have Pe : P₀=P+Q*Y₀ := by simp only [P₀,P,Q,Y₀,map_add,map_mul]
  have Be : B₀=B+Q*Y₀^2 := by simp only [B₀,B,Q,Y₀,map_add,map_mul,map_pow]
  obtain ⟨e₁,e₂,e₃⟩ := translated_sums Q P B v Y₀
  have line' : M*J=Q*V+P₀ := by rw [Ve,Pe,e₁]; exact line
  have det' : M^2*k=P₀^2+Q*B₀ := by rw [Pe,Be,e₂]; exact det
  have quot' : M^2*U=B₀+Q*V^2 := by rw [Be,Ve,e₃]; exact quot
  have me : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
  obtain ⟨pc,qc,rc,mix⟩ := alpha_high_contact_extension S i (by omega) (cap i)
    (primitive i) bn p q r qn p2 q2 r2 x ix
  simp only [hk3,ite_true] at pc qc rc mix
  obtain ⟨m,hm,mq,km,um,_,pp,pos⟩ := alpha_plane_high_full
    (p:=P₀) (q:=Q) (r:=B₀) (V:=V) (M:=M) (k:=k) (U:=U)
    x qN mN kN uN det' quot' me 1 (by decide) pc qc rc mix
  change 4 ≤ ord x k + max 0 (-ord x J) + ord x U
  by_cases h : ord x Q < m
  · obtain ⟨vn,vo⟩ := pos (by omega)
    have e := (general_polar_quotient_order x qN vn mN line' (pp.imp_right (by omega))).2
    omega
  · omega

theorem flat_leading6430 {D : KerD45Data} (S : KerD45Syzygy D)
    (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D)≠0)
    (qFlat : q.derivative=0) (productFlat : nativeDifferentiatedProduct D q=0)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (x : L) :
    let a := ext (planeMap (D.gj 2))
    let J := ext (nativePolarQuotient S p q)
    2*max 0 (-ord x J)≤ ord x a-ord x a%2+2*squarePolarAllowance D x := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let v := ext (planeValue S)
  let P := ext (planeMap p)
  let Q := ext (planeMap q)
  let M := ext (planeMap Ndom)
  let J := ext (nativePolarQuotient S p q)
  let lam := ext (planeMap (C (Ndom.coeff 1)))
  let low := squarePolarAllowance D x
  have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bN : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have Qn : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have mN : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have ln : lam≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have l0 : ord x lam=0 := extended_constant_order x _
  have qflat : rationalDerivative Q=0 := by
    dsimp only [Q]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,qFlat,map_zero,map_zero]
  have md : rationalDerivative M=lam := by
    dsimp only [M,lam]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
  have mdN : rationalDerivative M≠0 := md.symm ▸ ln
  have md0 : ord x (rationalDerivative M)=0 := by rw [md]; exact l0
  have a0 : 0≤ ord x a := by dsimp only [a]; rw [extended_polynomial_order]; positivity
  have b0 : 0≤ ord x b := by dsimp only [b]; rw [extended_polynomial_order]; positivity
  have P0 : 0≤ ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have Q0 : 0≤ ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have Pv : 0≤ ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
  have Qv : 0≤ ord x (Q^2*v) := polynomial_product_regular S 2 1 q q2 x
  have aD : rationalDerivative (a*v)=0 ∨ 0≤ ord x (rationalDerivative (a*v)) :=
    Or.inr (coefficient_derivative_regular S 2 x)
  have bD : rationalDerivative (b*v)=0 ∨ 0≤ ord x (rationalDerivative (b*v)) :=
    Or.inr (coefficient_derivative_regular S 1 x)
  change 2*max 0 (-ord x J)≤ ord x a-ord x a%2+2*low
  have ln0 : 0≤ low := by unfold low squarePolarAllowance; split <;> omega
  by_cases jp : ord x J<0
  swap
  · omega
  have jN : J≠0 := fun e => by rw [e,general_ord_zero] at jp; omega
  rw [max_eq_right (by linarith only [jp])]
  have line : Q*v+P=M*J := by
    have h : planeMap q*planeValue S+planeMap p=planeMap Ndom*nativePolarQuotient S p q := by
      unfold nativePolarQuotient
      rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
    simpa only [Q,v,P,M,J,map_add,map_mul] using congrArg ext h
  obtain ⟨gamma,_,lin₀⟩ := native_normalized_plane_fourth S p q p2 q2 R T norm
  let g := ext (planeMap (C gamma))
  let w := ext R
  have lin : Q*v+P=M*a*(g*w)^2 := by
    simpa only [Q,v,P,M,a,g,w,map_add,map_mul,map_pow] using congrArg ext lin₀
  have jEq : J=a*(g*w)^2 := by
    apply mul_left_cancel₀ mN
    rw [←mul_assoc]
    exact line.symm.trans lin
  have aFlat : rationalDerivative (a*J/Q)=0 := by
    rw [jEq,show a*(a*(g*w)^2)=(a*g*w)^2 by ring,
      rationalDerivative_div _ _ Qn,rationalDerivative_square,qflat,zero_mul,mul_zero,add_zero,zero_div]
  have rows {W Py : G} (e : ℤ) (me : ord x M=e)
      (ec : (e=0 ∧ low=0) ∨ e=1 ∧ (low=0 ∨ low=1))
      (lin : Q*W+Py=M*J) (p1 : Py=0 ∨ e-low≤ ord x Py)
      (cl : rationalDerivative (a*W)=0 ∨ 0≤ ord x (rationalDerivative (a*W)))
      (cb : rationalDerivative (b*W)=0 ∨ 2*(e-low)≤ ord x (rationalDerivative (b*W)))
      (contact : W≠0 → ord x W≤0 →
        (e-low≤2*ord x Q+ord x W) ∧ (Py=0 ∨ 3*(e-low)≤2*ord x Py+ord x W)) :
      2*(-ord x J)≤ ord x a-ord x a%2+2*low := by
    obtain ⟨th,pm⟩ := flat_wronskian_contact_thresholds x Qn mN jN lin e low me ec Q0 jp p1 contact
    by_cases simple : -ord x J ≤ low
    · omega
    have po := pm (lt_of_not_ge simple)
    have strict : Py=0 ∨ ord x J< ord x Py-1 := po.imp_right (by
      rcases ec with h|⟨h,c⟩
      · omega
      · rcases c with h|h <;> omega)
    have alpha := square_polar_leading_order x aN Qn jN lin aFlat mdN md0 cl strict
    omega
  have off {e : ℤ} (me : ord x M=e) (z : low=e) (ec : (e=0 ∧ low=0) ∨ e=1 ∧ (low=0 ∨ low=1)) :
      2*(-ord x J)≤ ord x a-ord x a%2+2*low := by
    have py : P=0 ∨ e-low≤ ord x P := Or.inr (by rw [z,sub_self]; exact P0)
    have bdc : rationalDerivative (b*v)=0 ∨ 2*(e-low)≤ ord x (rationalDerivative (b*v)) := by
      rw [z,sub_self,mul_zero]
      exact bD
    have pc (vn : v≠0) (_ : ord x v≤0) :
        (e-low≤2*ord x Q+ord x v) ∧ (P=0 ∨ 3*(e-low)≤2*ord x P+ord x v) := by
      rw [z,sub_self,mul_zero]
      rw [ord_mul x (pow_ne_zero _ Qn) vn,ord_pow x Qn] at Qv
      refine ⟨Qv,?_⟩
      by_cases pn : P=0
      · exact Or.inl pn
      rw [ord_mul x (pow_ne_zero _ pn) vn,ord_pow x pn] at Pv
      exact Or.inr Pv
    exact rows e me ec line py aD bdc pc
  by_cases loc : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := loc
    have me : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
    by_cases hi : 2≤ D.k i
    · have lc : low=0 := by
        unfold low squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨n,z,e⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain n)=x at e
        have ni := BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
        have bad := (Finset.mem_filter.mp z).2
        rw [ni] at bad
        omega
      let y := D.y i
      let Y₁ := ext (planeMap (C y))
      let V := ext (planeValue S+planeMap (C y))
      let P₁ := ext (planeMap (p+q*C y))
      have Ve : V=v+Y₁ := by simp only [V,v,Y₁,map_add]
      have Pe : P₁=P+Q*Y₁ := by simp only [P₁,P,Q,Y₁,map_add,map_mul]
      have Lin : Q*V+P₁=M*J := by
        have c := (translated_sums Q P 0 v Y₁).1
        rw [Ve,Pe,c]
        exact line
      have p1 : P₁=0 ∨ 1-low≤ ord x P₁ := by
        rw [lc,sub_zero,ix]
        apply extended_order_at_least _ _ 1
        have c := (native_high_shifted_wronskian_orders i hi p q r p2 q2 r2).1
        exact c.imp (by intro z; rw [z,map_zero]) (by intro h; rw [ord_algebraMap]; exact_mod_cast h)
      obtain ⟨ac,bc⟩ := native_high_shifted_contacts S i (cap i)
      have ac' : rationalDerivative (a*V)=0 ∨ 0≤ ord x (rationalDerivative (a*V)) := by
        unfold a V
        rw [←map_mul,rationalDerivative_extend,ix]
        exact extended_order_at_least _ _ 0 (ac.imp_right ((by positivity : (0:ℤ)≤↑(2*D.k i-4:ℕ)).trans ·))
      have bc' : rationalDerivative (b*V)=0 ∨ 2*(1-low)≤ ord x (rationalDerivative (b*V)) := by
        unfold b V
        rw [lc,←map_mul,rationalDerivative_extend,ix]
        have two : (2:ℤ)≤↑(2*D.k i-2:ℕ) := by omega
        exact extended_order_at_least _ _ 2 (bc.imp_right (two.trans ·))
      obtain ⟨_,contact⟩ := shifted_mixture_of_extension S p q r qn bn p2 q2 r2 i hi (cap i) x ix
      refine rows 1 me (Or.inr ⟨rfl,Or.inl lc⟩) Lin p1 ac' bc' ?_
      intro n o
      rw [lc,sub_zero]
      exact ⟨(contact n o).2.1,(contact n o).1⟩
    · have lc : low=1 := by
        unfold low squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      exact off me lc (Or.inr ⟨rfl,Or.inr lc⟩)
  · have me := square_polar_order_locator_exterior x loc
    have lc : low=0 := by
      unfold low squarePolarAllowance
      apply if_neg
      intro hx
      obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hx
      exact loc ⟨i,eq.symm⟩
    exact off me lc (Or.inl ⟨rfl,lc⟩)


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
