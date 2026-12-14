import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceNonzeroSquareContacts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative
open B6407TerminalResultant B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6900

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

noncomputable def nativeDifferentiatedProduct (D : KerD45Data) (q : K[X]) : E :=
  rationalDerivative (planeMap q*rationalOdd (nativeBetaCoefficient D))

noncomputable def nativeShiftedQuotient {D : KerD45Data} (S : KerD45Syzygy D) (q r : K[X]) : E :=
  (planeMap r+planeMap q*(planeValue S)^2)/(planeMap Ndom)^2

noncomputable def nativeDeterminantValue (p q r : K[X]) : E :=
  ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun e => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))

private theorem mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem native_determinant_nonzero {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    nativeDeterminantValue p q r≠0 := by
  have e : (planeMap Ndom)^2*nativeDeterminantValue p q r=(planeMap p)^2+planeMap q*planeMap r := by
    unfold nativeDeterminantValue
    rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ mn)]
  have z := mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom)
    (nativeDeterminantValue p q r) (by rw [←map_pow,p2]) (by rw [←map_pow,q2])
    (by rw [←map_pow,r2]) e
  intro h
  simp only [h,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at z
  exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)))
    (nz _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)) z.symm

private theorem fifth_derivative {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
    (M : FractionRing F[X]) :
    rationalDerivative (M^5)=M^4*rationalDerivative M := by
  rw [show (5:ℕ)=4+1 by decide,pow_add,pow_one,rationalDerivative_mul,
    rationalDerivative_fourth,zero_mul,zero_add]

private theorem rational_quartic_companion {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
    (a b c M f O lam q r v R T : FractionRing F[X])
    (ab : a*b=M*f) (Mf : rationalDerivative f=O^2)
    (Md : rationalDerivative M=lam)
    (qd : rationalDerivative (a*b)=q^2) (rd : rationalDerivative (b*c)=r^2)
    (h : a*v^4+b*v^2+c=a*(M^3*R^4+M^4*T^4)) :
    q*v^2+r=M^2*(O*R^2+q*T^2) := by
  let H := a*v^4+b*v^2+c
  have qf : q^2=lam*f+M*O^2 := by
    rw [←qd,ab,rationalDerivative_mul,Md,Mf]
  have e₁ : rationalDerivative (b*H)=(q*v^2+r)^2 := by
    have e : b*H=(a*b)*v^4+b^2*v^2+b*c := by unfold H; ring
    rw [e,rationalDerivative_add,rationalDerivative_add,rationalDerivative_mul (a*b) _,
      rationalDerivative_mul (b^2) _,rationalDerivative_fourth,rationalDerivative_square,
      rationalDerivative_square,qd,rd,mul_zero,zero_mul,mul_zero,add_zero,zero_add,
      add_pow_char _ _ 2,mul_pow,←pow_mul] <;> ring
  have e₂ : rationalDerivative (b*H)=(M^2*(O*R^2+q*T^2))^2 := by
    have e : b*H=M^4*f*R^4+M^5*f*T^4 := by
      unfold H
      rw [h]
      linear_combination (M^3*R^4+M^4*T^4)*ab
    have first : rationalDerivative (M^4*f*R^4)=M^4*O^2*R^4 := by
      rw [rationalDerivative_mul,rationalDerivative_mul,rationalDerivative_fourth,
        rationalDerivative_fourth,Mf,zero_mul,zero_add,mul_zero,add_zero]
    have second : rationalDerivative (M^5*f*T^4)=M^4*q^2*T^4 := by
      rw [rationalDerivative_mul,rationalDerivative_mul,fifth_derivative,Md,Mf,
        rationalDerivative_fourth,mul_zero,add_zero,qf]
      ring
    rw [e,rationalDerivative_add,first,second,mul_pow,add_pow_char _ _ 2,mul_pow,mul_pow,
      ←pow_mul,←pow_mul,←pow_mul]
    ring
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (e₁.symm.trans e₂)).elim id
    (fun h => h.trans (CharTwo.neg_eq _))

/-- The general companion, determinant, and derivative identities in the
actual fraction field. This uses the given fourth form and true Wronskians. -/
theorem native_general_companion {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    let v := planeValue S
    let M := planeMap Ndom
    let a := planeMap (D.gj 2)
    let O := rationalOdd (nativeBetaCoefficient D)
    let lam := planeMap (C (Ndom.coeff 1))
    let k := ((planeMap p)^2+planeMap q*planeMap r)/M^2
    planeMap q*v^2+planeMap r=M^2*(O*R^2+planeMap q*T^2) ∧
    k=lam*a^2*R^4+planeMap q*O*R^2+(planeMap q)^2*T^2 ∧
    rationalDerivative k=rationalDerivative (planeMap q*O)*R^2 := by
  let v := planeValue S
  let M := planeMap Ndom
  let a := planeMap (D.gj 2)
  let b := planeMap (D.gj 1)
  let c := planeMap (D.gj 0)
  let f := nativeBetaCoefficient D
  let O := rationalOdd f
  let lam := planeMap (C (Ndom.coeff 1))
  let k := ((planeMap p)^2+planeMap q*planeMap r)/M^2
  have Md : rationalDerivative M=lam := by
    dsimp only [M,lam]
    rw [rationalDerivative_algebraMap,locator_structure.1]
  have ab : a*b=M*f := by
    unfold a b M f nativeBetaCoefficient
    rw [←map_mul,mul_comm (planeMap Ndom),div_mul_cancel₀ _ mn]
  have fn : rationalDerivative f=O^2 := rfl
  have qf : rationalDerivative (a*b)=(planeMap q)^2 := by
    unfold a b
    rw [←map_mul,rationalDerivative_algebraMap,←q2,map_pow]
  have rf : rationalDerivative (b*c)=(planeMap r)^2 := by
    unfold b c
    rw [←map_mul,rationalDerivative_algebraMap,←r2,map_pow]
  have form : (a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4 := by
    rw [(mapped_native_contact_forms S).1] at norm
    simpa only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] using norm
  have H : a*v^4+b*v^2+c=a*(M^3*R^4+M^4*T^4) :=
    ((div_eq_iff (nz _ D.g2_ne_zero)).mp form).trans (mul_comm _ _)
  have comp := rational_quartic_companion a b c M f O lam (planeMap q) (planeMap r) v R T ab fn Md qf rf H
  obtain ⟨gamma,gamma4,line⟩ := native_normalized_plane_fourth S p q p2 q2 R T norm
  have g : (planeMap (C gamma))^4=lam := by rw [←map_pow,←C_pow,gamma4]
  have sq : (planeMap q*v+planeMap p)^2=lam*M^2*a^2*R^4 := by
    change (planeMap q*v+planeMap p)^2=_ 
    rw [show planeMap q*v+planeMap p=M*a*(planeMap (C gamma)*R)^2 from line,
      mul_pow,mul_pow,←pow_mul,mul_pow,g]
    ring
  have rhs : k=lam*a^2*R^4+planeMap q*O*R^2+(planeMap q)^2*T^2 := by
    unfold k
    apply (div_eq_iff (pow_ne_zero 2 mn)).mpr
    rw [add_pow_char _ _ 2,mul_pow] at sq
    linear_combination sq+(planeMap q)*comp-((planeMap q)^2*v^2)*CharTwo.two_eq_zero (R:=E)
  refine ⟨comp,rhs,?_⟩
  change rationalDerivative k=rationalDerivative (planeMap q*O)*R^2
  have ld : rationalDerivative lam=0 := by
    dsimp only [lam]
    rw [rationalDerivative_algebraMap,derivative_C,map_zero]
  have h₁ : rationalDerivative (lam*a^2*R^4)=0 := by
    rw [rationalDerivative_mul,rationalDerivative_mul,rationalDerivative_fourth,
      rationalDerivative_square,ld,zero_mul,mul_zero,add_zero,zero_mul,mul_zero,add_zero]
  have h₂ : rationalDerivative ((planeMap q)^2*T^2)=0 := by
    rw [←mul_pow,rationalDerivative_square]
  rw [rhs,rationalDerivative_add,rationalDerivative_add,h₁,h₂,zero_add,add_zero,
    rationalDerivative_mul,rationalDerivative_square,mul_zero,add_zero]


theorem native_shifted_main_polar_relation {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    planeMap q*nativeShiftedQuotient S q r=
      nativeDeterminantValue p q r+
        planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4 := by
  obtain ⟨u,k,_⟩ := native_general_companion S p q r p2 q2 r2 R T norm
  let qM := planeMap q
  let b := planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
  have bQ : nativeShiftedQuotient S q r=
      rationalOdd (nativeBetaCoefficient D)*R^2+qM*T^2 := by
    unfold nativeShiftedQuotient
    rw [add_comm (planeMap r),u,mul_comm ((planeMap Ndom)^2),
      mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
  change nativeDeterminantValue p q r=b+qM*rationalOdd (nativeBetaCoefficient D)*R^2+qM^2*T^2 at k
  rw [bQ,k]
  linear_combination -b*CharTwo.two_eq_zero (R:=E)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
