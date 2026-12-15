import ProximityPrize.SubmissionBinaryLower.FourthForm47
import ProximityPrize.SubmissionBinaryLower.NativePlaceFourth6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407ExteriorHasse

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500

private theorem cleared_fourth_normalization {F : Type*} [Field F] [CharP F 2]
    (a b c p q M v R T d γ : F[X])
    (pd : p^2=(a*c).derivative) (qd : q^2=(a*b).derivative) (md : M.derivative=γ^4)
    (clear : a*v^4+b*v^2*d^2+c*d^4=a*M^3*R^4+a*M^4*T^4) :
    q*v*d+p*d^2 = a*M*(γ*R)^2 := by
  have e := congrArg (fun U : F[X] => (a*U).derivative) clear
  have lhs : a*(a*v^4+b*v^2*d^2+c*d^4) = (a*v^2)^2+(a*b)*(v*d)^2+(a*c)*d^4 := by ring
  have rhs : a*(a*M^3*R^4+a*M^4*T^4) = (a^2*(M^2*M))*R^4+(a*M^2*T^2)^2 := by ring
  change (a*(a*v^4+b*v^2*d^2+c*d^4)).derivative =
    (a*(a*M^3*R^4+a*M^4*T^4)).derivative at e
  rw [lhs,rhs] at e
  simp only [derivative_add, derivative_mul (f := a*b), derivative_mul (f := a*c),
    derivative_mul (f := a^2*(M^2*M)), derivative_mul (f := a^2), derivative_mul (f := M^2),
    derivative_square, derivative_fourth, zero_mul, mul_zero, zero_add, add_zero,
    md, ← pd, ← qd] at e
  have sq : (q*v*d+p*d^2)^2 = (a*M*(γ*R)^2)^2 := by
    rw [add_pow_char _ _ 2]
    linear_combination e
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).elim id (fun h => h.trans (CharTwo.neg_eq _))

open B6407Table4Common B6407Table4Common.KerD45Data B6407TerminalResultant B6407ExteriorNative
open B6407ProfileTowerMinors B6401Params B6401KerDOrders
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

/-- Differentiate the cleared native fourth-power equation to recover the
normalized determinant factor in the true rational function field. -/
theorem native_normalized_plane_fourth {D : KerD45Data} (S : KerD45Syzygy D)
    (p q : K[X]) (pd : p^2=(D.gj 2*D.gj 0).derivative) (qd : q^2=(D.gj 2*D.gj 1).derivative)
    (R T : E) (normal : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    ∃ γ : K, γ^4=Ndom.coeff 1 ∧
      planeMap q*planeValue S+planeMap p=
        planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ)*R)^2 := by
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  obtain ⟨Nr,Dr,drn,hr⟩ := IsFractionRing.div_surjective K[X] R
  obtain ⟨Nt,Dt,dtn,ht⟩ := IsFractionRing.div_surjective K[X] T
  let d := δ*Dr*Dt
  let v := S.R*Dr*Dt
  let r := Nr*δ*Dt
  let t := Nt*δ*Dr
  have nz (f : K[X]) (fn : f ≠ 0) : planeMap f ≠ 0 :=
    fun h => fn ((IsFractionRing.injective K[X] E) (by simpa using h))
  have dnδ : δ ≠ 0 := fun h => S.hp ((comp_X_sq_eq_zero_iff _).mp h)
  have dnDr := nonZeroDivisors.ne_zero drn
  have dnDt := nonZeroDivisors.ne_zero dtn
  have dn : d ≠ 0 := mul_ne_zero (mul_ne_zero dnδ dnDr) dnDt
  have dn' := nz d dn
  have δn' := nz δ dnδ
  have Drn' := nz Dr dnDr
  have Dtn' := nz Dt dnDt
  have an' := nz a D.g2_ne_zero
  have hv : planeValue S=planeMap v/planeMap d := by
    change planeMap S.R/planeMap δ = _
    simp only [d,v,map_mul]
    field_simp
  have hR : R=planeMap r/planeMap d := by
    rw [← hr]
    simp only [d,r,map_mul]
    field_simp
  have hT : T=planeMap t/planeMap d := by
    rw [← ht]
    simp only [d,t,map_mul]
    field_simp
  have normalP : a*v^4+b*v^2*d^2+c*d^4=a*Ndom^3*r^4+a*Ndom^4*t^4 := by
    apply IsFractionRing.injective K[X] E
    simp only [map_add,map_mul,map_pow]
    rw [(mapped_native_contact_forms S).1,hv,hR,hT] at normal
    simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
    change (planeMap a*(planeMap v/planeMap d)^4+planeMap b*(planeMap v/planeMap d)^2+
      planeMap c)/planeMap a = _ at normal
    field_simp at normal
    linear_combination normal
  let γ := (frobEquiv K).symm ((frobEquiv K).symm (Ndom.coeff 1))
  have gamma : γ^4=Ndom.coeff 1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    dsimp only [γ]
    rw [frobEquiv_symm_sq,frobEquiv_symm_sq]
  have md : Ndom.derivative=(C γ)^4 := by
    rw [locator_structure.1,← map_pow,gamma]
  have e := cleared_fourth_normalization a b c p q Ndom v r t d (C γ) pd qd md normalP
  have e' := congrArg planeMap e
  simp only [map_add,map_mul,map_pow] at e'
  refine ⟨γ,gamma,?_⟩
  rw [hv,hR]
  field_simp
  linear_combination e'

/-- The native zero-P₀ branch supplies a nonzero normalized determinant root
from the fourth-power form and the native minor identities. -/
theorem native_beta_determinant_of_profile {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (gate : FourthForm47 D)
    (p q r : K[X]) (pd : p^2=(D.gj 2*D.gj 0).derivative)
    (qd : q^2=(D.gj 2*D.gj 1).derivative) (rd : r^2=(D.gj 1*D.gj 0).derivative) :
    ∃ T rootK : E, T ≠ 0 ∧ rootK ≠ 0 ∧ rootK = planeMap (D.gj 2)*T^2 ∧
      (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 := by
  obtain ⟨R,T,normal⟩ := native_fourth_normal_form_of_47 S gate (Or.inl p0)
  obtain ⟨γ,_,form⟩ := native_normalized_plane_fourth S p q pd qd R T normal
  let δ := S.p.comp (X^2)
  let U := planeMap (C γ)*R
  let rootK := planeMap (D.gj 2)*U^2
  have nz (f : K[X]) (hn : f ≠ 0) : planeMap f ≠ 0 :=
    fun z => hn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have dn := nz δ (fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z))
  have Mn : planeMap Ndom ≠ 0 := nz _ (fun h => by
    have d := (locator_structure.1)
    have hc := locator_structure.2.1
    rw [h,derivative_zero,coeff_zero,C_0] at d
    exact hc (by rw [h,coeff_zero]))
  have pp : (planeMap p)^2 = planeMap (D.gj 2*D.gj 0).derivative := by rw [← map_pow,pd]
  have qq : (planeMap q)^2 = planeMap (D.gj 2*D.gj 1).derivative := by rw [← map_pow,qd]
  have rr : (planeMap r)^2 = planeMap (D.gj 1*D.gj 0).derivative := by rw [← map_pow,rd]
  have centre : planeMap r = planeMap q*(planeValue S)^2 := by
    let s := (planeMap r+planeMap q*(planeValue S)^2)/(planeMap Ndom)^2
    have e := mapped_native_shifted_minor S (planeMap q) (planeMap r) (planeMap Ndom) s Mn qq rr rfl
    rw [p0,zero_comp,map_zero] at e
    have zs := sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero 3 dn)
      (pow_ne_zero 4 Mn)))
    have h : planeMap r+planeMap q*(planeValue S)^2=0 :=
      (div_eq_zero_iff.mp zs).resolve_right (pow_ne_zero 2 Mn)
    exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  have det : (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 := by
    have form' : planeMap q*planeValue S+planeMap p = planeMap Ndom*rootK := by
      dsimp only [rootK,U]
      rw [← mul_assoc]
      exact form
    calc
      _ = (planeMap q*planeValue S+planeMap p)^2 := by rw [centre,add_pow_char _ _ 2,mul_pow]; ring
      _ = _ := by rw [form',mul_pow]
  have k4 := mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (rootK^2)
    pp qq rr det.symm
  have qn := nz (S.Q2.comp (X^2)) (fun z => S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp z))
  have kn : rootK ≠ 0 := by
    intro h
    simp only [h,zero_pow (by decide : 2≠0),mul_zero] at k4
    exact mul_ne_zero (pow_ne_zero 2 dn) qn k4.symm
  have Un : U ≠ 0 := fun h => kn (by simp [rootK,h])
  exact ⟨U,rootK,Un,kn,rfl,det⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
