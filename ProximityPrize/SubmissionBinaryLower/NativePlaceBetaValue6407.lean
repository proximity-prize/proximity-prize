import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {F : Type*} [Field F] [CharP F 2]

/-- The zero-P₀ companion equation already determines a square ratio
before any flat-ratio or Frobenius assumption. -/
theorem zero_P0_companion_fourth (a b c p q r v M f O R T lam : F)
    (an : a≠0) (Mn₀ : M≠0) (prod : a*b=M*f) (qSq : q^2=lam*f+M*O^2)
    (centre : r=q*v^2) (wr : a*r^2+b*p^2+c*q^2=0)
    (norm : (q*v+p)^2=lam*M^2*a^2*R^4)
    (form : (a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4) : T^4*q^2=R^4*O^2 := by
  let hv := a*v^4+b*v^2+c
  have hq : hv*q^2=b*(q*v+p)^2 := by
    rw [centre,mul_pow,← pow_mul] at wr
    unfold hv
    rw [add_pow_char _ _ 2,mul_pow]
    linear_combination wr-CharTwo.two_eq_zero (R := F)*b*p^2
  have h : hv=(M^3*R^4+M^4*T^4)*a := (div_eq_iff an).mp form
  have hp : b*(lam*M^2*a^2*R^4)=a*lam*f*M^3*R^4 := by
    linear_combination (lam*M^2*a*R^4)*prod
  rw [norm,hp,h] at hq
  have k : a*M^4*(T^4*q^2-R^4*O^2)=0 := by
    linear_combination hq - a*M^3*R^4*qSq - CharTwo.two_eq_zero (R := F)*a*M^4*R^4*O^2
  exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (mul_ne_zero an (pow_ne_zero 4 Mn₀)))

theorem beta_value_of_companion (a b c q v M Mn O d e R T : F)
    (an : a≠0) (qn : q≠0) (dn : d≠0) (en : e≠0) (on : O≠0)
    (qT : T^4*q^2=R^4*O^2) (ratio : q/O=(d/e)^4)
    (form : (a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4)
    (source : Mn=M*e^8+d^8) :
    T=R*e^2/d^2 ∧ c=a*v^4+b*v^2+a*M^3*Mn*R^4/d^8 := by
  let hv := a*v^4+b*v^2+c
  have h : hv=(M^3*R^4+M^4*T^4)*a := (div_eq_iff an).mp form
  have qE : q*e^4=O*d^4 := by
    rw [div_pow] at ratio
    field_simp at ratio
    linear_combination ratio
  have qE2 : q^2*e^8=O^2*d^8 := by
    have e := congrArg (fun z : F => z^2) qE
    simpa only [mul_pow,← pow_mul] using e
  have t4 : (T*d^2)^4=(R*e^2)^4 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 qn)
    linear_combination d^8*qT - R^4*qE2
  have inj2 {u z : F} (eq : u^2=z^2) : u=z :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h => h.trans (CharTwo.neg_eq _))
  have te : T=R*e^2/d^2 := by
    apply (eq_div_iff (pow_ne_zero 2 dn)).mpr
    rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul] at t4
    exact inj2 (inj2 t4)
  refine ⟨te,?_⟩
  have h' : hv=a*M^3*Mn*R^4/d^8 := by
    rw [h,te,source]
    field_simp
    ring
  dsimp only [hv] at h'
  linear_combination h' - CharTwo.two_eq_zero (R := F)*(a*v^4+b*v^2)



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
