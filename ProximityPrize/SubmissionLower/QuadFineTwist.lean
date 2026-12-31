import ProximityPrize.SubmissionLower.QuadFineEdge

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


section
variable {S : Type} [CommRing S] [IsDomain S]
def scale (c : Coef S) (d : S) : Coef S :=
  ⟨d*c.E,d*c.e,d*c.p,d*c.q,d*c.r,d*c.s,d*c.t,d*c.l⟩

theorem scale_data (c : Coef S) (d : S) :
    (normal (scale c d)).u 1=d^2*(normal c).u 1 ∧
    (normal (scale c d)).w 1=d^4*(normal c).w 1 ∧
    (normal (scale c d)).a 1=d^6*(normal c).a 1 ∧
    (normal (scale c d)).b 1=d^8*(normal c).b 1 := by
  simp only [scale,normal,Coef.a,Coef.b,Coef.f,Coef.u,Coef.w]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem uq_split (w D g w' D' g' : S)
    (h : (X-C w)^2*((X-C D)^2-4*C g)=(X-C w')^2*((X-C D')^2-4*C g'))
    (hg : g≠0) (h2 : (2:S)≠0) (h4 : (4:S)≠0) :
    w=w' ∧ D=D' ∧ g=g' := by
  have he : w=w' := by
    by_contra hw
    have hww := sub_ne_zero.mpr (Ne.symm hw)
    have hx := congrArg (eval w') h
    simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_ofNat,sub_self,
      zero_pow (by decide : 2≠0),zero_mul] at hx
    have hv := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 hww)
    have ht := congrArg (eval w') (congrArg derivative h)
    simp only [derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,
      derivative_ofNat,eval_mul,eval_add,eval_sub,eval_pow,eval_natCast,eval_X,eval_C,
      eval_ofNat,eval_zero,eval_one,sub_self,hv,Nat.reduceSub,pow_one,zero_pow (by decide : 2≠0),
      zero_add,add_zero,sub_zero,zero_mul,mul_zero,mul_one,Nat.cast_ofNat] at ht
    have hD := (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hww))).resolve_left h2
    rw [hD,zero_pow (by decide : 2≠0),zero_sub,neg_eq_zero] at hv
    exact mul_ne_zero h4 hg hv
  subst w'
  have ht := mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero w)) h
  have hD := congrArg (eval 0) (congrArg derivative ht)
  simp only [derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,
    derivative_ofNat,eval_mul,eval_add,eval_sub,eval_pow,eval_natCast,eval_X,eval_C,
    eval_ofNat,eval_zero,eval_one,Nat.reduceSub,pow_one,sub_zero,zero_mul,mul_zero,mul_one,
    zero_add,add_zero,Nat.cast_ofNat] at hD
  have hv : D=D' := by
    apply mul_left_cancel₀ h2
    linear_combination -hD
  subst D'
  have hs := congrArg (eval D) ht
  simp only [eval_mul,eval_sub,eval_ofNat,eval_C,eval_X,sub_self] at hs
  exact ⟨rfl,rfl,mul_left_cancel₀ h4 (by linear_combination -hs)⟩
end

variable {c : Coef K[X]}
theorem Roots.scaled (r : Roots c) (d d' : K[X]) (hd : d*d'=1) :
    (X^2+C ((normal (scale c d)).u 1)*X+C ((normal (scale c d)).w 1))^2+
     4*(C ((normal (scale c d)).a 1)*X+C ((normal (scale c d)).b 1)) =
    (X-C (d^2*r.w))^2*((X-C (d^2*r.D))^2-4*C (d^4*r.g)) := by
  obtain ⟨hu,hw,ha,hb⟩ := scale_data c d
  rw [hu,hw,ha,hb]
  have hI : Function.Injective (fun F : Polynomial (Polynomial K) => F.comp (C (d^2)*X)) := by
    intro A B hab
    have hh := congrArg (fun F : Polynomial (Polynomial K) => F.comp (C (d'^2)*X)) hab
    simpa only [comp_assoc,mul_comp,C_comp,X_comp,←mul_assoc,←map_mul,←mul_pow,hd,
      one_pow,map_one,one_mul,comp_X] using hh
  apply hI
  simp only [add_comp,pow_comp,mul_comp,sub_comp,X_comp,C_comp,ofNat_comp,map_mul,map_pow]
  linear_combination (C d)^8*r.exactEq

theorem Roots.twist [CharP K 2130706433] (r : Roots c) (τ : K →+* K) (d : K)
    (hd : d≠0) (hc : c.map (mapRingHom τ)=scale c (C d)) :
    r.w.map τ=C (d^2)*r.w ∧ r.D.map τ=C (d^2)*r.D ∧ r.g.map τ=C (d^4)*r.g := by
  let ψ := mapRingHom τ
  have he := congrArg (Polynomial.map ψ) r.exactEq
  simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,
    Polynomial.map_ofNat] at he
  have he₀ : (normal c).map ψ=normal (scale c (C d)) := by rw [←normalize_map,hc]
  have hu : ψ ((normal c).u 1)=(normal (scale c (C d))).u 1 := by rw [←he₀];simp [Coef.u,Coef.map,map_ofNat]
  have hw : ψ ((normal c).w 1)=(normal (scale c (C d))).w 1 := by rw [←he₀];simp [Coef.w,Coef.f,Coef.map,map_ofNat]
  have ha : ψ ((normal c).a 1)=(normal (scale c (C d))).a 1 := by rw [←he₀];simp [Coef.a,Coef.f,Coef.map]
  have hb : ψ ((normal c).b 1)=(normal (scale c (C d))).b 1 := by rw [←he₀];simp [Coef.b,Coef.f,Coef.map]
  rw [hu,hw,ha,hb] at he
  have h2 : (2:K) ≠ 0 := by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp (by decide))
  have h4 : (4:K) ≠ 0 := by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp (by decide))
  rw [map_pow,map_pow]
  exact uq_split _ _ _ _ _ _ (he.symm.trans (r.scaled (C d) (C d⁻¹) (by rw [←map_mul,mul_inv_cancel₀ hd,map_one])))
    (Polynomial.map_ne_zero r.ne) (by simpa only [map_ofNat] using C_ne_zero.mpr h2) (by simpa only [map_ofNat] using C_ne_zero.mpr h4)

end Fine

end Aster71.Plane.QuadTaylor.Singular
end
