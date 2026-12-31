import ProximityPrize.SubmissionLower.QuadFineTwist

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


variable {c : Coef K[X]}

structure Clash (r : Roots c) (p q : Point c) (τ : K →+* K) (d x : K) where
  A : K[X]
  B : K[X]
  A' : K[X]
  B' : K[X]
  left : factors r.w r.D r.g p.N p.Y A B
  right : factors r.w r.D r.g q.N q.Y A' B'
  shiftA : A.map τ=C (d^2)*A'
  shiftB : B.map τ=C (d^2)*B'
  degA : A.natDegree=A'.natDegree
  degB : B.natDegree=B'.natDegree
  meetA : A.eval x=A'.eval x
  meetB : B.eval x=B'.eval x
  altA : ¬ ∃ u : K, A'=C u*A
  altB : ¬ ∃ u : K, B'=C u*B
  nonzero : A≠0 ∧ B≠0
  order : 1 ≤ A.natDegree ∧ 1 ≤ B.natDegree ∧ A.natDegree+B.natDegree ≤ 4
  simple : A.eval x ≠ B.eval x
  distinct : ∃ i j : ℕ, A.coeff i * B.coeff j ≠ A.coeff j * B.coeff i

theorem clash [CharP K 2130706433] (r : Roots c) (p q : Point c) (τ : K →+* K) (d x : K)
    (hd : d≠0) (hc : c.map (mapRingHom τ)=scale c (C d))
    (hτ : p.V.map τ=q.V) (hτ' : p.W.map τ=q.W)
    (hx : p.V.eval x=q.V.eval x) (hw : p.Y.eval x=q.Y.eval x)
    (hneq : p.V≠q.V) (hn : p.Y.eval x≠0) : Nonempty (Clash r p q τ d x) := by
  have hN : p.N.map τ=C (d^2)*q.N := by
    have h₁ : c.e.map τ=C d*c.e := congrArg Coef.e hc
    rw [Point.N,Point.N,Polynomial.map_mul,Polynomial.map_pow,hτ,h₁,map_pow,mul_pow,mul_assoc]
  have hY : p.Y.map τ=C (d^4)*q.Y := by
    have h₁ : c.e.map τ=C d*c.e := congrArg Coef.e hc
    have h₂ : c.E.map τ=C d*c.E := congrArg Coef.E hc
    have h₃ : c.p.map τ=C d*c.p := congrArg Coef.p hc
    have h₄ : c.q.map τ=C d*c.q := congrArg Coef.q hc
    simp only [Point.Y,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
      Polynomial.map_add,hτ,hτ',h₁,h₂,h₃,h₄,map_pow]
    ring
  obtain ⟨A,B,A',B',h,h',ha,hb⟩ := Point.both x hx hw hn r hneq
  have hnx : p.N.eval x=q.N.eval x := by rw [Point.N,Point.N,eval_mul,eval_mul,hx]
  have hyx := hw
  obtain ⟨hg,hu,hv⟩ := h
  obtain ⟨hg',hu',hv'⟩ := h'
  have h2 : (2:K) ≠ 0 := by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp (by decide))
  have h2' : (2:K[X]) ≠ 0 := by simpa only [map_ofNat] using C_ne_zero.mpr h2
  have hδ : C (d^2)≠0 := C_ne_zero.mpr (pow_ne_zero _ hd)
  obtain ⟨h1,h3,h4⟩ := r.twist τ d hd hc
  have h₀ : (q.N-r.w) ≠ 0 := by
    intro e;rw [hyx,hv',e,zero_mul,eval_zero] at hn;exact hn rfl
  have hm := congrArg (Polynomial.map τ) hu
  rw [Polynomial.map_add,Polynomial.map_add,hN,h3,hu'] at hm
  have hs : A.map τ-B.map τ = C (d^2)*(A'-B') := by
    have hy := congrArg (Polynomial.map τ) hv
    rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_sub,hY,hN,h1,←mul_sub,hv'] at hy
    apply mul_left_cancel₀ (mul_ne_zero hδ h₀)
    rw [←hy,show C (d^4) = C (d^2)^2 by simp only [map_pow];ring]
    ring
  have ha' : A.map τ=C (d^2)*A' := by
    apply mul_left_cancel₀ h2'
    linear_combination -hm + hs
  have hb' : B.map τ=C (d^2)*B' := by
    apply mul_left_cancel₀ h2'
    linear_combination -hm - hs
  have hx₁ : A.eval x+B.eval x=A'.eval x+B'.eval x := by
    rw [hu,hu',eval_add,eval_add,eval_add,eval_add] at hnx
    linear_combination hnx
  have hx₂ : A.eval x-B.eval x=A'.eval x-B'.eval x := by
    rw [hv,eval_mul,eval_sub,eval_sub] at hn
    rw [hv,hv',eval_mul,eval_mul,eval_sub,eval_sub,eval_sub,eval_sub,←hnx] at hyx
    exact mul_left_cancel₀ (left_ne_zero_of_mul hn) hyx
  have hdeg {F F' : K[X]} (hs : F.map τ=C (d^2)*F') : F.natDegree=F'.natDegree := by
    have h := congrArg natDegree hs
    rwa [natDegree_map,natDegree_C_mul (pow_ne_zero 2 hd)] at h
  have hpn {F F' : K[X]} (ht : F.natDegree=F'.natDegree) (hf : F≠0)
      (hh : ¬∃u:K,F'=C u*F) : 1 ≤ F.natDegree := by
    by_contra! hn
    have hv := eq_C_of_natDegree_eq_zero (show F.natDegree=0 by omega)
    have hu := eq_C_of_natDegree_eq_zero (show F'.natDegree=0 by omega)
    have hh' : F.coeff 0 ≠ 0 := C_ne_zero.mp (hv ▸ hf)
    apply hh
    refine ⟨F'.coeff 0/F.coeff 0,?_⟩
    conv_rhs => rhs;rw [hv]
    rw [←map_mul,div_mul_cancel₀ _ hh',←hu]
  have ha₀ := left_ne_zero_of_mul (show A*B≠0 from hg.symm ▸ r.ne)
  have hb₀ := right_ne_zero_of_mul (show A*B≠0 from hg.symm ▸ r.ne)
  refine ⟨A,B,A',B',⟨hg,hu,hv⟩,⟨hg',hu',hv'⟩,ha',hb',hdeg ha',hdeg hb',
    mul_left_cancel₀ h2 (by linear_combination hx₁+hx₂),
    mul_left_cancel₀ h2 (by linear_combination hx₁-hx₂),ha,hb,⟨ha₀,hb₀⟩,
    ⟨hpn (hdeg ha') ha₀ ha,hpn (hdeg hb') hb₀ hb,?_⟩,?_,?_⟩
  · rw [←natDegree_mul ha₀ hb₀,hg]; exact r.gw
  · rw [hv,eval_mul,eval_sub,eval_sub] at hn
    exact sub_ne_zero.mp (right_ne_zero_of_mul hn)
  · by_contra! heq
    let i := A.natDegree
    have hi : A.coeff i ≠ 0 := leadingCoeff_ne_zero.mpr ha₀
    let u := B.coeff i/A.coeff i
    have hu₀ : B=C u*A := by
      ext j
      rw [coeff_C_mul]; unfold u; rw [div_mul_eq_mul_div,eq_div_iff hi]
      linear_combination heq i j
    have hu' : B'=C (τ u)*A' := by
      apply mul_left_cancel₀ hδ
      rw [←hb',hu₀,Polynomial.map_mul,map_C,ha',mul_left_comm]
    have hu₁ : τ u*A'.eval x=u*A.eval x := by
      have hbv : B.eval x=B'.eval x := mul_left_cancel₀ h2 (by linear_combination hx₁-hx₂)
      rw [hu₀,hu',eval_mul,eval_mul,eval_C,eval_C] at hbv
      exact hbv.symm
    have hxA : A.eval x=A'.eval x := mul_left_cancel₀ h2 (by linear_combination hx₁+hx₂)
    have hnA : A.eval x≠0 := by
      intro hzero
      rw [hv,hu₀,eval_mul,eval_sub,eval_sub,eval_mul,hzero,mul_zero,sub_self,mul_zero] at hn
      exact hn rfl
    rw [←hxA] at hu₁
    have hfix := mul_right_cancel₀ hnA hu₁
    have hu₂ : C u≠0 := left_ne_zero_of_mul (hu₀ ▸ hb₀)
    have hpow : A^2=A'^2 := by
      apply mul_left_cancel₀ hu₂
      rw [hu',hfix] at hg'
      rw [hu₀] at hg
      linear_combination hg-hg'
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hpow with hq|hq
    · exact ha ⟨1,by rw [map_one,one_mul,hq]⟩
    exact ha ⟨-1,by rw [map_neg,map_one,hq,neg_mul,one_mul,neg_neg]⟩

end Fine

end Aster71.Plane.QuadTaylor.Singular
end
