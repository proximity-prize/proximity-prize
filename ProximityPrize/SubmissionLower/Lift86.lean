import ProximityPrize.SubmissionLower.Shift84

/-! Each extra order of divisibility by the moving linear denominator
costs at most one scalar equation, even for the constant denominator. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Koala6986.Lift
open Polynomial Koala6984.Fractional
open scoped Polynomial
noncomputable section
variable {F:Type*} [Field F]

private theorem single (D:F[X]) (hd:D ≠ 0) (hD:D.natDegree ≤ 1) (w:ℕ) :
    ∃ a : F[X] →ₗ[F] F, ∀ P:F[X], P.natDegree ≤ w+1 → a P=0 →
      ∃ s:F[X], P=s*D ∧ s.natDegree ≤ w := by
  by_cases dc:D.natDegree=0
  · obtain ⟨c,rfl⟩:=natDegree_eq_zero.mp dc
    refine ⟨lcoeff F (w+1),?_⟩
    intro P hP e
    have hc:c ≠ 0:=by simpa using hd
    refine ⟨P*C c⁻¹,by rw [mul_assoc, ← map_mul,inv_mul_cancel₀ hc,map_one,mul_one],?_⟩
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases h:n=w+1
    · subst n;exact e
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have he:D.degree=1:=by rw [degree_eq_natDegree hd,show D.natDegree=1 by omega];rfl
  obtain ⟨x,hx⟩:=exists_root_of_degree_eq_one he
  have ha:=associated_of_dvd_of_degree_eq (dvd_iff_isRoot.mpr hx) (by rw [degree_X_sub_C,he])
  refine ⟨(aeval x).toLinearMap,?_⟩
  intro P hP hz
  have hp:P.IsRoot x:=by simpa [IsRoot] using hz
  have hdiv:D ∣ P:=dvd_trans ha.symm.dvd (dvd_iff_isRoot.mpr hp)
  obtain ⟨s,rfl⟩:=hdiv
  refine ⟨s,mul_comm _ _,?_⟩
  by_cases hs:s=0
  · simp [hs]
  rw [natDegree_mul hd hs] at hP
  omega

theorem equations (D:F[X]) (hd:D ≠ 0) (hD:D.natDegree ≤ 1) (w:ℕ) :
    ∃ a : ℕ → F[X] →ₗ[F] F, ∀ (P:F[X]) (l u:ℕ), l≤u → u≤w →
      Bundle D l (w-l) P → (∀ k,l≤k → k<u → a k P=0) → Bundle D u (w-u) P := by
  have lift (k:ℕ) : ∃ g:F[X] →ₗ[F] F[X], ∀ x, g (x*D^k)=x:=by
    let m:=LinearMap.mulLeft F (D^k)
    have h:Function.Injective m:=fun x y e => mul_left_cancel₀ (pow_ne_zero _ hd) e
    obtain ⟨g,hg⟩:=LinearMap.exists_leftInverse_of_injective m (LinearMap.ker_eq_bot.mpr h)
    exact ⟨g,fun x => by rw [mul_comm];exact DFunLike.congr_fun hg x⟩
  choose g hg using lift
  choose a ha using single D hd hD
  refine ⟨fun k => (a (w-(k+1))).comp (g k),?_⟩
  intro P l u hu
  induction u,hu using Nat.le_induction with
  | base => exact fun _ hp _ => hp
  | succ k hk ih =>
    intro hw hp tests
    obtain ⟨s,es,ds⟩:=ih (by omega) hp (fun i hi hi' => tests i hi (by omega))
    have ht:=tests k hk (by omega)
    rw [LinearMap.comp_apply,es,hg] at ht
    obtain ⟨r,er,dr⟩:=ha (w-(k+1)) s (by omega) ht
    exact ⟨r,by rw [es,er,pow_succ',mul_assoc],dr⟩

theorem lower {D P:F[X]} (hD:D.natDegree ≤ 1) {l u w:ℕ} (h:l≤u) (hw:u≤w)
    (hp:Bundle D u (w-u) P) : Bundle D l (w-l) P := by
  obtain ⟨s,hs,ds⟩:=hp
  refine ⟨s*D^(u-l),by rw [hs,mul_assoc,← pow_add,Nat.sub_add_cancel h],?_⟩
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow]
  nlinarith [Nat.sub_add_cancel h,Nat.sub_add_cancel hw,Nat.sub_add_cancel (h.trans hw)]

end
end Koala6986.Lift
