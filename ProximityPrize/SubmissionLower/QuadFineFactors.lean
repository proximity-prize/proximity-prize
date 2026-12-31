import ProximityPrize.SubmissionLower.QuadFineRoots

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

def factors {S : Type} [CommRing S] (w D g N Y A B : S) : Prop :=
    A*B=g ∧ N=D+A+B ∧ Y=(N-w)*(A-B)

theorem make_factors {S : Type} [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Algebra K S] [CharP K 2130706433]
    {w D g N Y : S} (hN : N-w ≠ 0) (he : Y^2=(N-w)^2*((N-D)^2-4*g)) :
    ∃ A B : S, factors w D g N Y A B := by
  have h2 : (2:K) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp (by decide))
  have h4 : (4:S) ≠ 0 := by
    have : (4:K) ≠ 0 := by
      simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp (by decide))
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap K S) (algebraMap K S).injective).mpr this
  obtain ⟨J,hJ⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show (N-w)^2 ∣ Y^2 from ⟨_,he⟩)
  have he' : J^2=(N-D)^2-4*g := by
    rw [hJ,mul_pow] at he
    exact mul_left_cancel₀ (pow_ne_zero _ hN) he
  let A := algebraMap K S ((2:K)⁻¹) * (J+(N-D))
  have hA : 2*A = J+(N-D) := by
    have : (2:S)*algebraMap K S ((2:K)⁻¹) = 1 := by
      rw [←map_ofNat (algebraMap K S) 2,←map_mul,mul_inv_cancel₀ h2,map_one]
    unfold A;rw [←mul_assoc,this,one_mul]
  refine ⟨A,N-D-A,?_,by ring,?_⟩
  · apply mul_left_cancel₀ h4
    linear_combination -(he') + (J+(N-D)-2*A-2*J)*hA
  · linear_combination hJ - (N-w)*hA

theorem Roots.on_curve {S : Type} [CommRing S] (r : Roots c) (φ : K[X] →+* S)
    {N J : S} (he : ((normal c).map φ).eqn 1 N J) :
    (((normal c).map φ).spectral 1 N J)^2=
      (N-φ r.w)^2*((N-φ r.D)^2-4*φ r.g) := by
  have hh := (normal c).discr_map φ (x:=1) N J (by rwa [map_one])
  have h := congrArg (eval₂ φ N) r.exactEq
  simp only [eval₂_add,eval₂_sub,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_C,eval₂_X] at h
  simp only [one_pow,mul_one,map_one] at hh
  exact hh.trans h

theorem Roots.monic [CharP K 2130706433] (r : Roots c)
    {N Y : (RatFunc K)[X]}
    (hN : N-r.w.map RatFunc.C ≠ 0)
    (he : Y^2=(N-r.w.map RatFunc.C)^2*((N-r.D.map RatFunc.C)^2-4*r.g.map RatFunc.C)) :
    ∃ (U V : K[X]) (t : RatFunc K), U.Monic ∧ t ≠ 0 ∧ U*V=r.g ∧
      N=r.D.map RatFunc.C+U.map RatFunc.C*C t+V.map RatFunc.C*C t⁻¹ ∧
      Y=(N-r.w.map RatFunc.C)*(U.map RatFunc.C*C t-V.map RatFunc.C*C t⁻¹) := by
  letI : CharP (RatFunc K) 2130706433 := charP_of_injective_ringHom (algebraMap K (RatFunc K)).injective _
  obtain ⟨A,B,hg,hU,hY⟩ := make_factors (K:=RatFunc K) hN he
  obtain ⟨U,V,t,hu,ht,hh,hA,hB⟩ := ratfunc_fixed_product r.ne hg
  rw [hA,hB] at hU hY
  exact ⟨U,V,t,hu,ht,hh,hU,hY⟩

theorem proportional [CharP K 2130706433] {w D g N Y A B N' Y' A' B' : K[X]}
    (hg : g≠0) (h : factors w D g N Y A B) (h' : factors w D g N' Y' A' B')
    (x : K) (hy : Y.eval x≠0) (hn : N.eval x=N'.eval x) (hz : Y.eval x=Y'.eval x)
    (ha : (∃ u : K, A'=C u*A) ∨ (∃ u : K, B'=C u*B)) :
    N=N' := by
  have h2 : (2:K)≠0 := by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp (by decide))
  obtain ⟨hg₀,hN,hY⟩ := h
  obtain ⟨hg₁,hN',hY'⟩ := h'
  have hsv : A.eval x+B.eval x=A'.eval x+B'.eval x := by
    rw [hN,hN',eval_add,eval_add,eval_add,eval_add] at hn
    linear_combination hn
  have hdv : A.eval x-B.eval x=A'.eval x-B'.eval x := by
    rw [hY,eval_mul,eval_sub,eval_sub] at hy
    rw [hY,hY',eval_mul,eval_mul,eval_sub,eval_sub,eval_sub,eval_sub,←hn] at hz
    exact mul_left_cancel₀ (left_ne_zero_of_mul hy) hz
  have hA : A.eval x=A'.eval x := by
    apply mul_left_cancel₀ h2
    linear_combination hsv+hdv
  have hB : B.eval x=B'.eval x := by
    apply mul_left_cancel₀ h2
    linear_combination hsv-hdv
  have solve (R S R' S' : K[X]) (hR : R.eval x=R'.eval x) (hS : S.eval x=S'.eval x)
      (h0 : R*S=g) (h1 : R'*S'=g) (hnz : R.eval x≠0 ∨ S.eval x≠0)
      (ht : ∃ u : K, R'=C u*R) : R=R' ∧ S=S' := by
    obtain ⟨u,hu⟩ := ht
    have hnc : R≠0 := left_ne_zero_of_mul (h0.symm ▸ hg)
    have hh : S=C u*S' := by
      apply mul_left_cancel₀ hnc
      rw [h0,←mul_assoc,mul_comm R,←hu,h1]
    have h2 : u=1 := by
      rcases hnz with hnz|hnz
      · apply mul_right_cancel₀ hnz
        rw [hu,eval_mul,eval_C] at hR
        rw [one_mul];exact hR.symm
      · apply mul_right_cancel₀ hnz
        have hev := congrArg (eval x) hh
        rw [eval_mul,eval_C,←hS] at hev
        rw [one_mul];exact hev.symm
    rw [h2,map_one,one_mul] at hu hh
    exact ⟨hu.symm,hh⟩
  have h0 : A.eval x≠0 ∨ B.eval x≠0 := by
    by_contra! hh
    simp [hY,hh.1,hh.2] at hy
  have eq : A=A' ∧ B=B' := by
    rcases ha with ha|ha
    · exact solve A B A' B' hA hB hg₀ hg₁ h0 ha
    exact (solve B A B' A' hB hA ((mul_comm ..).trans hg₀) ((mul_comm ..).trans hg₁)
      h0.symm ha).symm
  rw [hN,hN',eq.1,eq.2]

end Fine

end Aster71.Plane.QuadTaylor.Singular
end
