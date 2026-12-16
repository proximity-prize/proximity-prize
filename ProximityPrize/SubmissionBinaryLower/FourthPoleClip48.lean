import ProximityPrize.SubmissionBinaryLower.FourthPoleFlat48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
theorem clip_zero (a L P:K[X]) (flat:(a*P).derivative=0)
    (div:L∣P) (E:Finset K) (pr:∀x∈E, (a*L).eval x≠0)
    (size:P.natDegree< L.natDegree+2*E.card) (zero:∀x∈E,P.eval x=0) :
    P=0 := by
  obtain ⟨Q,rfl⟩:=div
  by_contra pn
  have ln := left_ne_zero_of_mul pn
  have qn := right_ne_zero_of_mul pn
  rw [natDegree_mul ln qn] at size
  have dvd (x:K) (hx:x∈E) : (X-C x)^2∣Q := by
    have ap := pr x hx
    have lp := right_ne_zero_of_mul (show a.eval x*L.eval x≠0 by rwa [←eval_mul])
    have qz : X-C x∣Q := by
      apply dvd_iff_isRoot.mpr
      exact (mul_eq_zero.mp (show L.eval x*Q.eval x=0 by rw [←eval_mul,zero x hx])).resolve_left lp
    obtain ⟨R,rfl⟩:=qz
    rw [sq]
    apply mul_dvd_mul (dvd_refl _)
    apply dvd_iff_isRoot.mpr
    rw [←mul_assoc,derivative_mul,derivative_mul (f:=X-C x),derivative_sub,derivative_X,derivative_C] at flat
    have h := congrArg (eval x) flat
    simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,mul_zero,zero_mul,zero_add,eval_zero,
      eval_one,sub_zero,one_mul,add_zero] at h
    rw [eval_mul] at ap
    exact (mul_eq_zero.mp h).resolve_left ap
  have dvs : (∏x∈E,(X-C x)^2) ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ dvd
    intro x _ y _ h
    exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))).pow
  have cap := natDegree_le_of_dvd dvs qn
  rw [Finset.prod_pow,natDegree_pow,natDegree_prod _ _ (fun x _ => X_sub_C_ne_zero x)] at cap
  simp only [natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at cap
  omega

theorem clip_tests [Fintype K] (a L:K[X]) (nz:a*L≠0) (n:ℕ)
    (room:(a*L).natDegree+n≤ Fintype.card K) :
    ∃T:K[X] →ₗ[K] (Fin n→ K), ∀P:K[X],(a*P).derivative=0 → L∣P →
      P.natDegree< L.natDegree+2*n → T P=0 → P=0 := by
  let S:= (a*L).roots.toFinset
  have size : S.card ≤ (a*L).natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' _)
  have size' : n≤(Finset.univ\S).card := by
    have e := Finset.card_le_card_sdiff_add_card (s:=Finset.univ) (t:=S)
    rw [Finset.card_univ] at e
    omega
  obtain ⟨E,ss,ec⟩:=Finset.exists_subset_card_eq size'
  have pr : ∀x∈E,(a*L).eval x≠0 :=
    fun x hx e => (Finset.mem_sdiff.mp (ss hx)).2
      (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr e))
  let J := Finset.equivFinOfCardEq ec
  refine ⟨LinearMap.pi (fun i:Fin n => (aeval (J.symm i).val).toLinearMap),?_⟩
  intro P flat div pd eq
  apply clip_zero a L P flat div E pr (by rwa [ec])
  intro x hx
  have h := congrFun eq (J ⟨x,hx⟩)
  change aeval (J.symm (J ⟨x,hx⟩)).val P = 0 at h
  rw [J.symm_apply_apply,coe_aeval_eq_eval] at h
  exact h


end
end ProximityPrize.SubmissionBinaryLower.Pole48
