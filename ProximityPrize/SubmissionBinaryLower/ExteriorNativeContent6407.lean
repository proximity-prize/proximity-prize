import ProximityPrize.SubmissionBinaryLower.ExteriorNativeWeights6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6407Table4Common B6407Table4Common.KerD45Data
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def spatialContent (D : KerD45Data) : K[X] :=
  EuclideanDomain.gcd (D.gj 2) (EuclideanDomain.gcd (D.gj 1) (D.gj 0))

theorem content_ne (D : KerD45Data) : spatialContent D≠0 := by
  intro z
  exact D.g2_ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp z).1

theorem content_dvd_g2 (D : KerD45Data) : spatialContent D∣D.gj 2 :=
  EuclideanDomain.gcd_dvd_left _ _

theorem content_degree_general (D : KerD45Data) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    (spatialContent D).natDegree≤D.W_F-5492972 := by
  let C₀ := spatialContent D
  have d2 : C₀∣D.gj 2 := content_dvd_g2 D
  have d10 : C₀∣EuclideanDomain.gcd (D.gj 1) (D.gj 0) := EuclideanDomain.gcd_dvd_right _ _
  have dj : ∀ j : Fin 3,C₀∣D.gj j := by
    intro j
    fin_cases j
    · exact d10.trans (EuclideanDomain.gcd_dvd_right _ _)
    · exact d10.trans (EuclideanDomain.gcd_dvd_left _ _)
    · exact d2
  have dv : C₀∣D.f1.eval D.P := by
    rw [D.f1_eq_sum,←coe_evalRingHom,map_sum]
    apply Finset.dvd_sum
    intro j _
    simp only [coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X]
    exact dvd_mul_of_dvd_left (dj j) _
  let ell (i : I) := (X-C (BinaryIRSProfile.domain i))^3
  have locD : ∀ i,C₀.eval (BinaryIRSProfile.domain i)≠0 := by
    intro i h
    obtain ⟨p,e⟩ := d2
    exact regular i (by rw [e,eval_mul,h,zero_mul])
  have locCop (i : I) : IsCoprime C₀ (ell i) := by
    have c : IsCoprime (X-C (BinaryIRSProfile.domain i)) C₀ :=
      (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (fun h => locD i (dvd_iff_isRoot.mp h))
    exact c.symm.pow_right
  have prodCop (s : Finset I) : IsCoprime C₀ (∏ i∈s,ell i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact isCoprime_one_right
    | @insert i s h ih =>
      rw [Finset.prod_insert h]
      exact (locCop i).mul_right ih
  have prodD : (∏ i∈D.Az,ell i)∣D.f1.eval D.P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ diff
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e => diff (BinaryIRSProfile.domain.injective e))))).pow
    · intro i hi
      simpa only [ell,uniform i] using D.pow_dvd_f1_eval_P i hi
  have combined := (prodCop D.Az).mul_dvd dv prodD
  have deg := natDegree_le_of_dvd combined D.f1_eval_P_ne_zero
  have ne : (∏ i∈D.Az,ell i)≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _ =>
    pow_ne_zero _ (X_sub_C_ne_zero _))
  rw [natDegree_mul (content_ne D) ne,natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at deg
  simp only [ell,natDegree_pow,natDegree_X_sub_C,mul_one,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at deg
  have w := D.natDegree_f1_eval_P_le
  norm_num [wY] at w
  have h : 1481466≤D.Az.card := le_trans (by decide : 1481466 ≤ B6407HybridP64.A) D.hAz_card
  omega

theorem content_degree (D : KerD45Data) (wf : D.W_F=5510000) (uniform : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    (spatialContent D).natDegree≤17028 := by
  simpa [wf] using content_degree_general D uniform regular

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
