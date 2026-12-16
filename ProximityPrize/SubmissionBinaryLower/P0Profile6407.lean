import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407P0Profile

open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X



private theorem count_mixed_orders {F : Type*} [Field F] (j : K→+*F) (inj : Function.Injective j)
    (R : F[X]) (rn : R≠0) (inside : I→ℕ) (outside : Finset F) (r : F→ℕ)
    (apart : ∀ x∈outside,∀ i : I,j (BinaryIRSProfile.domain i)≠x)
    (original : ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(inside i)∣R)
    (exterior : ∀ x∈outside,(X-C x)^(r x)∣R) :
    (∑ i,inside i)+(∑ x∈outside,r x)≤ R.natDegree := by
  classical
  let Nodes := I ⊕ (↥outside)
  let point : Nodes→ F := Sum.elim (fun i => j (BinaryIRSProfile.domain i)) Subtype.val
  let ord : Nodes→ℕ := Sum.elim inside (fun x => r x.val)
  have distinct : Function.Injective point := by
    intro a b e
    rcases a with i|x <;> rcases b with k|y
    · exact congrArg Sum.inl (BinaryIRSProfile.domain.injective (inj e))
    · exact (apart y.val y.property i e).elim
    · exact (apart x.val x.property k e.symm).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  have dvd (i : Nodes) (_ : i∈(Finset.univ : Finset Nodes)) : (X-C (point i))^(ord i)∣R := by
    rcases i with i|x
    · exact original i
    · exact exterior x.val x.property
  have b := B6407Table4Common.sum_ord_le_natDegree_of_dvd Finset.univ point distinct R rn ord dvd
  change (∑ i : Nodes,ord i)≤ R.natDegree at b
  rw [Fintype.sum_sum_type] at b
  simp only [Nodes,ord,Sum.elim_inl,Sum.elim_inr,Finset.sum_coe_sort] at b
  exact b

private theorem count_orders {F : Type*} [Field F] (j : K→+*F) (inj : Function.Injective j)
    (R : F[X]) (rn : R≠0) (inside : I→ℕ) (outside : Finset F) (r : ℕ)
    (apart : ∀ x∈outside,∀ i : I,j (BinaryIRSProfile.domain i)≠x)
    (original : ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(inside i)∣R)
    (exterior : ∀ x∈outside,(X-C x)^r∣R) :
    (∑ i,inside i)+r*outside.card≤ R.natDegree := by
  have b := count_mixed_orders j inj R rn inside outside (fun _ => r) apart original exterior
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm r] using b



private theorem map_op (a κ J : K[X]) :
    (op a κ J).map ι=op (a.map ι) (κ.map ι) (J.map ι) := by
  simp only [op,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,←derivative_map,←hasseDeriv_map]

private theorem gcd_of_joint_roots (a b : K[X]) (x : L)
    (ha : (a.map ι).eval x=0) (hb : (b.map ι).eval x=0) :
    ((EuclideanDomain.gcd a b).map ι).eval x=0 := by
  rw [EuclideanDomain.gcd_eq_gcd_ab]
  simp [ha,hb]

noncomputable def exceptionalSites (D : KerD45Data) : Finset I :=
  Finset.univ.filter (fun i => (D.gj 2).eval (BinaryIRSProfile.domain i)=0)





noncomputable def fitLoad (D : KerD45Data) : ℕ :=
  ∑ i∈D.Az, (2*D.k i-1)

/-- Spatial content roots outside the evaluation domain share a degree budget
with the original fit orders, even at native exceptional fibres. -/
theorem exterior_content_card_le {D : KerD45Data} (T : Finset L)
    (away : ∀ x∈T,∀ i : I,ι (BinaryIRSProfile.domain i)≠x)
    (roots : ∀ x∈T,((spatialContent D).map ι).eval x=0) :
    T.card≤ D.W_F-wY+1-fitLoad D := by
  let f := D.f1.eval D.P
  let F := f.map ι
  have fn : F≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr D.f1_eval_P_ne_zero
  have dv : spatialContent D∣f := by
    have d10 : spatialContent D∣EuclideanDomain.gcd (D.gj 1) (D.gj 0) := EuclideanDomain.gcd_dvd_right _ _
    have dj : ∀ j : Fin 3,spatialContent D∣D.gj j := by
      intro j
      fin_cases j
      · exact d10.trans (EuclideanDomain.gcd_dvd_right _ _)
      · exact d10.trans (EuclideanDomain.gcd_dvd_left _ _)
      · exact content_dvd_g2 D
    unfold f
    rw [D.f1_eq_sum,←coe_evalRingHom,map_sum]
    apply Finset.dvd_sum
    intro j _
    simp only [coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X]
    exact dvd_mul_of_dvd_left (dj j) _
  let inside (i : I) := if i∈D.Az then 2*D.k i-1 else 0
  have original (i : I) : (X-C (ι (BinaryIRSProfile.domain i)))^(inside i)∣F := by
    unfold inside
    split_ifs with h
    · have d := _root_.map_dvd (Polynomial.mapRingHom ι) (D.pow_dvd_f1_eval_P i h)
      simpa only [F,f,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
        Polynomial.map_C] using d
    · rw [pow_zero]
      exact one_dvd _
  have extra (x : L) (hx : x∈T) : (X-C x)^1∣F := by
    rw [pow_one]
    exact (dvd_iff_isRoot.mpr (roots x hx)).trans (_root_.map_dvd (mapRingHom ι) dv)
  have q := count_orders ι ι.injective F fn inside T 1 away original extra
  have sum_eq : (∑ i,inside i)=fitLoad D := by
    unfold inside fitLoad
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [sum_eq,one_mul,natDegree_map_eq_of_injective ι.injective] at q
  have d := q.trans D.natDegree_f1_eval_P_le
  omega









noncomputable def highPlaneSites {D : KerD45Data} (S : KerD45Syzygy D) : Finset I :=
  (planeIndices S).filter (fun i => 2≤ D.k i)

















end ProximityPrize.SubmissionBinaryLower.B6407P0Profile
