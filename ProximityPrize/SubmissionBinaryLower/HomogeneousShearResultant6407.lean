import ProximityPrize.SubmissionBinaryLower.HomogeneousShearDimension6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearMultiple6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousContact6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]
private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

private theorem swap_coefficient {R : Type*} [CommRing R] (P : Polynomial (Polynomial R)) (a b : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add,coeff_add,hu,hv]
    | monomial i c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial,Finsupp.single_apply]
      by_cases a=i <;> by_cases b=j <;> simp [*,eq_comm]

theorem changedOrdinate_cap (r : RatFunc K) (P : ContactPoly K) (J : ℕ) :
    (changedOrdinate r P).natDegree≤J ↔ ∀ k,((shift r (localize P)).coeff k).natDegree≤J := by
  change (Polynomial.Bivariate.swap (shift r (localize P))).natDegree≤J ↔ _
  constructor
  · intro wt k
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [←swap_coefficient,coeff_eq_zero_of_natDegree_lt (wt.trans_lt hj),coeff_zero]
  · intro wt
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    apply Polynomial.ext
    intro k
    rw [swap_coefficient,coeff_eq_zero_of_natDegree_lt ((wt k).trans_lt hj),coeff_zero]

private theorem loc_injective : Function.Injective (loc (K:=K)) := IsFractionRing.injective _ _

private theorem coeff_loc (P : ContactPoly K) (j : ℕ) : (localize P).coeff j=(P.coeff j).map loc := by
  simp [localize,coeff_map]

private theorem localize_slope (P : ContactPoly K) : (localize P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective (Polynomial.map_injective _ loc_injective) _

theorem changedOrdinate_factor {F : ContactPoly K} (lin : F.natDegree=1)
    (f0 : (F.coeff 0).natDegree≤5) (f1 : (F.coeff 1).natDegree=4)
    (lead : (F.coeff 0).coeff 5=((F.coeff 1).coeff 4).derivative)
    (a : K[X]) (an : a≠0)
    (relation : a*((F.coeff 1).coeff 4).derivative=a.derivative*(F.coeff 1).coeff 4) :
    (changedOrdinate (loc a.derivative / loc a) F).natDegree=4 := by
  let c := (F.coeff 1).coeff 4
  have cn : c≠0 := by
    change (F.coeff 1).coeff 4≠0
    rw [←f1,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    rw [z,natDegree_zero] at f1
    contradiction
  have ne_loc (p : K[X]) (ne : p≠0) : loc p≠0 := fun e =>
    ne (loc_injective (e.trans (map_zero _).symm))
  have eq : loc a.derivative/loc a=loc c.derivative/loc c := by
    apply (div_eq_div_iff (ne_loc a an) (ne_loc c cn)).mpr
    have e := congrArg loc relation
    simp only [map_mul] at e
    exact e.symm.trans (mul_comm _ _)
  rw [eq]
  let r := loc c.derivative/loc c
  let Q := shift r (localize F)
  have eqQ : Q=C ((F.coeff 0).map loc+C r*X*(F.coeff 1).map loc)+
      C ((F.coeff 1).map loc)*X := by
    have shape : localize F=C ((F.coeff 0).map loc)+C ((F.coeff 1).map loc)*X := by
      have sl : (localize F).natDegree=1 := (localize_slope F).trans lin
      apply Polynomial.ext
      intro k
      rcases k with _|(_|k)
      · rw [coeff_loc]
        simp [coeff_mul_X]
      · rw [coeff_loc]
        simp [coeff_mul_X]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : (localize F).natDegree<k+2)]
        simp [coeff_mul_X]
    change taylor (C r*X) (localize F)=_
    rw [shape]
    simp [taylor_mul,mul_add,C_mul,add_comm,add_left_comm] <;> ring
  have q0 : Q.coeff 0=(F.coeff 0).map loc+C r*X*(F.coeff 1).map loc := by
    rw [eqQ]
    simp [coeff_mul_X]
  have q1 : Q.coeff 1=(F.coeff 1).map loc := by
    rw [eqQ]
    simp [coeff_mul_X]
  have sl : Q.natDegree=1 := by
    change (taylor (C r*X) (localize F)).natDegree=1
    rw [natDegree_taylor,localize_slope,lin]
  have eq1 : (Q.coeff 1).natDegree=4 := by
    rw [q1,natDegree_map_eq_of_injective loc_injective,f1]
  have h0 : (Q.coeff 0).natDegree≤4 := by
    rw [q0]
    exact B6407ShearOrdinate.slope_free_cap _ _ f0 f1 lead
  apply Nat.le_antisymm
  · apply (changedOrdinate_cap r F 4).mpr
    intro k
    change (Q.coeff k).natDegree≤4
    rcases k with _|(_|k)
    · exact h0
    · exact eq1.le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),natDegree_zero]
      decide
  · have le := (changedOrdinate_cap r F _).mp le_rfl 1
    change (Q.coeff 1).natDegree≤_ at le
    simpa only [eq1] using le

theorem native_resultant_cap (r : RatFunc K) (F G : ContactPoly K) (s J : ℕ)
    (lin : F.natDegree=1) (slG : G.natDegree≤s)
    (capF : (changedOrdinate r F).natDegree≤4) (capG : (changedOrdinate r G).natDegree≤J) :
    (resultant F G 1 s).natDegree≤J+4*s := by
  let f := shift r (localize F)
  let g := shift r (localize G)
  have fD := (changedOrdinate_cap r F 4).mp capF
  have gD := (changedOrdinate_cap r G J).mp capG
  have bound : (resultant f g 1 s).natDegree≤J+4*s := by
    rw [resultant_deg1_char2]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have z : j≤s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have a := natDegree_pow_le_of_le j (fD 0)
    have b := natDegree_pow_le_of_le (s-j) (fD 1)
    have c := natDegree_mul_le (p:=g.coeff j) (q:=f.coeff 0^j)
    have d := gD j
    change (f.coeff 0^j).natDegree≤_ at a
    change (f.coeff 1^(s-j)).natDegree≤_ at b
    change (g.coeff j).natDegree≤_ at d
    exact natDegree_mul_le.trans (by omega)
  have e : resultant f g 1 s=(resultant F G 1 s).map loc := by
    change resultant (taylor (C r*X) (localize F)) (taylor (C r*X) (localize G)) 1 s=_
    rw [B6407ShearOrdinate.slope_resultant_translation _ _ _ _ _
      ((localize_slope F).trans lin) ((localize_slope G).le.trans slG)]
    exact resultant_map_map _ _ _ _ _
  rwa [e,natDegree_map_eq_of_injective loc_injective] at bound

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
