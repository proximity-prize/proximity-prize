import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6407HomogeneousShear B6401ResLineOrd
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
variable {R F : Type*} [CommRing R] [IsDomain R]
  [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]

private noncomputable abbrev loc : R→+*F := algebraMap R F

noncomputable def changedOrdinate (r : F) (P : PP R) : PP F :=
  Polynomial.Bivariate.swap (shift r (baseChange P))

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

theorem changedOrdinate_cap (r : F) (P : PP R) (J : ℕ) :
    (changedOrdinate r P).natDegree≤ J ↔ ∀ k,((shift r (baseChange (F:=F) P)).coeff k).natDegree≤ J := by
  change (Polynomial.Bivariate.swap (shift r (baseChange (F:=F) P))).natDegree≤ J ↔ _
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

private theorem loc_injective : Function.Injective (loc (F:=F) (R:=R)) := IsFractionRing.injective _ _

theorem baseCoeff (P : PP R) (j : ℕ) : (baseChange (F:=F) P).coeff j=(P.coeff j).map loc := by
  simp [baseChange,coeff_map]

theorem baseChange_slope (P : PP R) : (baseChange (F:=F) P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective (Polynomial.map_injective _ loc_injective) _

theorem native_resultant_cap (r : F) (P G : PP R) (s J : ℕ)
    (lin : P.natDegree=1) (slG : G.natDegree≤ s)
    (capF : (changedOrdinate r P).natDegree≤4) (capG : (changedOrdinate r G).natDegree≤ J) :
    (resultant P G 1 s).natDegree≤ J+4*s := by
  let f := shift r (baseChange (F:=F) P)
  let g := shift r (baseChange (F:=F) G)
  have fD := (changedOrdinate_cap r P 4).mp capF
  have gD := (changedOrdinate_cap r G J).mp capG
  have bound : (resultant f g 1 s).natDegree≤ J+4*s := by
    rw [resultant_deg1_char2]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have z : j≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have a := natDegree_pow_le_of_le j (fD 0)
    have b := natDegree_pow_le_of_le (s-j) (fD 1)
    have c := natDegree_mul_le (p:=g.coeff j) (q:=f.coeff 0^j)
    have d := gD j
    change (f.coeff 0^j).natDegree≤_ at a
    change (f.coeff 1^(s-j)).natDegree≤_ at b
    change (g.coeff j).natDegree≤_ at d
    exact natDegree_mul_le.trans (by omega)
  have e : resultant f g 1 s=(resultant P G 1 s).map loc := by
    change resultant (taylor (C r*X) (baseChange (F:=F) P)) (taylor (C r*X) (baseChange (F:=F) G)) 1 s=_
    rw [B6407ShearOrdinate.slope_resultant_translation _ _ _ _ _
      ((baseChange_slope (F:=F) P).trans lin) ((baseChange_slope (F:=F) G).le.trans slG)]
    exact resultant_map_map _ _ _ _ _
  rwa [e,natDegree_map_eq_of_injective loc_injective] at bound

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
