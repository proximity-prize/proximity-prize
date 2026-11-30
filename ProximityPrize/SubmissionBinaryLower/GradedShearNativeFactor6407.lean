import ProximityPrize.SubmissionBinaryLower.GradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.GradedShearResultant6407
set_option Elab.async false

-- merged module GradedShearFactor6407
section Merged_GradedShearFactor6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6402MixedDegree
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)

section General
variable {R F : Type*} [CommRing R] [IsDomain R]
  [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
private noncomputable abbrev loc : R→+*F := algebraMap R F

theorem factor_cap (r : F) (P : PP R) (lin : P.natDegree=1)
    (f0 : (P.coeff 0).natDegree≤5) (f1 : (P.coeff 1).natDegree=4)
    (cancel : loc ((P.coeff 0).coeff 5)+r*loc ((P.coeff 1).coeff 4)=0) :
    (changedOrdinate r P).natDegree=4 := by
  have inject := IsFractionRing.injective R F
  let Q := shift r (baseChange (F:=F) P)
  have eqQ : Q=C ((P.coeff 0).map loc+C r*X*(P.coeff 1).map loc)+
      C ((P.coeff 1).map loc)*X := by
    have shape : baseChange (F:=F) P=C ((P.coeff 0).map loc)+C ((P.coeff 1).map loc)*X := by
      have sl : (baseChange (F:=F) P).natDegree=1 := (baseChange_slope (F:=F) P).trans lin
      apply Polynomial.ext
      intro k
      rcases k with _|(_|k)
      · rw [baseCoeff]
        simp [coeff_mul_X]
      · rw [baseCoeff]
        simp [coeff_mul_X]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : (baseChange (F:=F) P).natDegree<k+2)]
        simp [coeff_mul_X]
    change taylor (C r*X) (baseChange (F:=F) P)=_
    rw [shape]
    simp [taylor_mul,mul_add,C_mul,add_comm,add_left_comm] <;> ring
  have q0 : Q.coeff 0=(P.coeff 0).map loc+C r*X*(P.coeff 1).map loc := by
    rw [eqQ]
    simp [coeff_mul_X]
  have q1 : Q.coeff 1=(P.coeff 1).map loc := by
    rw [eqQ]
    simp [coeff_mul_X]
  have sl : Q.natDegree=1 := by
    change (taylor (C r*X) (baseChange (F:=F) P)).natDegree=1
    rw [natDegree_taylor,baseChange_slope,lin]
  have eq1 : (Q.coeff 1).natDegree=4 := by
    rw [q1,natDegree_map_eq_of_injective inject,f1]
  have h0 : (Q.coeff 0).natDegree≤4 := by
    rw [q0]
    have bd : ((P.coeff 0).map loc+C r*X*(P.coeff 1).map loc).natDegree≤5 := by
      apply (natDegree_add_le _ _).trans
      apply max_le (natDegree_map_le.trans f0)
      rw [mul_assoc]
      apply (natDegree_C_mul_le _ _).trans
      exact natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le (natDegree_map_le.trans f1.le))
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j jh
    by_cases e : j=5
    · subst j
      rw [coeff_add,coeff_map,mul_assoc,coeff_C_mul,show (5:ℕ)=4+1 by decide,coeff_X_mul,coeff_map]
      exact cancel
    · exact coeff_eq_zero_of_natDegree_lt (bd.trans_lt (by omega))
  apply Nat.le_antisymm
  · apply (changedOrdinate_cap r P 4).mpr
    intro k
    change (Q.coeff k).natDegree≤4
    rcases k with _|(_|k)
    · exact h0
    · exact eq1.le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),natDegree_zero]
      decide
  · have le := (changedOrdinate_cap r P _).mp le_rfl 1
    change (Q.coeff 1).natDegree≤_ at le
    simpa only [eq1] using le


end General

section Native
variable {K : Type*} [Field K] [CharP K 2]

theorem contact_coefficients (F : ContactPoly (Polynomial K)) (linear : F.natDegree≤1)
    (inv : contactDeriv F=0) :
    (F.coeff 1).derivative=0 ∧ (F.coeff 0).derivative=dXPoly (F.coeff 1) := by
  have one := congrArg (fun f : ContactPoly (Polynomial K) => f.coeff 1) inv
  have two := congrArg (fun f : ContactPoly (Polynomial K) => f.coeff 2) inv
  rw [coeff_contactDeriv,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < 2)] at two
  have hz : (F.coeff 1).derivative=0 := by
    simpa [B6401ContactKerD.dXBi] using two
  refine ⟨hz,?_⟩
  rw [coeff_contactDeriv,coeff_zero] at one
  have same : dXBi (F.coeff 1)=dXPoly (F.coeff 1) := by
    ext j
    rw [coeff_dXBi,coeff_dXPoly]
  simp only [one_ne_zero,if_false,Nat.sub_self,same] at one
  have neg_two (p : BiPoly (Polynomial K)) : -p=p := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [←two_mul]
    have hz : (2 : BiPoly (Polynomial K))=0 := CharP.cast_eq_zero (BiPoly (Polynomial K)) 2
    rw [hz,zero_mul]
  calc
    (F.coeff 0).derivative = -dXPoly (F.coeff 1) := by linear_combination one
    _ = dXPoly (F.coeff 1) := neg_two _


theorem contact_leading (P : ContactPoly (Polynomial K)) (sl : P.natDegree≤1)
    (inv : contactDeriv P=0) : (P.coeff 0).coeff 5=((P.coeff 1).coeff 4).derivative := by
  have e := congrArg (fun p : BiPoly (Polynomial K) => p.coeff 4) (contact_coefficients P sl inv).2
  rw [coeff_derivative,coeff_dXPoly] at e
  have five : (5 : (Polynomial K)[X])=1 := by
    have z : (2 : (Polynomial K)[X])=0 := CharTwo.two_eq_zero
    linear_combination 2*z
  norm_num at e
  rw [five,mul_one] at e
  exact e

end Native

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearFactor6407

-- merged module GradedShearNativeFactor6407
section Merged_GradedShearNativeFactor6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6402MixedDegree
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "R" K => Polynomial (Polynomial K)
local notation "CP" K => ContactPoly (Polynomial K)

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def shearRatio (d : R K) : FractionRing (R K) :=
  algebraMap (R K) (FractionRing (R K)) d.derivative /
  algebraMap (R K) (FractionRing (R K)) d

def IsReduced (a d : R K) : Prop :=
  d≠0 ∧ (line d d.derivative).IsPrimitive ∧
    ∃ g : R K,g≠0 ∧ a=g*d ∧ a.derivative=g*d.derivative

theorem factor_shear_of_reduction (P : CP K) (q w : ℕ)
    (sl : P.natDegree=1) (inv : contactDeriv P=0)
    (f0 : (P.coeff 0).natDegree≤5) (f1 : (P.coeff 1).natDegree=4)
    (d : R K) (reduced : IsReduced ((P.coeff 1).coeff 4) d) :
    (changedOrdinate (shearRatio d) P).natDegree=4 ∧
      d.natDegree+4*w+(w-1)≤wdeg w P ∧ seedDegree d+5*q≤mixed q P := by
  let a := (P.coeff 1).coeff 4
  have an : a≠0 := by
    change (P.coeff 1).coeff 4≠0
    rw [←f1,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    rw [z,natDegree_zero] at f1
    contradiction
  obtain ⟨dn,_,g,gn,ad,ae⟩ := reduced
  change a=g*d at ad
  change a.derivative=g*d.derivative at ae
  refine ⟨?_,?_,?_⟩
  · let i := algebraMap (R K) (FractionRing (R K))
    have di : i d≠0 := fun h => dn ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
    have c : i a.derivative=(shearRatio d)*i a := by
      change i a.derivative=(i d.derivative/i d)*i a
      rw [ae,ad,map_mul,map_mul]
      field_simp [di]
    apply factor_cap _ _ sl f0 f1
    rw [contact_leading P sl.le inv]
    change i a.derivative+shearRatio d*i a=0
    rw [←c]
    exact CharTwo.add_self_eq_zero _
  · have z : a.coeff a.natDegree≠0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr an
    have wt := (wdeg_le_iff w _ P).mp le_rfl 1 4 a.natDegree z
    have da : d.natDegree≤a.natDegree := natDegree_le_of_dvd ⟨g,ad.trans (mul_comm _ _)⟩ an
    omega
  · have low : 5*q≤mixed q P := quartic_lower q P f1
    have bd : seedDegree a≤mixed q P-5*q := by
      apply (seedDegree_le _ _).mpr
      intro i
      by_cases e : a.coeff i=0
      · simp [e]
      · have v := (mixed_le_iff q _ P).mp le_rfl 1 4 i e
        change (a.coeff i).natDegree+q*(4+1)≤mixed q P at v
        omega
    rw [ad,seedDegree_mul gn dn] at bd
    omega


end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearNativeFactor6407
