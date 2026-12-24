-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart075

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing
variable {L A : Type*} [Field L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable (A) in
theorem either_inverse (x : L) : x ∈ (ι).range ∨ x⁻¹ ∈ (ι).range := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective A x
  have hn : ι b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c,h|h⟩ := ValuationRing.cond a b
  · right
    rw [inv_div]
    have he : ι a ≠ 0 := fun ha => hn (by rw [← h,map_mul,ha,zero_mul])
    exact RingHom.mem_range.mpr ⟨c, (eq_div_iff he).mpr (by rw [mul_comm,← map_mul,h])⟩
  · left
    exact RingHom.mem_range.mpr ⟨c,(eq_div_iff hn).mpr (by rw [mul_comm,← map_mul,h])⟩
variable (A) in
theorem pick_ratio (v : ℕ → L) (s : Finset ℕ) (hn : s.Nonempty) (hv : ∀ i ∈ s, v i ≠ 0) :
    ∃ j ∈ s, ∀ i ∈ s, v i / v j ∈ (ι).range := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (not_nonempty_empty hn)
  | @insert a s _ ih =>
    have ha := hv a (mem_insert_self ..)
    have hx : v a / v a ∈ (ι).range := by rw [div_self ha];exact one_mem _
    rcases s.eq_empty_or_nonempty with he|he
    · subst s
      refine ⟨a,mem_insert_self ..,?_⟩
      simpa using hx
    obtain ⟨j,hj,hm⟩ := ih he fun i hi => hv _ (mem_insert_of_mem hi)
    have hj' : j ∈ insert a s := mem_insert_of_mem hj
    rcases either_inverse A (v a / v j) with ht|ht
    · refine ⟨j,hj',?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ht
      exact hm i hi
    rw [inv_div] at ht
    refine ⟨a,mem_insert_self ..,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hx
    have hh := Subring.mul_mem _ (hm i hi) ht
    rwa [div_mul_div_cancel₀ (hv j hj')] at hh
variable {E : Type*} [Field E] [Algebra E L]
variable (A) in
theorem model_poly {q : E[X]} (hq : q ≠ 0) :
    ∃ (c : E) (b : A[X]) (j : ℕ), b.map ι = (C c * q).map (algebraMap E L) ∧
      b.coeff j = 1 ∧ b.natDegree ≤ q.natDegree := by
  let v := fun i => algebraMap E L (q.coeff i)
  obtain ⟨j,hj,ht⟩ := pick_ratio A v q.support (support_nonempty.mpr hq)
    (fun i hi => (map_ne_zero_iff _ (algebraMap E L).injective).mpr (Polynomial.mem_support_iff.mp hi))
  let c := (q.coeff j)⁻¹
  have hw : (C c * q).map (algebraMap E L) ∈ lifts ι := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map,coeff_C_mul,mul_comm,show q.coeff i * c = q.coeff i / q.coeff j from
      (div_eq_mul_inv ..).symm,map_div₀]
    by_cases hi : i ∈ q.support
    · exact (RingHom.mem_range.mp (ht i hi))
    rw [notMem_support_iff.mp hi,map_zero,zero_div]
    exact ⟨_,map_zero _⟩
  obtain ⟨b,hb⟩ := hw
  change b.map ι = _ at hb
  refine ⟨c,b,j,hb,?_,?_⟩
  · apply IsFractionRing.injective A L
    rw [← coeff_map,hb,coeff_map,coeff_C_mul,show c = (q.coeff j)⁻¹ from rfl,inv_mul_cancel₀ (Polynomial.mem_support_iff.mp hj),map_one,map_one]
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective A L),hb]
  exact natDegree_map_le.trans (natDegree_C_mul_le ..)
end Koala73.Polar
end
end
