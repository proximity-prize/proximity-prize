import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthContacts6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceDegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2] [IsAlgClosed F]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E

/-- A degree bound and fourth contacts of an integral clearing force the
underlying rational function to be a fourth power. -/
theorem terminal_fourth_of_clearing [DecidableEq F] (v w q : E) (den : F[X])
    (denNe : den≠0) (clear : w=v*(ι den)^4)
    (wReg : ∀ x:F,0≤ord x w) (qReg : ∀ x:F,0≤ord x q)
    (sites : Finset F) (active : F→Prop) [DecidablePred active]
    (block : F→ℕ)
    (contact : ∀ x∈sites,
      let qx := if active x then q else 0
      w-qx^4=0 ∨ ((4*block x:ℕ):ℤ)≤ord x (w-qx^4))
    (budget : spatialDegree w≤((∑ x∈sites,4*block x : ℕ):ℤ)) :
    ∃ root : E,v=root^4 := by
  obtain ⟨p,pEq⟩ := exists_polynomial_of_no_poles w wReg
  obtain ⟨a,aEq⟩ := exists_polynomial_of_no_poles q qReg
  let qLocal (x : F) := if active x then a else 0
  have localProof (x : F) (xs : x∈sites) : (X-C x)^(4*block x)∣p-(qLocal x)^4 := by
    have qEq : ι (qLocal x)=(if active x then q else 0) := by
      unfold qLocal
      split <;> simp only [aEq,map_zero]
    have e : ι (p-(qLocal x)^4)=w-(if active x then q else 0)^4 := by
      rw [map_sub,map_pow,pEq,qEq]
    by_cases h : p-(qLocal x)^4=0
    · rw [h]
      exact dvd_zero _
    have n : ι (p-(qLocal x)^4)≠0 := (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] E)).mpr h
    have row := contact x xs
    dsimp only at row
    rw [←e] at row
    have b := row.resolve_left n
    rw [ord_algebraMap] at b
    exact (le_rootMultiplicity_iff h).mp (by exact_mod_cast b)
  have degree : p.natDegree≤∑ x∈sites,4*block x := by
    rw [←pEq,spatialDegree_algebraMap] at budget
    exact_mod_cast budget
  obtain ⟨root,rootEq⟩ := fourth_of_terminal_contacts p sites block qLocal localProof degree
  refine ⟨ι root/ι den,?_⟩
  rw [div_pow]
  have eq : (ι root)^4=v*(ι den)^4 := by rw [←map_pow,←rootEq,pEq,clear]
  have dn : ι den≠0 := (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] E)).mpr denNe
  exact (eq_div_iff (pow_ne_zero 4 dn)).mpr eq.symm

/-- Summing the cleared fourth-order contact blocks. The loss of one
order at a positive effective place is charged to a root of multiplicity
at least 32. -/
theorem terminal_fourth_contact_mass {X : Type*} (sites : Finset X)
    (g x three zero : X→ℤ) (block : X→ℕ)
    (gn : ∀ ξ∈sites,0≤g ξ) (zn : ∀ ξ∈sites,0≤zero ξ)
    (root : ∀ ξ∈sites,0<g ξ-3*x ξ → 32≤g ξ)
    (contact : ∀ ξ∈sites,0<g ξ-3*x ξ →
      g ξ-3*x ξ-1+4*three ξ-zero ξ≤((4*block ξ:ℕ):ℤ))
    (otherwise : ∀ ξ∈sites, g ξ-3*x ξ≤0 → 4*three ξ≤((4*block ξ:ℕ):ℤ)) :
    31*(∑ ξ∈sites,g ξ)-96*(∑ ξ∈sites,x ξ)+128*(∑ ξ∈sites,three ξ)-
      32*(∑ ξ∈sites,zero ξ)≤32*((∑ ξ∈sites,4*block ξ : ℕ):ℤ) := by
  have row (ξ : X) (h : ξ∈sites) :
      31*g ξ-96*x ξ+128*three ξ-32*zero ξ≤32*((4*block ξ:ℕ):ℤ) := by
    by_cases e : 0<g ξ-3*x ξ
    · linarith only [contact ξ h e,root ξ h e]
    · have val := otherwise ξ h (le_of_not_gt e)
      linarith only [val,gn ξ h,zn ξ h,le_of_not_gt e]
  have s := Finset.sum_le_sum row
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    ←Nat.cast_sum] using s

theorem terminal_fourth_rounded_contact (required order : ℤ)
    (h : 0<required → 4*((required+3)/4)≤order) :
    required≤((4*(order.toNat/4):ℕ):ℤ) := by
  by_cases p : 0<required
  · have b := h p
    omega
  · omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
