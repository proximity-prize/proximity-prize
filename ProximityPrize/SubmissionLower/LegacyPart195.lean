-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart194

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable {r H e g : ℕ} {P : Polynomial (Polynomial (Polynomial F))} {R S : Polynomial (Polynomial F)}
variable {m p d n E : ℕ} {q b : Polynomial (Polynomial (Polynomial F))} {s S : Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
variable [CharP F p]
local notation "ι" => (AlgHom.toRingHom (expand F p))
theorem pull_back (h : fleck q = 0) (hp : p ≠ 0) :
    ∃ b : Aj, b.map (mapRingHom ι) = q := by
  rw [← mem_lifts,lifts_iff_coeff_lifts]
  intro i
  change ∃ a : Bi, a.map ι = q.coeff i
  rw [← mem_lifts,lifts_iff_coeff_lifts]
  intro j
  have ht := congrArg (fun v : Aj => (v.coeff i).coeff j) h
  change ((fleck q).coeff i).coeff j = ((0 : Aj).coeff i).coeff j at ht
  rw [fleck,byCoeff_at,byCoeff_at,speed_eq,coeff_zero,coeff_zero] at ht
  exact ⟨contract p _,expand_contract p ht hp⟩
omit [CharP F p] in
theorem pull_eval (hb : b.map (mapRingHom ι) = q) (z : F) :
    specialize b (z^p) = specialize q z := by
  ext i j : 4
  simp only [← hb,specialize,coeff_map,coe_mapRingHom,coe_evalRingHom]
  exact (expand_eval p _ _).symm
omit [CharP F p] in
theorem pull_cost (hb : b.map (mapRingHom ι) = q) (hp : 1 < p)
    (h : 0 < highZ q) : highZ b < highZ q := by
  have hl : highZ b ≤ highZ q / p := by
    apply highZ_le.mpr
    intro i j
    apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
    have he := highZ_le.mp (le_refl (highZ q)) i j
    conv at he => lhs; rw [← hb,coeff_map,coe_mapRingHom,coeff_map]
    exact (natDegree_expand p ((b.coeff i).coeff j)).ge.trans he
  exact hl.trans_lt (Nat.div_lt_self h hp)
omit [CharP F p] in
theorem pull_fit (hb : b.map (mapRingHom ι) = q) (hp : 0 < p)
    (h : Fit q E d) : Fit b E d ∧ b.natDegree = q.natDegree := by
  have hi : Function.Injective ι := expand_injective hp
  have hi' : Function.Injective (mapRingHom ι) := Polynomial.map_injective _ hi
  rw [← hb] at h ⊢
  refine ⟨?_,(natDegree_map_eq_of_injective hi' _).symm⟩
  intro i ht
  have hv : (b.map (mapRingHom ι)).coeff i ≠ 0 := by
    rw [coeff_map,coe_mapRingHom]
    exact (Polynomial.map_ne_zero_iff hi).mpr ht
  have hu := h i hv
  rwa [coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective hi] at hu
end Koala73.Polar
end
end
