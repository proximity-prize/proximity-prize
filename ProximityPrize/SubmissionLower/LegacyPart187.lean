-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart186

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 230000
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
theorem split_at (P : Aj) (z : F) :
    specialize P z = C (P.content.map (evalRingHom z)) * specialize P.primPart z := by
  have h := congrArg (fun q : Aj => specialize q z) (eq_C_content_mul_primPart P)
  dsimp only [specialize] at h
  rw [Polynomial.map_mul,map_C] at h
  exact h
theorem split_dvd (G R : Bi) (z : F)
    (hn : G.map (evalRingHom z) ≠ 0)
    (hd : G.map η ∣ R.map η) :
    G.map (evalRingHom z) ∣ R.map (evalRingHom z) := by
  have hq : G.primPart ∣ R := by
    apply (isPrimitive_primPart _).dvd_of_fraction_map_dvd_fraction_map (K:=FractionRing F[X])
    refine dvd_trans ?_ hd
    obtain ⟨x,hx⟩ := primPart_dvd G
    have hv := congrArg (Polynomial.map η) hx
    rw [Polynomial.map_mul] at hv
    exact ⟨_,hv⟩
  have ht := congrArg (Polynomial.map (evalRingHom z)) (eq_C_content_mul_primPart G)
  rw [Polynomial.map_mul,Polynomial.map_C] at ht
  rw [ht] at hn ⊢
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp (left_ne_zero_of_mul hn)))
  rw [mul_comm]
  apply (associated_mul_unit_left (G.primPart.map (evalRingHom z)) _ hu).dvd_iff_dvd_left.mpr
  obtain ⟨x,rfl⟩ := hq
  rw [Polynomial.map_mul]
  exact dvd_mul_right _ _
theorem split_bounds (hp : P ≠ 0)
    (hx : ∀ i, (P.coeff i).natDegree ≤ e)
    (hz : ∀ i, narrow (P.coeff i) H) :
    P.content.natDegree ≤ e ∧ (∀ i, (P.primPart.coeff i).natDegree ≤ e)
      ∧ ∀ i, narrow (P.primPart.coeff i) H := by
  obtain ⟨j,hj⟩ := support_nonempty.mpr hp
  refine ⟨(natDegree_le_of_dvd (content_dvd_coeff j) (Polynomial.mem_support_iff.mp hj)).trans
    (hx j),?_⟩
  have hk (i : ℕ) : P.coeff i = P.content * P.primPart.coeff i := by
    have h := congrArg (fun q : Aj => q.coeff i) (eq_C_content_mul_primPart P)
    rw [coeff_C_mul] at h
    exact h
  have hh (i : ℕ) : (P.primPart.coeff i).natDegree ≤ e ∧ narrow (P.primPart.coeff i) H := by
    by_cases hi : P.primPart.coeff i = 0
    · rw [hi]
      exact ⟨by simp,fun j => by simp⟩
    have hn : P.coeff i ≠ 0 := (hk i).symm ▸ mul_ne_zero (mt content_eq_zero_iff.mp hp) hi
    have hd : P.primPart.coeff i ∣ P.coeff i := ⟨P.content,(hk i).trans (mul_comm ..)⟩
    exact ⟨(natDegree_le_of_dvd hd hn).trans (hx i),(hz i).factor hn hd⟩
  exact ⟨fun i => (hh i).1,fun i => (hh i).2⟩
end Koala73.Polar
end
end
