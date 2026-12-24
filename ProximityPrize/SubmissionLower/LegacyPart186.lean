-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart185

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
variable {F : Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable {r H e g : ℕ} {P : Polynomial (Polynomial (Polynomial F))} {R S : Polynomial (Polynomial F)}
theorem total [Fintype F] {s : Finset F}
    (hp : P.IsPrimitive)
    (hx : ∀ i, (P.coeff i).natDegree ≤ e)
    (hz : ∀ i, narrow (P.coeff i) H)
    (hc : e*P.natDegree < Fintype.card F)
    (hv : ∀ z ∈ s, specialize P z ≠ 0 ∧ g ≤ (specialize P z).content.natDegree) :
    s.card*g ≤ 2*e*H := by
  obtain ⟨j,hj,hm⟩ := pick_max hp.ne_zero
  obtain ⟨c,hf⟩ := pick_good hp hj ((Nat.mul_le_mul_right _ (hx j)).trans_lt hc)
  obtain ⟨hn,hw⟩ := single_mix hm hz c
  refine le_trans (price_pair hj hf (hz j) hw hn (fun z => (specialize P z).content) ?_)
    (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 2 (hx j)))
  intro z hzs
  refine ⟨(hv z hzs).2,?_,?_,picked_dvd P z c⟩
  · obtain ⟨i,hi⟩ := support_nonempty.mpr (hv z hzs).1
    have ht := natDegree_le_of_dvd (content_dvd_coeff (p:=specialize P z) i) (Polynomial.mem_support_iff.mp hi)
    rw [specialize,coeff_map] at ht
    exact ht.trans ((natDegree_map_le (f:=evalRingHom z) (p:=P.coeff i)).trans (hm i))
  · have ht := content_dvd_coeff (p:=specialize P z) j
    rw [specialize,coeff_map] at ht
    exact ht
end Koala73.Polar
end
end
