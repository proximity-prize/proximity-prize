-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart187

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 250000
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
def fleck (q : Aj) := byCoeff (byCoeff (speed F)) q
def cert (q : Aj) (m : ℕ) :=
  q.coeff m * resultant q (derivative q) m m * resultant q (fleck q) m m
theorem cert_narrow (hq : ∀ i, narrow (q.coeff i) H) :
    narrow (cert q m) ((4*m+1)*H) := by
  let v := (Size.deg F).lift
  have hc : v.lift.ok q H := hq
  have hb : v.lift.ok (fleck q) H := by
    intro i j
    rw [fleck,byCoeff_at,byCoeff_at,speed_eq]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hq i j))
  have hk := v.mul (v.mul (hc m) (v.res m m hc (v.der_ok hc))) (v.res m m hc hb)
  rw [show (4*m+1)*H = H+(m*H+m*H)+(m*H+m*H) by ring]
  exact hk
theorem cert_ne (he : q.natDegree = m) (hm : 0 < m)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0) :
    cert q m ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ hy) hb
  rw [← he,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  intro h
  rw [h,natDegree_zero] at he
  omega
theorem spec_deg {z : F} (he : q.natDegree = m) (hpos : 0 < m) (hc : (cert q m).map (evalRingHom z) ≠ 0) :
    (specialize q z).natDegree = m ∧
    ((specialize q z).map η).Separable ∧
    ∀ f : F[X], (specialize q z).eval f = 0 → (specialize (fleck q) z).eval f ≠ 0 := by
  rw [cert,Polynomial.map_mul,Polynomial.map_mul] at hc
  obtain ⟨h,hb⟩ := mul_ne_zero_iff.mp hc
  obtain ⟨hm,hy⟩ := mul_ne_zero_iff.mp h
  have he' : (specialize q z).natDegree = m := by
    apply le_antisymm (natDegree_map_le.trans_eq he)
    apply le_natDegree_of_ne_zero
    rw [coeff_map]
    exact hm
  have hp : 0 < m := by
    exact hpos
  have hi := IsFractionRing.injective F[X] L₀
  refine ⟨he',(sep_test η hi he' hp).mp ?_,fun f hf =>
    eval_ne_test η hi he' hp (natDegree_map_le.trans ((byCoeff_le _ _).trans_eq he)) ?_ hf⟩
  · rw [specialize,derivative_map,resultant_map_map]
    exact hy
  simp only [specialize,resultant_map_map]
  exact hb
end Koala73.Polar
end
end
