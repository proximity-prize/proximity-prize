-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart195

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 210000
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
theorem test_irred {D : Type*} [CommRing D] [IsDomain D] [IsGCDMonoid D]
    {v w : D[X]} (hv : Irreducible v) (hm : 0 < v.natDegree)
    (hw : w.natDegree ≤ v.natDegree) (h : ¬v ∣ w) :
    resultant v w v.natDegree v.natDegree ≠ 0 := by
  let L := FractionRing D
  let ρ := algebraMap D L
  have hp := hv.isPrimitive hm.ne'
  have hi := (hp.irreducible_iff_irreducible_map_fraction_map (K:=L)).mp hv
  apply (via_map ρ (IsFractionRing.injective D L) rfl hm hw).mpr
  exact hi.coprime_iff_not_dvd.mpr (fun ht =>
    h (hp.dvd_of_fraction_map_dvd_fraction_map (K:=L) ht))
theorem test_y [CharP F p] (hq : Irreducible q) (hm : 0 < q.natDegree)
    (hp : q.natDegree < p) : resultant q (derivative q) q.natDegree q.natDegree ≠ 0 := by
  have hlt := natDegree_derivative_lt hm.ne'
  apply test_irred hq hm hlt.le
  intro hd
  have hz : derivative q ≠ 0 := by
    intro h
    have ht := coeff_derivative q (q.natDegree-1)
    rw [h,coeff_zero,Nat.sub_add_cancel hm,coeff_natDegree,← Nat.cast_add_one,
      Nat.sub_add_cancel hm] at ht
    exact Nat.not_dvd_of_pos_of_lt hm hp ((CharP.cast_eq_zero_iff (Polynomial (Polynomial F)) p _).mp
      ((mul_eq_zero.mp ht.symm).resolve_left (leadingCoeff_ne_zero.mpr hq.ne_zero)))
  exact not_le.mpr hlt (natDegree_le_of_dvd hd hz)
theorem fleck_lt (h : fleck q ≠ 0) : highZ (fleck q) < highZ q := by
  have hk := highZ_le.mp (le_refl (highZ q))
  have hm : 0 < highZ q := by
    by_contra! he
    apply h
    ext i j : 4
    rw [fleck,byCoeff_at,byCoeff_at,speed_eq,coeff_zero,coeff_zero]
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((hk i j).trans he)),derivative_C]
  suffices highZ (fleck q) ≤ highZ q - 1 by omega
  apply highZ_le.mpr
  intro i j
  rw [fleck,byCoeff_at,byCoeff_at,speed_eq]
  exact (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (hk i j) 1)
theorem test_z (hq : Irreducible q) (hm : 0 < q.natDegree) (hz : fleck q ≠ 0) :
    resultant q (fleck q) q.natDegree q.natDegree ≠ 0 := by
  apply test_irred hq hm (byCoeff_le _ _)
  rintro ⟨a,ha⟩
  have h : a ≠ 0 := by intro hn; rw [hn,mul_zero] at ha;exact hz ha
  have ht := fleck_lt hz
  rw [fleck,ha,highZ_mul hq.ne_zero h] at ht
  omega
end Koala73.Polar
end
end
