-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart084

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
universe u
open IsLocalRing
variable {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra.EssFiniteType ℤ F[X]] {p : ℕ}
local notation "ρ" => algebraMap F[X] L
variable {D R : Derivation ℤ L L} {S : Finset F} {U G : F[X]}
variable {P Q : Polynomial (F[X])}
include K in
theorem global_factor (hn : G ≠ 0)
    (hd : ∀ i, G ∣ P.coeff i)
    (hl : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [Algebra F[X] A] [Algebra A L] [IsScalarTower F[X] A L] [IsFractionRing A L]
      [Algebra.EssFiniteType ℤ A],
      residue A (algebraMap F[X] A G) = 0 → dominates A (P.map ρ) (Q.map ρ))
    (i : ℕ) : G ∣ Q.coeff i := by
  apply return_base (K:=K) (L:=L) hn
  intro A _ _ _ _ _ _ _ _ hm
  have hg := (map_ne_zero_iff ρ (inj_base K)).mpr hn
  have hb : bounded A (ρ G)⁻¹ (P.map ρ) := by
    intro j
    obtain ⟨r,hr⟩ := hd j
    rw [coeff_map,hr,map_mul,inv_mul_cancel_left₀ hg]
    exact RingHom.mem_range.mpr
      ⟨algebraMap F[X] A r,(IsScalarTower.algebraMap_apply F[X] A L r).symm⟩
  have he := hl A hm _ hb i
  rw [coeff_map,mul_comm,← div_eq_mul_inv] at he
  exact he
include K in
theorem polar [CharP F p] (h : SmallSplit K L p)
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (fr : Frame F D R) (hs : fixedSites R S U)
    (m : Multiset L) (d : L) (a b c : L → L)
    (hb : ∀ y ∈ m, b y + a y * D y = 0) (hc : ∀ y ∈ m, c y + a y * R y = 0)
    (hl : P.map ρ = C d * (m.map (fun y => low S U y (a y) (b y))).prod)
    (hr : Q.map ρ = C d * (m.map (fun y => high S U y (a y) (b y) (c y))).prod)
    (hm : ∀ j, G ∣ P.coeff j) (i : ℕ) :
    G ∣ Q.coeff i := by
  apply global_factor (K:=K) (L:=L) hn hm _ i
  intro A _ _ _ _ _ _ _ _ he
  letI : NormalizedGCDMonoid A := Classical.arbitrary _
  rw [hl,hr]
  apply (dominates.refl A (C d)).mul
  apply dominates.list
  exact fun y hy => branch h hn hd he fr hs _ _ _ _ (hb y hy) (hc y hy)
end Koala73.Polar
end
end
