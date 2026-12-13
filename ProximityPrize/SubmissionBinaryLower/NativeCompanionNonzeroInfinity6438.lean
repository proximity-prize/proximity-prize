import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

private theorem nz_xphi (a : K[X]) (an : a ≠ 0) : planeMap a ≠ 0 :=
  fun z => an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

/-- Unconditional cross-phi infinity split on the `A.P ≠ 0` branch, derived from
`C A.gamma * A.cross B = A.G * B.den + A.secondG B * A.layer.den`.
Eliminates the `c2p2+f2+poleB` (`-385.85`) obstruction and tightens the `P ≠ 0`
logarithm residual from `-385.85` to `-174.09`. -/
theorem cross_phi_infinity_split6438 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Rn : R ≠ 0) (Tn : T ≠ 0) (Φn : A.secondPhi B ≠ 0) (Pn : A.P ≠ 0)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 445000)
    (normal : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4) :
    1048576 + 2 * spatialDegree A.layer.next + 4 * (A.layer.den.natDegree : ℤ) -
        spatialDegree (planeMap q * nativeShiftedQuotient s q r) -
        spatialDegree (rationalOdd A.layer.next) + spatialDegree B.next
      ≤ -2 * spatialDegree (A.secondPhi B) ∨
    (2097152 - bound4 D s + 4 * (A.layer.den.natDegree : ℤ) -
        2 * (spatialDegree A.P - spatialDegree B.next)
      ≤ -4 * spatialDegree (A.secondPhi B) ∧
     1048576 - 2 * spatialDegree R + 2 * (A.layer.den.natDegree : ℤ) -
        (spatialDegree A.P - spatialDegree B.next)
      ≤ -2 * spatialDegree (A.secondPhi B)) := by
  let d₀ := planeMap A.layer.den
  let d₁ := planeMap B.den
  let G₀ := planeMap A.G
  let G₁ := planeMap (A.secondG B)
  let W := planeMap (A.cross B)
  let γ := planeMap (C A.gamma)
  let Φ₀ := A.phi
  let Φ₁ := A.secondPhi B
  have d₀n : d₀ ≠ 0 := nz_xphi _ A.layer.den_ne
  have d₁n : d₁ ≠ 0 := nz_xphi _ B.den_ne
  have qe : planeMap q = A.layer.next * G₀ ^ 2 := A.layer.wronskian
  have G₀n : G₀ ≠ 0 := fun z => nz_xphi q qn (by rw [qe, z, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
  obtain ⟨G₁_poly_ne, G₁_deg⟩ := A.second_G_degree B bn width
  have G₁n : G₁ ≠ 0 := nz_xphi _ G₁_poly_ne
  have γn : γ ≠ 0 := nz_xphi _ (C_ne_zero.mpr A.gamma_ne)
  have Wn : W ≠ 0 := fun z => Pn (by
    rw [A.cross_eq B]
    change planeMap (A.cross B) = 0 at z
    rw [z, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
  have Φ₀n : Φ₀ ≠ 0 := A.phi_ne r p0 p2 q2 r2 normal
  have Φ₁n : Φ₁ ≠ 0 := Φn
  have cl : γ * W = G₀ * d₁ + G₁ * d₀ := by
    have h := congrArg planeMap (A.cross_locator B)
    simpa only [map_add, map_mul, γ, W, G₀, d₁, G₁, d₀] using h
  have eq₁ : d₀ * Φ₁ = d₁ * Φ₀ + γ * W * T := by
    change d₀ * (d₁ * R + G₁ * T) = d₁ * (d₀ * R + G₀ * T) + γ * W * T
    linear_combination -T * cl - (G₀ * d₁ * T) * CharTwo.two_eq_zero (R := E)
  have eq₂ : G₀ * Φ₁ = G₁ * Φ₀ + γ * W * R := by
    change G₀ * (d₁ * R + G₁ * T) = G₁ * (d₀ * R + G₀ * T) + γ * W * R
    linear_combination -R * cl - (G₁ * d₀ * R) * CharTwo.two_eq_zero (R := E)
  have deg_d₀ : spatialDegree d₀ = (A.layer.den.natDegree : ℤ) := spatialDegree_algebraMap _
  have deg_d₁ : spatialDegree d₁ = (B.den.natDegree : ℤ) := spatialDegree_algebraMap _
  have deg_G₀ : spatialDegree G₀ = 524288 + (A.layer.den.natDegree : ℤ) := by
    change spatialDegree (planeMap A.G) = _
    rw [spatialDegree_algebraMap, A.G_degree bn qn q2 width]
    push_cast; ring
  have deg_G₁ : spatialDegree G₁ = 524288 + (B.den.natDegree : ℤ) := by
    change spatialDegree (planeMap (A.secondG B)) = _
    rw [spatialDegree_algebraMap, G₁_deg]
    push_cast; ring
  have deg_γ : spatialDegree γ = 0 := by
    change spatialDegree (planeMap (C A.gamma)) = 0
    rw [spatialDegree_algebraMap, natDegree_C]; rfl
  have deg_W : 2 * spatialDegree W = spatialDegree A.P - spatialDegree B.next := by
    have h := congrArg spatialDegree (A.cross_eq B)
    change spatialDegree A.P = spatialDegree (B.next * W ^ 2) at h
    rw [spatialDegree_mul B.next_ne (pow_ne_zero 2 Wn), spatialDegree_pow Wn] at h
    push_cast at h; omega
  have deg_fo : spatialDegree (rationalOdd A.layer.next) =
      spatialDegree B.next + 2 * (B.den.natDegree : ℤ) := by
    have h := congrArg spatialDegree B.odd_eq
    change spatialDegree (rationalOdd A.layer.next) = spatialDegree (B.next * d₁ ^ 2) at h
    rw [spatialDegree_mul B.next_ne (pow_ne_zero 2 d₁n), spatialDegree_pow d₁n, deg_d₁] at h
    push_cast at h; omega
  have deg_Φ₀ : spatialDegree (planeMap q * nativeShiftedQuotient s q r) =
      2 * (spatialDegree A.layer.next + 524288 + (A.layer.den.natDegree : ℤ) + spatialDegree Φ₀) := by
    have sq : planeMap q * nativeShiftedQuotient s q r = (A.layer.next * G₀ * Φ₀) ^ 2 := by
      rw [A.shifted_eq r p2 q2 r2 normal]
      change planeMap q * (A.layer.next * A.phi ^ 2) = (A.layer.next * G₀ * A.phi) ^ 2
      linear_combination (A.layer.next * A.phi ^ 2) * qe
    rw [sq, spatialDegree_pow (mul_ne_zero (mul_ne_zero A.layer.next_ne G₀n) Φ₀n),
      spatialDegree_mul (mul_ne_zero A.layer.next_ne G₀n) Φ₀n,
      spatialDegree_mul A.layer.next_ne G₀n, deg_G₀]
    push_cast; ring
  have t4 : 4 * spatialDegree T ≤ bound4 D s - 2097152 := (A.quartic_infinity Tn normal).1
  have br₁ :
      1048576 + 2 * spatialDegree A.layer.next + 4 * (A.layer.den.natDegree : ℤ) -
          spatialDegree (planeMap q * nativeShiftedQuotient s q r) -
          spatialDegree (rationalOdd A.layer.next) + spatialDegree B.next
        ≤ -2 * spatialDegree Φ₁ ∨
      2097152 - bound4 D s + 4 * (A.layer.den.natDegree : ℤ) -
          2 * (spatialDegree A.P - spatialDegree B.next)
        ≤ -4 * spatialDegree Φ₁ := by
    have hd := spatialDegree_add_le (eq₁ ▸ mul_ne_zero d₀n Φ₁n)
    rw [← eq₁, spatialDegree_mul d₀n Φ₁n, spatialDegree_mul d₁n Φ₀n,
      spatialDegree_mul (mul_ne_zero γn Wn) Tn, spatialDegree_mul γn Wn,
      deg_d₀, deg_d₁, deg_γ] at hd
    rcases le_max_iff.mp hd with hA | hB
    · left; omega
    · right; omega
  have br₂ :
      1048576 + 2 * spatialDegree A.layer.next + 4 * (A.layer.den.natDegree : ℤ) -
          spatialDegree (planeMap q * nativeShiftedQuotient s q r) -
          spatialDegree (rationalOdd A.layer.next) + spatialDegree B.next
        ≤ -2 * spatialDegree Φ₁ ∨
      1048576 - 2 * spatialDegree R + 2 * (A.layer.den.natDegree : ℤ) -
          (spatialDegree A.P - spatialDegree B.next)
        ≤ -2 * spatialDegree Φ₁ := by
    have hd := spatialDegree_add_le (eq₂ ▸ mul_ne_zero G₀n Φ₁n)
    rw [← eq₂, spatialDegree_mul G₀n Φ₁n, spatialDegree_mul G₁n Φ₀n,
      spatialDegree_mul (mul_ne_zero γn Wn) Rn, spatialDegree_mul γn Wn,
      deg_G₀, deg_G₁, deg_γ] at hd
    rcases le_max_iff.mp hd with hA | hB
    · left; omega
    · right; omega
  rcases br₁ with hA | hB₁
  · exact Or.inl hA
  rcases br₂ with hA | hB₂
  · exact Or.inl hA
  exact Or.inr ⟨hB₁, hB₂⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
