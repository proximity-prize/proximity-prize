import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (Ndom)
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "K" => B6401Params.Fld

theorem domain_pow64 (i : BinaryIRSProfile.Index) :
    (BinaryIRSProfile.domain i) ^ (2 ^ 64 : ℕ) = BinaryIRSProfile.domain i := by
  have h : BinaryIRSProfile.baseDomain i ^ (2 ^ 64 : ℕ) = BinaryIRSProfile.baseDomain i := by
    rw [← BF64.card_bf64]
    exact FiniteField.pow_card _
  let e : BF64 →+* K := CompPoly.Extension.Ext.ofBaseRingHom _
  change (e (BinaryIRSProfile.baseDomain i)) ^ (2 ^ 64 : ℕ) = e (BinaryIRSProfile.baseDomain i)
  rw [← map_pow, h]

private theorem factor_fixed {ι : Type} [Fintype ι] (d : ι → K) (φ : K →+* K)
    (fixed : ∀ i, φ (d i) = d i) :
    (∏ i, ((Polynomial.X : K[X]) - C (d i))).map φ = ∏ i, ((Polynomial.X : K[X]) - C (d i)) := by
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro a _
  rw [Polynomial.map_sub, map_X, map_C, fixed]

private theorem fixed_coeff (M : K[X]) (φ : K →+* K) (h : M.map φ = M) (i : ℕ) :
    φ (M.coeff i) = M.coeff i := by
  rw [← coeff_map, h]

def FixedCoefficients (M : K[X]) : Prop :=
  ∀ i : ℕ, (M.coeff i) ^ (2 ^ 64 : ℕ) = M.coeff i

private theorem fixed_product {ι : Type} [Fintype ι] (d : ι → K)
    (fixed : ∀ a, d a ^ (2 ^ 64 : ℕ) = d a) :
    FixedCoefficients (∏ a, ((Polynomial.X : K[X]) - C (d a))) := by
  let φ : K →+* K := iterateFrobenius K 2 64
  have hfix (a : ι) : φ (d a) = d a := fixed _
  intro i
  exact fixed_coeff _ φ (factor_fixed d φ hfix) i

theorem Ndom_fixed_coeffs : FixedCoefficients Ndom := by
  unfold Ndom
  exact fixed_product (fun a : B6401Params.Idx => BinaryIRSProfile.domain a) domain_pow64

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
