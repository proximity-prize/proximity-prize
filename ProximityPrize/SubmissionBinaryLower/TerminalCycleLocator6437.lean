import ProximityPrize.SubmissionBinaryLower.TerminalCycleCut6437
import ProximityPrize.SubmissionBinaryLower.NativeFrob6437
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cycle

open Polynomial B6401Params B6407ExteriorNative B6407NativeLabelAssembly
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "F" => AlgebraicClosure K
local notation "jK" => (algebraMap K F)
attribute [local irreducible] Ndom

private theorem normalize (M J Y₂ : K[X]) (γ b : K)
    (src : M * (C b)^2048 = C γ * Y₂ + J^2048) (dy : Y₂.natDegree = 1024)
    (gn : γ ≠ 0) (bn : b ≠ 0)
    (old : ∃ c : K, J - C c * Y₂ ≠ 0 ∧ (J - C c * Y₂).natDegree ≤ 512) :
    let f := (b⁻¹)^2048 * γ
    let L := C f * Y₂
    let H := C b⁻¹ * J
    M = L + H^2048 ∧ L.natDegree = 1024 ∧
      ∃ c : K, H - C c * L ≠ 0 ∧ (H - C c * L).natDegree ≤ 512 := by
  intro f L H
  have fn : f ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero bn)) gn
  refine ⟨?_,(natDegree_C_mul fn).trans dy,?_⟩
  · have mult : C b⁻¹ * C b = 1 := by rw [←map_mul,inv_mul_cancel₀ bn,map_one]
    calc
      M = M * ((C b⁻¹ * C b)^2048) := by rw [mult,one_pow,mul_one]
      _ = (C b⁻¹)^2048 * (M * (C b)^2048) := by rw [mul_pow,mul_left_comm]
      _ = L + H^2048 := by
        unfold L H f
        rw [src,mul_add,←mul_assoc,map_mul,map_pow,mul_pow]
  · obtain ⟨c,cn,dc⟩ := old
    let z := b⁻¹ * c / f
    have adj : H - C z * L = C b⁻¹ * (J - C c * Y₂) := by
      have zz : z*f = b⁻¹*c := div_mul_cancel₀ _ fn
      unfold L H
      rw [mul_sub,←mul_assoc,←map_mul,zz,map_mul,mul_assoc]
    refine ⟨z,?_,?_⟩
    · rw [adj]
      exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero bn)) cn
    · rw [adj,natDegree_C_mul (inv_ne_zero bn)]
      exact dc

private theorem abstract_locator (M : K[X]) (J Y₂ e : K[X]) (γ : K)
    (src : M * e^2048 = C γ * Y₂ + J^2048) (dy : Y₂.natDegree = 1024)
    (gn : γ ≠ 0) (en : e ≠ 0) (de : e.natDegree = 0)
    (md : M.natDegree = 2097152) (lin : IsLinearized M)
    (roots : ∀ i, M.eval (BinaryIRSProfile.domain i) = 0)
    (hf : FixedCoefficients M)
    (old : ∃ c : K, J - C c * Y₂ ≠ 0 ∧ (J - C c * Y₂).natDegree ≤ 512) :
    ∃ U : K[X], U ≠ 0 ∧ U.natDegree ≤ 256 ∧ ∀ x : F,
      (J.map jK).eval x = 0 → (Y₂.map jK).eval x = 0 → (U.map jK).eval x = 0 := by
  obtain ⟨b,hb⟩ := natDegree_eq_zero.mp de
  rw [←hb] at src en
  have bn := C_ne_zero.mp en
  obtain ⟨rel,d,aux⟩ := normalize M J Y₂ γ b src dy gn bn old
  obtain ⟨U,un,du,van⟩ := cut _ _ _ rel d md lin roots
    hf domain_pow64 aux
  refine ⟨U,un,du,fun x hx hy => van x ?_ ?_⟩
  · rw [Polynomial.map_mul,eval_mul,hx,mul_zero]
  · rw [Polynomial.map_mul,eval_mul,hy,mul_zero]

theorem locator (J Y₂ e : K[X]) (γ : K)
    (src : Ndom * e^2048 = C γ * Y₂ + J^2048) (dy : Y₂.natDegree = 1024)
    (gn : γ ≠ 0) (en : e ≠ 0) (de : e.natDegree = 0)
    (old : ∃ c : K, J - C c * Y₂ ≠ 0 ∧ (J - C c * Y₂).natDegree ≤ 512) :
    ∃ U : K[X], U ≠ 0 ∧ U.natDegree ≤ 256 ∧ ∀ x : F,
      (J.map jK).eval x = 0 → (Y₂.map jK).eval x = 0 → (U.map jK).eval x = 0 := by
  have lin : IsLinearized Ndom := Eq.mp (congrArg IsLinearized subDomPoly_21)
    (subDomPoly_linearized_and_coeff1 21 le_rfl).1
  exact abstract_locator Ndom J Y₂ e γ src dy gn en de locator_degree lin locator_root
    Ndom_fixed_coeffs old

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cycle
