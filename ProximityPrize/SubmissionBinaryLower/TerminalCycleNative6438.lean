import ProximityPrize.SubmissionBinaryLower.TerminalCycleAbstract6438
import ProximityPrize.SubmissionBinaryLower.TerminalCycleDomain6438
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 6600

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6422Locator B6438Cycle
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Ndom

theorem native_step
    (M : K[X]) (de : M.natDegree=2097152) (lin : IsLinearized M)
    (roots : ∀ i, M.eval (BinaryIRSProfile.domain i)=0)
    (convers : ∀ x : L, (M.map jK).eval x=0 → ∃ i : I, x=jK (BinaryIRSProfile.domain i)) (J Y₂ : K[X]) (b γ : K)
    (bn : b ≠ 0) (gn : γ ≠ 0) (dy : Y₂.natDegree=1024)
    (src : M * C b = C γ * Y₂ + J^2048)
    (given : ∃ c : K, J - C c * Y₂ ≠ 0 ∧ (J - C c * Y₂).natDegree ≤ 512) :
    ∃ Q : K[X], Q≠0 ∧ Q.natDegree ≤ 256 ∧
      ∀ x : L, (J.map jK).eval x=0 → (Y₂.map jK).eval x=0 → (Q.map jK).eval x=0 := by

  unfold IsLinearized at lin
  exact @overlap_generic K I L _ _ _ _ BinaryIRSProfile.domain jK BinaryIRSProfile.card_index
    M de lin cycle_period roots convers J Y₂ b γ bn gn dy src given

theorem improved_overlap (J Y₂ : K[X]) (b γ : K)
    (bn : b ≠ 0) (gn : γ ≠ 0) (dy : Y₂.natDegree=1024)
    (src : Ndom * C b = C γ * Y₂ + J^2048)
    (given : ∃ c : K, J - C c * Y₂ ≠ 0 ∧ (J - C c * Y₂).natDegree ≤ 512) :
    ∃ Q : K[X], Q≠0 ∧ Q.natDegree ≤ 256 ∧
      ∀ x : L, (J.map jK).eval x=0 → (Y₂.map jK).eval x=0 → (Q.map jK).eval x=0 := by

  have lin : IsLinearized Ndom := Eq.mp (congrArg IsLinearized subDomPoly_21)
    (subDomPoly_linearized_and_coeff1 21 le_rfl).1
  exact native_step Ndom locator_degree lin locator_root root_comes_from_domain J Y₂ b γ bn gn dy src given

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
