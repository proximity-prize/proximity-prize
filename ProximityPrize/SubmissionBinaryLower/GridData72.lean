import ProximityPrize.SubmissionBinaryLower.OffGrid72
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial B6407Table4Common B6402HardFactor B6402MixedDegree AlphaTerminalLog6430
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def StableGrid72 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (D:KerD45Data) : Prop :=
 ∃ H:K[X][X], H≠0 ∧ (∀ i:I,H.eval (C (BinaryIRSProfile.domain i))≠0) ∧
   H.natDegree≤417126 ∧ (offGrid72 D).card≤H.natDegree ∧
   (∀ j:ℕ,(H.coeff j).natDegree≤42*q) ∧ Polynomial.C H ∣ f.F.coeff 1

def StableOffGrid72 : Prop :=
 ∀ {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q),f.WF≤5660000 → mixed q f.F≤42*q →
  ∃ E:Finset K,E.card≤499999000*q ∧ ∀ z∉E,∀ (P:K[X]) (Az:Finset I),∀ d:NativeAt f z P Az,
    StableGrid72 f d.D
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
