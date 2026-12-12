import ProximityPrize.SubmissionBinaryLower.OrdinaryFamilyTickets6407
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401FactorBound (G_val)
open B6402HardFactor B6407Table4Common
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure GeometricRepresentative {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) : Prop where
  gapLo : 0≤G_val d.D.W_F d.D.k d.D.Az
  degreeHi : d.D.W_F≤5545500
  orderCap : ∀ i,d.D.k i≤3

instance {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {z : K} {P : K[X]} {Az : Finset I}
    {d : NativeAt f z P Az} : Coe (LowRepresentative d) (GeometricRepresentative d) where
  coe low := ⟨low.gapLo,low.degreeHi,low.orderCap⟩
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
