import ProximityPrize.SubmissionBinaryLower.FourthDisjoint49
import ProximityPrize.SubmissionBinaryLower.FourthJointFinal48
import ProximityPrize.SubmissionBinaryLower.G48Entry
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
open LinearJet.Pencil.Reduced Sphere47
theorem live_credits48:CreditLaw48:=by
  intro D s t
  obtain ⟨a,b,c,d,_⟩:=AlphaTerminalLog6430.g_layers_cap48 t.1 t.2
  exact ⟨a,b,c,d,AlphaTerminalLog6430.g_refund6451 t.1⟩
theorem live_finance48 (prices:AlphaTerminalLog6430.RateLaw51):LinearJet.Pencil.Funding48:=by
  intro D S q f j p z y m s w b h g sp flat c T₀ U V tp cp hu cv du ix H
  exact sp.ledger48 prices b h.1 g flat c tp cp hu cv du _ H H.1 H.2.1 h.2
theorem close_main47:Close47:=by
  constructor
  · intro u₀ u₁ q hq g win P Az V n gs
    exact Equiv.split_ab49 hq win n gs
  intro u₀ u₁ q hq g win S P Az _ _ ⟨nn,stable⟩ W sub large cap side
  rcases side with ⟨gl,rfl⟩|⟨ab,rfl⟩
  · exact close_side48 @layer47 live_credits48 (live_finance48 AlphaTerminalLog6430.nativeRateLaw51) hq win
      1700000000000000000 4999000000000000000 W large ⟨nn,fun z hz=> stable z (sub hz)⟩ (Or.inl ⟨gl,rfl,rfl⟩)
  · exact close_side48 @layer47 live_credits48 (live_finance48 AlphaTerminalLog6430.nativeRateLaw51) hq win
      280000000000000000 4999000000000000000 W large ⟨nn,fun z hz=> stable z (sub hz)⟩ (Or.inr ⟨ab,rfl,rfl⟩)
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
