import ProximityPrize.SubmissionBinaryLower.FourthNatSeparate48
import ProximityPrize.SubmissionBinaryLower.FourthNatBatch48
import ProximityPrize.SubmissionBinaryLower.G48Ledger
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6407GateOrdinary
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
open B6430StrongFourthGates.Motion48 (exceptional)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)

theorem nascent {z:K} (d:NativeAt g z (P z) (Az z)) :
    nativeExceptional d.D=B6430StrongFourthGates.Motion48.exceptional g := by
  let B:=Finset.univ.filter fun i:I=>g.k i=2
  have eq:=Finset.card_filter_add_card_filter_not (s:=B) (fun i=>i∈regular g)
  have gs:B.filter (fun i=>i∈regular g)=regular g:=by
    ext i
    simp [B,B6407MixedTotal.regular]
  have no:B.filter (fun i=>i∉regular g)=Finset.univ.filter (fun i=>g.k i=2 ∧ i∉regular g):=by
    unfold B
    rw [Finset.filter_filter]
  rw [gs,no] at eq
  rw [←B6407H16Total.exceptional_eq_native d]
  unfold B6407H16Total.exceptionalCount B6430StrongFourthGates.Motion48.exceptional
  change B.card-_ = _
  omega

theorem joint_positions {z:K} (d:NativeAt g z (P z) (Az z)) (t:K[X]) :
    Tloss47 d.D t=(sites g (normalize t)).card := by
  unfold Tloss47 sites
  rw [d.orders]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  apply and_congr_right
  intro _
  change t.IsRoot _ ↔ (normalize t).IsRoot _
  rw [Polynomial.dvd_iff_isRoot.symm,Polynomial.dvd_iff_isRoot.symm,dvd_normalize_iff]

def mass (g:Model u₀ u₁ q) (Az:K→ Finset I) (y:K) :=
  ((Az y).filter fun i=>g.k i=0).card

theorem mass_eq {y:K} (d:NativeAt g y (P y) (Az y)) : d.D.a0=mass g Az y:=by
  unfold KerD45Data.a0 mass
  rw [d.fitSet,d.orders]

theorem mass_low {y:K} (Az:K→ Finset I) : mass g Az y ≤ count g.k 0 := by
  exact Finset.card_le_card fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
