import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCollisionMove47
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Layer47
variable {T:Type*} [DecidableEq T] (tag:K→ T) (U:Finset K)


open B6407Prefix.Sphere47

theorem peel48 (m k:ℕ) (lo:2≤ m) (hi:m< k) :
    U.card ≤ (keep tag U k).card+(m-1)*(hits tag U 1).card+(k-m)*(hits tag U m).card := by
  rw [←sizes tag U,(keep_spec tag U k).2.2]
  simp only [hits,Finset.card_filter,Finset.sum_filter,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun a _=>by split_ifs <;> simp only [mul_zero,mul_one] <;> omega)

theorem dispose48 (m k n rate cost:ℕ) (lo:2≤ m) (hi:m< k)
    (first:∀W⊆U,Set.InjOn tag W → W.card≤ rate)
    (few:(hits tag U m).card≤ LayerBound47 n)
    (many:(hits tag U k).card≤ LayerBound47 12)
    (cap:(m-1)*rate+(k-m)*LayerBound47 n ≤ cost) :
    ∃D⊆U,U.card≤ D.card+cost ∧ (D.image tag).card≤90000010000 := by
  obtain ⟨sub,im,_⟩:=keep_spec tag U k
  obtain ⟨W,s,i,c,_⟩:=select tag U 1 (fun _=>0)
  have ss: (hits tag U 1).card≤ rate:=c ▸ first W s i
  have a:=Nat.mul_le_mul_left (m-1) ss
  have b:=Nat.mul_le_mul_left (k-m) few
  have h:=peel48 tag U m k lo hi
  exact ⟨_,sub,by omega,(Finset.card_le_card im).trans many⟩

end Layer47

end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
