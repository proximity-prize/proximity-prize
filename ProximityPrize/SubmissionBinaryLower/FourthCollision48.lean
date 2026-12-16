import ProximityPrize.SubmissionBinaryLower.FourthCollisionLayer48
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


open B6407Prefix.Sphere47


theorem collisionAffine48 (price:Equiv.LayerPrice48) (x:Pin f w g P Az) (hq:q=1∨q=2)
    (u:v.Equiv w) (ch:Chosen u g B) (U:Finset K) (all:∀y∈U,u.Admit B g y)
    (m k n rate cost:ℕ) (lo:2≤ m) (hi:m< k)
    (first:∀W⊆U,Set.InjOn u.tag47 W → W.card≤ rate)
    (scarce:∀a h l,m*l≤(x.d a h).D.n0→ LayerBudget47 (x.d a h).D n (l+160))
    (many:∀a h l,k*l≤(x.d a h).D.n0→ LayerBudget47 (x.d a h).D 12 (l+160))
    (fee:(m-1)*rate+(k-m)*LayerBound47 n ≤ cost) :
    ∃D⊆U,U.card≤ D.card+cost ∧ (D.image u.tag47).card≤90000010000 := by
  by_cases coll:Set.InjOn u.tag47 U
  · have s:=first U (Finset.Subset.refl U) coll
    have := Nat.le_mul_of_pos_left rate (by omega:0< m-1)
    exact ⟨∅,Finset.empty_subset _,by simp;omega,by simp⟩
  by_cases sz:6≤ U.card
  case neg =>
    exact ⟨U,Finset.Subset.refl U,by omega,Finset.card_image_le.trans (by omega)⟩
  have pair:∃y∈U,∃a∈U,u.tag47 y=u.tag47 a ∧ y≠a:=by
    by_contra! h
    exact coll (fun y hy a ha e=>h y hy a ha e)
  obtain ⟨y,hy,a,ha,e,ne⟩:=pair
  obtain ⟨td,cap⟩:=u.collision_cap47 hq (all y hy).mem (all a ha).mem e ne
  exact Layer47.dispose48 u.tag47 U m k n rate cost lo hi first
    (u.collision_layer48 price x hq ch all sz td cap m n lo scarce)
    (u.collision_layer48 price x hq ch all sz td cap k 12 (by omega) many) fee

end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
