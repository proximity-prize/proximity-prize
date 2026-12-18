import ProximityPrize.SubmissionBinaryLower.FourthCollisionLayer48
import ProximityPrize.SubmissionBinaryLower.Sphere51Bad
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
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
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}
open B6407Prefix.Sphere47
theorem collisionAffine48 (price:Equiv.LayerPrice48) (x:Pin f w g P Az) (hq:q=1∨q=2)
  (u:v.Equiv w) (ch:Chosen u g B) (U:Finset K) (all:∀y∈U,u.Admit B g y)
  (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
  (first:∀W⊆U,Set.InjOn u.tag47 W→W.card≤138000000000000000):
  ∃D⊆U,U.card≤D.card+1310000000000000000 ∧ (D.image u.tag47).card≤90000010000:=by
 by_cases coll:Set.InjOn u.tag47 U
 ·have s:=first U (Finset.Subset.refl U) coll
  exact ⟨∅,Finset.empty_subset _,by simp;omega,by simp⟩
 by_cases sz:6≤ U.card
 case neg=>
  exact ⟨U,Finset.Subset.refl U,by omega,Finset.card_image_le.trans (by omega)⟩
 have pair:∃y∈U,∃a∈U,u.tag47 y=u.tag47 a∧y≠a:=by
  by_contra! h
  exact coll (fun y hy a ha e=>h y hy a ha e)
 obtain ⟨y,hy,a,ha,e,ne⟩:=pair
 obtain ⟨td,cap⟩:=u.collision_cap47 hq (all y hy).mem (all a ha).mem e ne
 have few:=u.collision_layer48 price x hq ch all sz td cap 4 (Or.inl rfl)
 have many:=u.collision_layer48 price x hq ch all sz td cap 32 (Or.inr rfl)
 let tag:=u.tag47
 have cnt:=Layer47.peel48 tag U 4 32 (by decide) (by decide)
 obtain ⟨R,sr,ir,cr,_⟩:=Layer47.select tag U 1 (fun _=>0)
 have ss:(Layer47.hits tag U 1).card≤138000000000000000:=by rw [←cr];exact first R sr ir
 have f4:(Layer47.hits tag U 4).card≤3650000000000000:=few
 have paid: U.card≤(Layer47.keep tag U 32).card+517000000000000000:=by clear * - cnt ss f4;omega
 obtain ⟨sub,im,cs⟩:=Layer47.keep_spec tag U 32
 by_cases bound210:(x.d u.z u.hz.mem).D.n0≤210
 ·have tags:(Layer47.hits tag U 32).card≤3650000000000000:=by simpa only [show (32:ℕ)≠4 by decide,if_false,show (32:ℕ)≠4 by decide,if_false,bound210,if_true] using many
  have kept:(Layer47.keep tag U 32).card≤790000000000000000:=by
   rw [cs]
   calc
    _ ≤ ∑_a∈Layer47.hits tag U 32, (210:ℕ) := by
     refine Finset.sum_le_sum fun j hj=>?_
     exact (u.widthBad51 x hq bad ch all sz td j (le_trans (by decide:2≤32) (Finset.mem_filter.mp hj).2)).trans bound210
    _ ≤ _ :=by rw [Finset.sum_const,smul_eq_mul];omega
  exact ⟨∅,Finset.empty_subset _,by rw[Finset.card_empty];omega,by simp⟩
 by_cases bound340:(x.d u.z u.hz.mem).D.n0≤340
 ·have tags:(Layer47.hits tag U 32).card≤2200000000000000:=by simpa only [show (32:ℕ)≠4 by decide,if_false,show (32:ℕ)≠4 by decide,if_false,bound210,bound340,if_true] using many
  have kept:(Layer47.keep tag U 32).card≤790000000000000000:=by
   rw [cs]
   calc
    _ ≤ ∑_a∈Layer47.hits tag U 32, (340:ℕ) := by
     refine Finset.sum_le_sum fun j hj=>?_
     exact (u.widthBad51 x hq bad ch all sz td j (le_trans (by decide:2≤32) (Finset.mem_filter.mp hj).2)).trans bound340
    _ ≤ _ :=by rw [Finset.sum_const,smul_eq_mul];omega
  exact ⟨∅,Finset.empty_subset _,by rw[Finset.card_empty];omega,by simp⟩
 by_cases bound530:(x.d u.z u.hz.mem).D.n0≤530
 ·have tags:(Layer47.hits tag U 32).card≤1460000000000000:=by simpa only [show (32:ℕ)≠4 by decide,if_false,show (32:ℕ)≠4 by decide,if_false,bound210,bound340,bound530,if_true] using many
  have kept:(Layer47.keep tag U 32).card≤790000000000000000:=by
   rw [cs]
   calc
    _ ≤ ∑_a∈Layer47.hits tag U 32, (530:ℕ) := by
     refine Finset.sum_le_sum fun j hj=>?_
     exact (u.widthBad51 x hq bad ch all sz td j (le_trans (by decide:2≤32) (Finset.mem_filter.mp hj).2)).trans bound530
    _ ≤ _ :=by rw [Finset.sum_const,smul_eq_mul];omega
  exact ⟨∅,Finset.empty_subset _,by rw[Finset.card_empty];omega,by simp⟩
 by_cases bound860:(x.d u.z u.hz.mem).D.n0≤860
 ·have tags:(Layer47.hits tag U 32).card≤800000000000000:=by simpa only [show (32:ℕ)≠4 by decide,if_false,show (32:ℕ)≠4 by decide,if_false,bound210,bound340,bound530,bound860,if_true] using many
  have kept:(Layer47.keep tag U 32).card≤790000000000000000:=by
   rw [cs]
   calc
    _ ≤ ∑_a∈Layer47.hits tag U 32, (860:ℕ) := by
     refine Finset.sum_le_sum fun j hj=>?_
     exact (u.widthBad51 x hq bad ch all sz td j (le_trans (by decide:2≤32) (Finset.mem_filter.mp hj).2)).trans bound860
    _ ≤ _ :=by rw [Finset.sum_const,smul_eq_mul];omega
  exact ⟨∅,Finset.empty_subset _,by rw[Finset.card_empty];omega,by simp⟩
 have tags:(Layer47.hits tag U 32).card≤90000010000:=by simpa only [show (32:ℕ)≠4 by decide,if_false,bound210,bound340,bound530,bound860,if_false] using many
 exact ⟨_,sub,by omega,(Finset.card_le_card im).trans tags⟩
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
