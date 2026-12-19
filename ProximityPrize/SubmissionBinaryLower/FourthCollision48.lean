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
set_option maxHeartbeats 6500000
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
/- First split off multiplicities one and two. The other three
   bands exploit the same omitted set at different thresholds. -/
private theorem counts54 (N:ℕ→ℕ) (c size:ℕ) (small:c≤850)
  (first:N 1≤138000000000000000)
  (cover:∀n:ℕ,35≤n→c≤n→size≤2*N 1+5*N 3+28*N 8+(n-35)*N 36)
  (bill:∀m:ℕ,2≤m→∀z:ℕ,(∀l:ℕ,m*l≤c→Coupon54 l c z)→N m≤z):
  size≤1310000000000000000:=by
 have p3:=bill 3 (by decide) 16050000000000000 (fun l h=>Or.inl ⟨_,ticket54_neg,by unfold Credit54;omega⟩)
 by_cases c0:c≤92
 ·have p8:=bill 8 (by decide) 11100000000000000 (fun l h=>Or.inl ⟨_,ticket54_0,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 11100000000000000 (fun l h=>Or.inl ⟨_,ticket54_0,by unfold Credit54;omega⟩)
  have z:=cover 92 (by decide) c0
  clear * - z first p3 p8 p36;omega
 by_cases c1:c≤143
 ·have p8:=bill 8 (by decide) 7890000000000000 (fun l h=>Or.inl ⟨_,ticket54_14985,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 6780000000000000 (fun l h=>Or.inl ⟨_,ticket54_22627,by unfold Credit54;omega⟩)
  have z:=cover 143 (by decide) c1
  clear * - z first p3 p8 p36;omega
 by_cases c2:c≤177
 ·have p8:=bill 8 (by decide) 6760000000000000 (fun l h=>Or.inl ⟨_,ticket54_23203,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 5370000000000000 (fun l h=>Or.inl ⟨_,ticket54_35035,by unfold Credit54;omega⟩)
  have z:=cover 177 (by decide) c2
  clear * - z first p3 p8 p36;omega
 by_cases c3:c≤202
 ·have p8:=bill 8 (by decide) 6070000000000000 (fun l h=>Or.inl ⟨_,ticket54_28682,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 4680000000000000 (fun l h=>Or.inl ⟨_,ticket54_43307,by unfold Credit54;omega⟩)
  have z:=cover 202 (by decide) c3
  clear * - z first p3 p8 p36;omega
 by_cases c4:c≤222
 ·have p8:=bill 8 (by decide) 5650000000000000 (fun l h=>Or.inl ⟨_,ticket54_32711,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 4240000000000000 (fun l h=>Or.inl ⟨_,ticket54_49390,by unfold Credit54;omega⟩)
  have z:=cover 222 (by decide) c4
  clear * - z first p3 p8 p36;omega
 by_cases c5:c≤243
 ·have p8:=bill 8 (by decide) 5290000000000000 (fun l h=>Or.inl ⟨_,ticket54_35933,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 3870000000000000 (fun l h=>Or.inl ⟨_,ticket54_54256,by unfold Credit54;omega⟩)
  have z:=cover 243 (by decide) c5
  clear * - z first p3 p8 p36;omega
 by_cases c6:c≤262
 ·have p8:=bill 8 (by decide) 5010000000000000 (fun l h=>Or.inl ⟨_,ticket54_39317,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 3570000000000000 (fun l h=>Or.inl ⟨_,ticket54_59365,by unfold Credit54;omega⟩)
  have z:=cover 262 (by decide) c6
  clear * - z first p3 p8 p36;omega
 by_cases c7:c≤283
 ·have p8:=bill 8 (by decide) 4760000000000000 (fun l h=>Or.inl ⟨_,ticket54_42379,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 3300000000000000 (fun l h=>Or.inl ⟨_,ticket54_63988,by unfold Credit54;omega⟩)
  have z:=cover 283 (by decide) c7
  clear * - z first p3 p8 p36;omega
 by_cases c8:c≤307
 ·have p8:=bill 8 (by decide) 4470000000000000 (fun l h=>Or.inl ⟨_,ticket54_45763,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 3040000000000000 (fun l h=>Or.inl ⟨_,ticket54_69097,by unfold Credit54;omega⟩)
  have z:=cover 307 (by decide) c8
  clear * - z first p3 p8 p36;omega
 by_cases c9:c≤338
 ·have p8:=bill 8 (by decide) 4190000000000000 (fun l h=>Or.inl ⟨_,ticket54_49630,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 2760000000000000 (fun l h=>Or.inl ⟨_,ticket54_74937,by unfold Credit54;omega⟩)
  have z:=cover 338 (by decide) c9
  clear * - z first p3 p8 p36;omega
 by_cases c10:c≤384
 ·have p8:=bill 8 (by decide) 3860000000000000 (fun l h=>Or.inl ⟨_,ticket54_54625,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 2420000000000000 (fun l h=>Or.inl ⟨_,ticket54_82479,by unfold Credit54;omega⟩)
  have z:=cover 384 (by decide) c10
  clear * - z first p3 p8 p36;omega
 by_cases c11:c≤464
 ·have p8:=bill 8 (by decide) 3400000000000000 (fun l h=>Or.inl ⟨_,ticket54_62038,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 2000000000000000 (fun l h=>Or.inl ⟨_,ticket54_93671,by unfold Credit54;omega⟩)
  have z:=cover 464 (by decide) c11
  clear * - z first p3 p8 p36;omega
 by_cases c12:c≤674
 ·have p8:=bill 8 (by decide) 2760000000000000 (fun l h=>Or.inl ⟨_,ticket54_74929,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 1370000000000000 (fun l h=>Or.inl ⟨_,ticket54_113135,by unfold Credit54;omega⟩)
  have z:=cover 674 (by decide) c12
  clear * - z first p3 p8 p36;omega
 by_cases c13:c≤850
 ·have p8:=bill 8 (by decide) 1490000000000000 (fun l h=>Or.inl ⟨_,ticket54_108768,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 140000000000000 (fun l h=>Or.inl ⟨_,ticket54_164229,by unfold Credit54;omega⟩)
  have z:=cover 850 (by decide) c13
  clear * - z first p3 p8 p36;omega
 omega
theorem collisionAffine48 (price:Equiv.LayerPrice48) (x:Pin f w g P Az) (hq:q=1∨q=2)
  (u:v.Equiv w) (ch:Chosen u g B) (U:Finset K) (all:∀y∈U,u.Admit B g y)
  (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
  (first:∀W⊆U,Set.InjOn u.tag47 W→W.card≤138000000000000000):
  ∃D⊆U,U.card≤D.card+1310000000000000000∧(D.image u.tag47).card≤90000010000:=by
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
 let tag:=u.tag47
 let C:=(u.drop50 g).card
 have bill:=u.collision_layer48 price x hq ch all sz td cap
 obtain ⟨R,sr,ir,cr,_⟩:=Layer47.select tag U 1 (fun _=>0)
 have ss:(Layer47.hits tag U 1).card≤138000000000000000:=by rw [←cr];exact first R sr ir
 by_cases small:C≤850
 ·have widths (n:ℕ) (hn:35≤n) (cn:C≤n) :=
   Layer47.charge54 tag U n hn (fun j h=>(u.widthBad51 x hq bad ch all sz td j h).trans cn)
  have paid:=counts54 (fun m=>(Layer47.hits tag U m).card) C U.card small ss widths bill
  exact ⟨∅,Finset.empty_subset _,by simpa using paid,by simp⟩
 have p8:(Layer47.hits tag U 8).card≤11100000000000000:=
  bill 8 (by decide) _ (fun l h=>Or.inl ⟨_,ticket54_0,by unfold Credit54;omega⟩)
 have p36:(Layer47.hits tag U 36).card≤90000010000:=
  bill 36 (by decide) _ (fun l h=>Or.inr ⟨lt_of_not_ge small,h,rfl⟩)
 obtain ⟨sub,im,_⟩:=Layer47.keep_spec tag U 36
 have cnt:=Layer47.peel48 tag U 8 36 (by decide) (by decide)
 refine ⟨_,sub,?_,(Finset.card_le_card im).trans p36⟩
 clear * - p8 ss cnt
 omega
