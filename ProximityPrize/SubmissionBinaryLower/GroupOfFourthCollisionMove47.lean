import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.FourthLayerBudget47
set_option autoImplicit false
section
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
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}

end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}

namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

section
theorem collision_det47 {y a:K} (hy:y∈u.V) (ha:a∈u.V)
    (e:u.tag47 y=u.tag47 a):u.det47 y a=0:=by
  apply (mul_eq_zero.mp (show u.denom u.z*u.det47 y a=0 by
    rw [←u.detspec,(u.tags hy ha).mp e,CharTwo.add_self_eq_zero])).resolve_left u.dn0

theorem collision_char47 (hq:q=1∨q=2) {y a:K} (ne:y≠a):IsUnit (C (y^q)+C (a^q)):=by
  have one:=zc47_unit hq ne
  have e:(C (y^q)+C (a^q))^2=zc47 q y-zc47 q a:=by
    rw [sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2];rfl
  rw [←e,sq] at one
  exact isUnit_of_mul_isUnit_left one

theorem collision_cap47 (hq:q=1∨q=2) {y a:K} (hy:y∈u.V) (ha:a∈u.V)
    (e:u.tag47 y=u.tag47 a) (ne:y≠a):
    v.t.natDegree=0∧v.V.natDegree≤1048575+(p.r u.z).natDegree:=by
  have d:=u.collision_det47 hy ha e
  have h:(C (y^q)+C (a^q))*v.V=w.P y*u.denom a+w.P a*u.denom y:=
    (eq_neg_of_add_eq_zero_right d).trans (CharTwo.neg_eq _)
  have iu:=collision_char47 hq ne
  have dv:v.t∣v.V:=by
    obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp iu

    have ht:v.t∣(C (y^q)+C (a^q))*v.V:=by
      rw [h]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    have t:=dvd_mul_of_dvd_left ht b
    rwa [mul_right_comm,hb,one_mul] at t
  have td:=(unit47 v.tn).mp (v.cop.isUnit_of_dvd' dvd_rfl dv)
  refine ⟨td,?_⟩
  have k:=u.height47 hy
  have l:=u.height47 ha
  have b:v.V.natDegree≤((C (y^q)+C (a^q))*v.V).natDegree:=by
    by_cases n:v.V=0
    · simp [n]
    rw [natDegree_mul iu.ne_zero n]
    omega
  rw [h] at b
  apply b.trans
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (Nat.add_le_add (w.pd _ (u.good y hy).mem) (by omega))
  · exact natDegree_mul_le.trans (Nat.add_le_add (w.pd _ (u.good a ha).mem) (by omega))

end
section
def shift47 (a y:K):=u.denom a*w.P y+v.u a y

theorem shift_cross47 (a y b:K):
    u.shift47 a y*u.denom b+u.shift47 a b*u.denom y=u.denom a*u.det47 y b:=by
  let c:=fun r:K=>C (r^q)
  change ((p.r₀+c a*p.r₁)*v.t*w.P y+(c a+c y)*v.V)*((p.r₀+c b*p.r₁)*v.t)+
      ((p.r₀+c a*p.r₁)*v.t*w.P b+(c a+c b)*v.V)*((p.r₀+c y*p.r₁)*v.t)=
      (p.r₀+c a*p.r₁)*v.t*(w.P y*((p.r₀+c b*p.r₁)*v.t)+w.P b*((p.r₀+c y*p.r₁)*v.t)+(c y+c b)*v.V)
  linear_combination (p.r₀*c a+p.r₁*c y*c b)*v.V*v.t*CharTwo.two_eq_zero (R:=K[X])

theorem shift_compose47 (a y:K):
    p.r a*v.t*u.numer y+v.u u.z a*u.denom y=u.denom u.z*u.shift47 a y:=by
  let c:=fun r:K=>C (r^q)
  change (p.r₀+c a*p.r₁)*v.t*((p.r₀+c u.z*p.r₁)*v.t*w.P y+(c u.z+c y)*v.V)+
      (c u.z+c a)*v.V*((p.r₀+c y*p.r₁)*v.t)=
      (p.r₀+c u.z*p.r₁)*v.t*((p.r₀+c a*p.r₁)*v.t*w.P y+(c a+c y)*v.V)
  linear_combination (p.r₀*c u.z+p.r₁*c a*c y)*v.V*v.t*CharTwo.two_eq_zero (R:=K[X])

theorem shift_exists47 (hq:q=1∨q=2) {y b:K} (hy:y∈u.V) (hb:b∈u.V)
    (e:u.tag47 y=u.tag47 b) (ne:y≠b) (a:K):
    ∃A:K[X],u.shift47 a y=u.denom y*A:=by
  obtain ⟨td,_⟩:=u.collision_cap47 hq hy hb e ne
  have t:∀r:K[X],IsCoprime v.t r:=by
    obtain ⟨l,h⟩:=isUnit_iff_exists_inv.mp ((unit47 v.tn).mpr td)
    exact fun r=>⟨l,0,by rw [zero_mul,add_zero,mul_comm,h]⟩
  have cop:IsCoprime (u.denom y) (u.denom b):=
    ((p.pair_r hq ne).mul_left (t _)).mul_right (t _).symm
  have z:=u.shift_cross47 a y b
  rw [u.collision_det47 hy hb e,mul_zero] at z
  apply cop.dvd_of_dvd_mul_right
  rw [(eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)]
  exact dvd_mul_left _ _

end
end Equiv
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}

namespace Layer47
variable {T:Type*} [DecidableEq T] (tag:K→ T) (U:Finset K)
def group (a:T):=U.filter (fun y=>tag y=a)
def hits (m:ℕ):=(U.image tag).filter (fun a=>m≤(group tag U a).card)
def keep (m:ℕ):=(hits tag U m).biUnion (group tag U)

theorem select (m:ℕ) (tilt:K→ℕ):
    ∃W⊆U,Set.InjOn tag W∧W.card=(hits tag U m).card ∧
      ∀y∈W,m≤(group tag U (tag y)).card ∧ ∀b∈group tag U (tag y),tilt y≤ tilt b:=by
  let L:=hits tag U m
  have pick (a:T) (h:a∈L):
      ∃y∈group tag U a,∀b∈group tag U a,tilt y≤ tilt b:=by
    obtain ⟨y,hy,e⟩:=Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact Finset.exists_min_image _ _ ⟨y,Finset.mem_filter.mpr ⟨hy,e⟩⟩
  choose! rep hrep minrep using pick
  have eq (a:T) (h:a∈L):tag (rep a)=a:=(Finset.mem_filter.mp (hrep a h)).2
  refine ⟨L.image rep,?_,?_,?_,?_⟩
  · intro y h
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp (hrep a ha)).1

  · intro y hy z hz e
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hz
    rw [eq a ha,eq b hb] at e
    exact congrArg rep e
  · apply Finset.card_image_of_injOn
    intro a ha b hb e
    rw [←eq a ha,e,eq b hb]
  · intro y h
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
    rw [eq a ha]
    exact ⟨(Finset.mem_filter.mp ha).2,minrep a ha⟩

theorem keep_spec (m:ℕ):
    keep tag U m⊆U∧(keep tag U m).image tag ⊆ hits tag U m ∧
    (keep tag U m).card=∑a∈hits tag U m,(group tag U a).card:=by
  refine ⟨?_,?_,Finset.card_biUnion ?_⟩
  · intro y h
    obtain ⟨a,_,hh⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hh).1
  · intro a h
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨b,hb,m⟩:=Finset.mem_biUnion.mp hy
    rw [(Finset.mem_filter.mp m).2]
    exact hb
  · intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro y h1 h2
    exact ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

theorem sizes:
    ∑a∈U.image tag,(group tag U a).card=U.card:=by
  simpa [group] using Finset.sum_fiberwise_of_maps_to
    (s:=U) (t:=U.image tag) (g:=tag) (fun y hy=>Finset.mem_image_of_mem tag hy) (fun _=>1:K→ℕ)
end Layer47

end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
