import ProximityPrize.SubmissionBinaryLower.BlendStamp60
import ProximityPrize.SubmissionBinaryLower.FlexDisc60
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertContradiction51
set_option linter.all false


set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
open Graph47 B6430Wall1R B6407Table4Common.KerD45Syzygy
attribute [local irreducible] Ndom
variable {s:KerD45Syzygy D} (f:Twin s)
include f in
theorem outlay60 (r t:K[X]) (cap:∀i,D.k i≤3):
  (∑v∈Graph47.strip44 D r t,capAt60 D v)+56*D.n0+44*D.n1+264*D.n3 ≤
    56*2097152+40*D.n3+24*∑i∈nativeHighSites D,
      (f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=by
 let M:=Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset
 have e:Graph47.strip44 D r t⊆M:=Finset.filter_subset _ _
 apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
   (Finset.sum_le_sum_of_subset e) _) _) _).trans
 rw[split_fin M Finset.subset_union_left]
 have p0 (v:L) (hv:v∈away M):capAt60 D v=0:=by
  have no:¬∃i:I,x i=v:=by
   rintro ⟨i,rfl⟩
   exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  unfold capAt60 Function.extend
  rw[dif_neg no]
 rw[Finset.sum_eq_zero p0,add_zero]
 let q (i:I):=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)
 have p (i:I):capAt60 D (x i)+56*zero D i+44*one D i+264*three D i≤
    56+40*three D i+24*(if 2≤D.k i then q i else 0):=by
  rw[capAt60,x_inj.extend_apply]
  by_cases h3:3≤D.k i
  ·have hq:11≤q i:=f.paid51 i 11
    ((pow_dvd_pow_of_dvd (loc_factor i (AbForce48.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,h3⟩)) _).trans (AbForce48.peaks_both f))
   have:=cap i
   unfold unitCap60 zero one three flag
   split_ifs<;>omega
  by_cases hi:2≤D.k i
  ·by_cases m:markFour51 D i
   ·have hq:1≤q i:=by
     refine f.paid51 i 1 ?_
     rw[pow_one]
     by_cases os:i∈off s
     ·exact dvd_mul_of_dvd_left ((loc_factor _ _ os).trans (Twin.Cool.Link.Root.Route51.off_dvd f)) _
     have inc:i∈baseFour51 s:=Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by
      by_contra nf
      exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,nf⟩),hi⟩,by omega,m⟩
     exact (loc_factor _ _ inc).trans f.baseFour51_dvd
    unfold unitCap60 zero one three flag
    split_ifs<;>omega
   unfold unitCap60 zero one three flag
   split_ifs<;>omega
  unfold unitCap60 zero one three flag
  split_ifs<;>omega
 have c:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>p i
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,
    Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at c
 rw[nativeHighSites,Finset.sum_filter]
 exact c
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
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
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {T r U:K[X]} {ix:ℕ}
theorem roofCost60
  (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^3∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix):
  (∑v∈Graph47.strip44 D r T,capAt60 D v)+56*D.n0+44*D.n1+224*D.n3+
    24*(2097166+12*r.natDegree+3*U.natDegree+18*T.natDegree+18*ix+5*Tloss47 D T+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)≤56*2097152+24*(7*cost D+8*(D.n0+D.n1)):=by
  obtain ⟨m⟩:=clip_of f fc tp jet ct nodes rn un ur rt cp d
  have p:=m.pool ∅ (by simp)
  rw[Finset.sum_empty,zero_add] at p
  have b:=m.deg
  unfold earmark at b
  have u:=roof_raised51 f H M ct (c:=0) (by simp)
  have k:=outlay60 f r T cap
  omega
