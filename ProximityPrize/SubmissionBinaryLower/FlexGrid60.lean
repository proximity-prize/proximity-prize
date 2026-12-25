import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertContradiction51
import ProximityPrize.SubmissionBinaryLower.FlexLowSingle60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1050000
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
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R Projective47
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open AbForce48
variable {s:KerD45Syzygy D} {r U:K[X]}
namespace Clip
variable {f:Twin s} (m:Clip f T r U)
section
theorem lowMarkerPay60 (rn:r≠0) (i:I) (hx:¬token D (some (point i))=1)
  (cl:T.eval (BinaryIRSProfile.domain i)≠0) (mark:markFour51 D i):
  (if (X-C (BinaryIRSProfile.domain i))^3∣D.gj 1 then 4 else 1)≤4*ordK(point i,r)+ordK(point i,m.q):=by
  have dn:zmap (point i) T≠0:=by
   rw[zapply,point,eval_map_apply]
   exact (_root_.map_ne_zero_iff ι (ι).injective).mpr cl
  by_cases xr:zmap (point i) r=0
  ·have hr:μ r≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr rn
   have p:0<ordK(point i,r):=(rootMultiplicity_pos hr).mpr xr
   split<;>omega
  rw[←m.ord_eq _ (m.support _ xr dn)]
  have d0:(delta s).derivative=0:=by rw[←f.dd,derivative_square]
  let j:=if (X-C (BinaryIRSProfile.domain i))^3∣D.gj 1 then 4 else 1
  have w:(X-C (BinaryIRSProfile.domain i))^j∣OpSite s f.κ:=by
   unfold j
   split
   ·rename_i mid
    exact (pow_dvd_pow _ (by decide:4≤4)).trans (Twin.m4LowOp
     (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
      _ (D.y i) f.mh d0 (locator_root i) (dvd_mul_of_dvd_left mid _) ((pow_dvd_pow _ (by decide:3≤4)).trans mark.2))
   rw[pow_one]
   exact Twin.m4Base54 (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
    _ (D.y i) f.mh d0 (locator_root i) mark.1 mark.2
  have n:zmap (point i) (loc (highPlaneSites s))≠0:=miss_loc (A:=highPlaneSites s) hx
   (fun j p=>(Finset.mem_filter.mp p).2)
  have cp:IsCoprime (X-C (point i)) (μ (loc (highPlaneSites s))):=anchor_ne' _ n
  have e:(X-C (point i))^j∣μ (OpSite s f.κ):=by
   simpa only [map_pow,map_sub,coe_mapRingHom,map_X,map_C,point] using map_dvd μ w
  rw[f.oe,map_mul,map_pow] at e
  have nz:μ (f.E*f.C0^2)≠0:=
    (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr
     (mul_ne_zero f.en (pow_ne_zero _ f.cn))
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply (le_rootMultiplicity_iff nz).mpr
  rw[map_mul]
  exact dvd_mul_of_dvd_left ((cp.pow_left.pow_right).dvd_of_dvd_mul_left e) _
end
end Clip
namespace Survey
variable {b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
theorem markGrid60:
  (∑x∈(places t.W).filter (fun x=>token D x=1),t.excess60 x)=
  ∑i∈nativeHighSites D,t.excess60 (some (point i)):=by
  rw[Finset.sum_filter,Field44.on_grid t.inc _ (by simp[token])
   (fun x n=>by simp[token,off_marks D n]),←Finset.sum_filter]
  have e:Finset.univ.filter (fun i:I=>token D (some (point i))=1)=nativeHighSites D:=by
   ext i
   simp only[token,marks_eq,badge,nativeHighSites,Finset.mem_filter]
   split_ifs<;>simp[*]
  rw[e]
include NL in
theorem markedSum60 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0) (f:Twin s):
  (∑x∈(places t.W).filter (fun x=>token D x=1),t.excess60 x)≤
  tag60 t.tier.e*((tags47 D).card:ℝ)+Twin.unit60 t.tier.e*(((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   -11*D.n3)+37*D.n3:=by
  rw[t.markGrid60]
  have b:=Finset.sum_le_sum (s:=nativeHighSites D) fun i hi=>t.singleNet60 NL clear f i (Finset.mem_filter.mp hi).2
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,high_mass,←Nat.cast_sum] at b
  have p:=hit_mass (nativeHighSites D) (tags47 D)
  exact b.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p (tag60nn t.tier.high)) le_rfl) le_rfl)
