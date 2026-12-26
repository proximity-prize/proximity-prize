/- Private Binary 64.70 development; Apache-2.0. Generic lemmas adapted from Proximity Prize Contributors (public #913 commit 4456876687b36f168dbb89ba3944d5de01f152f1), earlier #910 sources, and private 64.69 work. Preserves upstream attribution. -/
import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleSpatial6470
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadSimple6470
open BinaryQuadGeneric6470 (global_cost local_cost)
open BinaryQuadGeneric6470 (qlb_le_exact)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open BinaryQuadModel6470 (Model)
open BinaryQuadMultipliers6470 (mult mult_le)
open B6407HybridP64 (BadOn6407)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def loss (p:Plan):ℕ:=
 varsKerDExact wY p.W p.s*(p.W/(wY-1))+N*rankKerD (p.m+(p.knee-1)*p.d) (p.s-2)*(197+p.s+2*(p.m+(p.knee-1)*p.d))
def degree (p:Plan):ℕ:=(2*p.W+p.s*(p.WFhi-2*(wY-1)))/wY
def height (p:Plan):ℕ:=2*p.T+p.s*197
structure Valid (p:Plan):Prop where
 span:p.lo< p.hi
 dcap:p.d≤p.m
 knee:2≤p.knee∧p.knee≤p.m
 ord:2≤p.s
 scale:0< p.scale
 positive:0< p.delta
 upper:p.hi*wY≤ p.WFhi
 space:p.WFhi≤ p.W
 globalCap:p.W/(wY-1)+197≤ p.T
 localCap:p.s+2*(p.m+(p.knee-1)*p.d)+197≤ p.T
 cost:(loss p:ℚ)≤ p.delta*N*(p.m*p.m:ℕ)*p.T
 load:p.W+p.d*(p.WFhi-(wY-1))<(2*p.m+(2*p.knee-3)*p.d)*A
 points:pts p=true
 corners:Corners p
def Covers (lo hi:ℚ):Prop:=∀c:ℚ,lo≤c→c≤hi→∃p:Plan,Valid p∧degree p≤210∧height p≤105726150∧p.lo≤c∧c≤p.hi
theorem leaf (p:Plan) (valid:Valid p) (cap:degree p≤210∧height p≤105726150):Covers p.lo p.hi:=
 fun _ l u=>⟨p,valid,cap.1,cap.2,l,u⟩
theorem join {a b c:ℚ} (l:Covers a b) (r:Covers b c):Covers a c:=by
 intro x hx hy
 rcases le_total x b with h | h
 ·exact l x hx h
 ·exact r x h hy
end ProximityPrize.SubmissionBinaryLower.BinaryQuadSimple6470
