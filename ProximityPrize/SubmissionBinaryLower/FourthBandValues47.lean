import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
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
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

theorem band_values47 (k den mid e g p d c l h r x w a t:ℕ)
    (pick:k≤315780∧250364≤ den∧l≤20790∧5*k≤1048577+2*den)
    (hl:h+l=2097152) (ad:e+p+l≤ k) (bd:g+d≤ k) (cd:c+l≤4194300+k)
    (ps:den+p+l≤ k) (wide:den+e+p+l≤ k+t) (wide2:den+g+d≤ k+t)
    (ub:t≤ e) (md:mid+e+p+l≤ k+g+d) (rd:r+h+d≤ c+p∨r=0)
    (xd:x≤2*p+d) (aa:a+h≤ max (2*g+2*p+c) (e+p+2*r)∨a=0)
    (ww:w+3*h+3*p≤ max (max (6*g+2*x+c) (e+p+2*a)) (h+4*g+d+x+a)):
    2*e+l+2*x+2*w+max (2*g+x+c) (h+d+a)<3*h+3*p∧e+x+l+w<2*t:=by
  obtain ⟨hk,hd,ll,fee⟩:=pick
  lia

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
