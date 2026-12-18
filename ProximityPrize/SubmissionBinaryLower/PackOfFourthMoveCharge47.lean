import ProximityPrize.SubmissionBinaryLower.PackOfFourthTNormalize47
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
def MoveAt48 (db dt:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop:=
 (db=0∧dt=0)∨(dt=n.leading∧MoveRaw47 db kind n) ∨
  (db=0 ∧ ∃d B m:ℤ,dt=2*d∧TPoint47 d kind n B m)
def ChargeSupport47 (data:A.TerminalData B r) (cut pole:K[X]):Prop:=
 ∀ (x:L) (m:ℤ) (kind:TerminalSiteKind),TerminalSiteAt D x kind →
  TerminalPointRows kind (data.pointNumbers x m) →
  MoveAt48 (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) kind (data.pointNumbers x m)
theorem freeSupport48 (data:A.TerminalData B r):ChargeSupport47 data 1 1:=by
 intro x m kind _ _
 left
 rw [map_one,map_one,ord_one]
 exact ⟨rfl,rfl⟩
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
