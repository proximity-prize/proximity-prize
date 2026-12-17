import ProximityPrize.SubmissionBinaryLower.Sphere51Pole
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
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

def TMove51 (db dt d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop:=
  (db=0∧dt=0∧d=0)∨(dt=n.leading∧d=0∧MoveRaw47 db kind n) ∨
    (db=0 ∧ dt=2*d ∧ ∃B m:ℤ,TPoint47 d kind n B m)

theorem TMove51.old {db dt d:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (a:TMove51 db dt d kind n):MoveAt48 db dt kind n:=by
  rcases a with ⟨h,j,_⟩|⟨h,_,j⟩|⟨h,j,B,m,q⟩
  · exact .inl ⟨h,j⟩
  · exact .inr (.inl ⟨h,j⟩)
  · exact .inr (.inr ⟨h,d,B,m,j,q⟩)

theorem TMove51.charge {db dt d:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (a:TMove51 db dt d kind n) (pr:TerminalPointRows kind n):MoveCharge51 db dt d kind n:=by
  rcases a with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,q⟩|⟨rfl,rfl,B,m,q⟩
  · exact MoveCharge51.free pr
  · exact q.charge51 pr
  · exact q.price51 pr

def TSupport51 (data:A.TerminalData B r) (cut pole T₀:K[X]):Prop:=
  ∀ (x:L) (m:ℤ) (kind:TerminalSiteKind),TerminalSiteAt D x kind →
    TerminalPointRows kind (data.pointNumbers x m) →
    TMove51 (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) (ord x (ext (planeMap T₀)))
      kind (data.pointNumbers x m)

theorem TSupport51.old {data:A.TerminalData B r} {cut pole T₀:K[X]}
    (h:TSupport51 data cut pole T₀):ChargeSupport47 data cut pole:=
  fun x m kind site pr => (h x m kind site pr).old

end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
