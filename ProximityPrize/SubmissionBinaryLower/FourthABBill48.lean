import ProximityPrize.SubmissionBinaryLower.FourthTagPrice48
import ProximityPrize.SubmissionBinaryLower.FourthABLedger48
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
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
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s : KerD45Syzygy D} {t:K[X]}

open B6407Prefix.Sphere47
theorem evaluate (unpaid:AbInput47 s) (tp:TInput47 D t)
    (b u i:ℕ)
    (cap:12*(b:ℤ)+3*u+16*t.natDegree+14*i+2*HeightSlack47 D i+11*D.n3+
      max 0 (4*(Tloss47 D t:ℤ)-2*t.natDegree) ≤ 7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)) :
    t.natDegree+i≤9000 ∧ 3*(b+t.natDegree+i)+2*(80+D.n0+Tloss47 D t)≤ min 20000 (12000+2*(D.n0+D.n1)) ∧
    ∀c:ℕ,Graph47.Ledger.color D t b t.natDegree u i (80+D.n0+Tloss47 D t) c 501 := by
  obtain ⟨_,l,_,_⟩:=unpaid.narrow
  have price := unpaid.tag_cap
  obtain ⟨_,_,_,high,short,_,small⟩:=unpaid
  have en := err_le D
  rw [err_eq] at en
  have lo := D.hWF_lo
  have jn:=Tloss47_n D t
  have jt:=Tloss47_t D tp.tn
  unfold cost at high short cap
  rw [show wY=1048575 from rfl] at high short lo cap
  refine ⟨by lia,by lia,?_⟩
  intro c
  have b1:=ab_tag_price48 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (B6407H16Total.nativeExceptional D)
    b t.natDegree u i (HeightSlack47 D i) (80+(D.n0:ℤ)+Tloss47 D t) (Tloss47 D t)
    (by lia) (by lia) (by lia) (by lia)
    (by lia) (by lia) (by lia) (by lia) (by lia)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
  unfold Graph47.Ledger.color
  push_cast
  linarith only [b1,Int.natCast_nonneg c]

private theorem half_cost (t n m v e l:ℤ) (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (pe:e+50*n≤35600) (big:2097163+11*v≤7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤300469000+1195*v) (h:2*l≤ n) :
    325223020740072-1085524375*t-3104700318*n-1065256734*m+
      1302626789*v+7000000*(e+n+m+v)+8451200000*(l+80)≤2250000000000 := by
  linarith

theorem half (unpaid:AbInput47 s) (l:ℕ) (hl:2*l≤ D.n0) : LayerBudget47 D 12 (l+80) := by
  have price := unpaid.tag_cap
  obtain ⟨_,_,_,high,short,_,small⟩:=unpaid
  have en:=err_le D
  rw [err_eq] at en
  have lo:=D.hWF_lo
  unfold cost at high short
  norm_num [wY] at high short lo
  unfold LayerBudget47
  rw [show LayerCap47 12=225 by decide]
  push_cast
  exact half_cost _ _ _ _ _ _ (by lia) (by lia) (by lia) (by lia)
    (by lia) (by lia) (by lia)

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
