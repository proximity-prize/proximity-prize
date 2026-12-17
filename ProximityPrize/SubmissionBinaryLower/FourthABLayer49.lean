import ProximityPrize.SubmissionBinaryLower.DarbouxMotionNode51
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s:KerD45Syzygy D} {t:K[X]}

open B6407Prefix.Sphere47
private theorem layer_cost (unpaid:AbInput47 s):
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+7000000*((D.n0:ℤ)+D.n1+D.n3)+8451200000*320+
    1850000000*(D.n0:ℤ)≤2770000000000+200000000*(Graph47.thinCount6451 D 1:ℤ):=by
  obtain ⟨f,fc,_⟩:=unpaid
  have div:loc (middle6451 D)∣f.E:=by
    rw [←pow_one (loc _)]
    apply loc_dvd_pow
    intro i hi
    rw [pow_one]
    exact dvd_iff_isRoot.mpr (middle_root6451 f fc i (Finset.mem_filter.mp hi).2.2)
  have deg:=natDegree_le_of_dvd div f.en
  rw [loc_deg] at deg
  have split:=Graph47.thin_split6451 D 1
  have tl:=Tloss47_t D (t:=1) one_ne_zero
  rw [natDegree_one] at tl
  have covered:D.n1≤ Graph47.thinCount6451 D 1+f.E.natDegree:=by
    unfold middle6451 at deg
    omega
  have high:=f.cap.high
  have sy:=f.cap.syz
  have raw:=f.cap.raw
  rw [loc_deg,low_card] at sy raw
  have low:=D.hWF_lo
  unfold cost at sy raw
  unfold wY at low sy raw
  omega

theorem scarce6451 (unpaid:AbInput47 s) (l:ℕ) (hl:3*l≤ D.n0):
    LayerBudget47 D 7 (l+320) (3*l):=by
  have h:=layer_cost unpaid
  have size:=unpaid.narrow.2.1
  unfold LayerBudget47
  rw [show LayerCap47 7=427 by decide]
  omega

theorem many6451 (unpaid:AbInput47 s) (l:ℕ) (hl:4*l≤ D.n0):
    LayerBudget47 D 12 (l+320) (4*l):=by
  have h:=layer_cost unpaid
  unfold LayerBudget47
  rw [show LayerCap47 12=277 by decide]
  omega

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
