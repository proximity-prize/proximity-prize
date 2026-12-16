import ProximityPrize.SubmissionBinaryLower.FourthABPrice49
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

open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6430StrongFourthGates.Motion48 (Pressure)

theorem aledger49 (unpaid:AbInput47 s) (tp:TInput47 D t)
    (r U:K[X]) (i:ℕ)
    (cap:12*(r.natDegree:ℤ)+3*U.natDegree+16*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
      max 0 (4*(Tloss47 D t:ℤ)-2*t.natDegree) ≤ 7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)) :
    D.n0+D.n1+D.n3≤11400 ∧ Ledger48 D t r.natDegree U.natDegree i r U :=by
  have tag:=unpaid.tag_cap
  obtain ⟨_,_,_,high,short,_,_⟩:=unpaid
  have en:=err_le D
  rw [err_eq] at en
  have lo:=D.hWF_lo
  have jn:=Tloss47_n D t
  have jt:=Tloss47_t D tp.tn
  have sl:HeightSlack47 D i≤ i:=min_le_left _ _
  unfold cost at high short cap
  rw [show wY=1048575 from rfl] at high short lo cap
  have hi:2097163+11*(D.n3:ℤ)≤7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear * - high lo; lia
  have sh:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+D.n1)≤301115000+1195*(D.n3:ℤ):=by clear * - short lo; lia
  have cp:12*(r.natDegree:ℤ)+3*U.natDegree+16*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
      max 0 (4*(Tloss47 D t:ℤ)-2*t.natDegree) ≤ 7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - cap lo; lia
  obtain ⟨ct,rm,toll,eff⟩:=limits49 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
    hi sh cp
  refine ⟨by clear * - ct;lia,by clear * - ct en tag;lia,
    by clear * - rm;lia,by clear * - rm;lia,by clear * - lo toll;lia,by clear * - lo eff en ct tag;lia,?_⟩
  intro l c lm win
  have g : (100000000*((D.W_F:ℤ)-5242874)+193080000*D.n0+130230000*D.n1+
      212460000*Tloss47 D t+124180000*t.natDegree+84298*(4200*l)≤
      30112930000000+120220000*(D.n3:ℤ) ∧ (r.natDegree≤36 ∨ c=r.natDegree)) ∨
      (36≤ r.natDegree ∧ 100000000*((D.W_F:ℤ)-5242874)+193080000*D.n0+130230000*D.n1+
      212460000*Tloss47 D t+124180000*t.natDegree+84298*(4200*l+6640*r.natDegree-5312*c)≤
      30112930000000+120220000*(D.n3:ℤ)+5050000000+415600000*r.natDegree):=by
    unfold Pulse48 Pressure at win
    clear * - win lo
    lia
  have x:=price49 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t) (l:ℤ) (c:ℤ)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast sl) (Int.natCast_nonneg _) (by exact_mod_cast jn)
    (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm) (Int.natCast_nonneg _)
    hi sh cp (by clear * - g;lia)
  unfold Graph47.Ledger.shade49
  clear * - x
  lia

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
