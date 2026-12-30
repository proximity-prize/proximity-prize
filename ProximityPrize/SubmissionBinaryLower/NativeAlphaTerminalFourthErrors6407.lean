import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 40000
set_option maxRecDepth 5900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
local notation "ι" => algebraMap L[X] EL
local notation (priority := high) "X" => Polynomial.X
private theorem nz (f:K[X]) (h:f≠0):KT f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
namespace Ym
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
noncomputable def AHp (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):E:=
 KT (ACN (C A.eta) B.num B.den)
theorem ulL (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):
  A.AHp B≠0:=nz _ (uic (c:=C A.eta) B.coprime).ne_zero
noncomputable def AFC.fourthErrA (data:AFC A B r):E:=
 (KT B.den*((KT (C A.gamma))^2*KT (D.gj 2)))*
  (A.DED B)^2*data.S^2/(A.BAv B)
noncomputable def AFC.fourthErrB (data:AFC A B r):E:=
 (KT (A.WT B)/(A.AZE B))*data.S*A.AHp B*
  KT A.Ow.den*B.next*(A.BAv B)
theorem AFC.fourthErrA_ne (data:AFC A B r):data.fourthErrA≠0:=
 div_ne_zero (mul_ne_zero (mul_ne_zero
  (mul_ne_zero (nz _ B.ASI) (mul_ne_zero (pow_ne_zero _ (nz _ (C_ne_zero.mpr A.AoP))) (nz _ D.ucc)))
  (pow_ne_zero _ data.terminalZ_ne)) (pow_ne_zero _ data.S_ne)) data.terminalV_ne
theorem AFC.fourth_error_identity (data:AFC A B r):
  A.BAv B*data.S*A.AHp B+KT B.den*(A.AZE B*A.BAv B)^4=
   data.fourthErrA+data.fourthErrB:=by
 unfold AFC.fourthErrA AFC.fourthErrB AHp
 exact data.ADp
