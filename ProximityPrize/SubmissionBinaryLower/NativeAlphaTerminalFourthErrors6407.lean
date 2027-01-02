import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl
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
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(f:K[X])(h:f≠0):ji f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
namespace CQ
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
noncomputable def Rq (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):E:=
 ji (Kr (C A.eta) B.num B.den)
lemma ulL(A:CQ s p q R T)
 (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):
 A.Rq B≠0:=nz _ (uic (c:=C A.eta) B.coprime).ne_zero
noncomputable def OR.bcM (data:OR A B r):E:=
 (ji B.den*((ji (C A.gamma))^2*ji (D.gj 2)))*
  (A.bcW B)^2*data.S^2/(A.apl B)
noncomputable def OR.bF2 (data:OR A B r):E:=
 (ji (A.tA B)/(A.aeo B))*data.S*A.Rq B*
  ji A.lU.den*B.next*(A.apl B)
lemma OR.fGe(data:OR A B r):data.bcM≠0:=
 div_ne_zero (mul_ne_zero (mul_ne_zero
  (mul_ne_zero (nz _ B.abU) (mul_ne_zero (pow_ne_zero _ (nz _ (C_ne_zero.mpr A.gamma_ne))) (nz _ D.GV)))
  (pow_ne_zero _ data.bYG)) (pow_ne_zero _ data.aL9)) data.aMX
lemma OR.fz9(data:OR A B r):
  A.apl B*data.S*A.Rq B+ji B.den*(A.aeo B*A.apl B)^4=
   data.bcM+data.bF2:=by
 unfold OR.bcM OR.bF2 Rq
 exact data.OU
