import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrors6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 45000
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
theorem AFC.fourth_error_orders (data:AFC A B r) (z:L):
  let d:=ord z (ext (A.AZE B))
  let g:=ord z (ext (KT (A.WT B)))
  let v:=ord z (ext (A.BAv B))
  let sc:=ord z (ext data.S)
  let a:=ord z (ext (KT (D.gj 2)))
  let zd:=ord z (ext (KT B.den))
  let yd:=ord z (ext (KT A.Ow.den))
  let y:=ord z (ext (A.AHp B))
  let f:=ord z (ext B.next)
  ord z (ext data.fourthErrA)=zd+a+2*(g-3*d)+2*sc-v/\
   ord z (ext data.fourthErrB)=g-d+sc+y+yd+f+v:=by
 let BSM:=ext (A.AZE B)
 let Egg:=ext (A.BAv B)
 let K3:=ext data.S
 let K7:=ext (A.AHp B)
 let K2:=ext (KT (A.WT B))
 let ABn:=ext (A.DED B)
 let K4:=ext (KT B.den)
 let K5:=ext (KT A.Ow.den)
 let K6:=ext B.next
 let γ:=ext (KT (C A.gamma))
 let a:=ext (KT (D.gj 2))
 have lift (u:E) (un:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr un
 have dn:BSM≠0:=lift _ data.ASI
 have vn:Egg≠0:=lift _ data.terminalV_ne
 have sn:K3≠0:=lift _ data.S_ne
 have yn:K7≠0:=lift _ (A.ulL B)
 have gn:K2≠0:=lift _ (nz _ data.Ba0)
 have zn:ABn≠0:=lift _ data.terminalZ_ne
 have K8:K4≠0:=lift _ (nz _ B.ASI)
 have ydn:K5≠0:=lift _ (nz _ A.Ow.ASI)
 have fn:K6≠0:=lift _ B.next_ne
 have γn:γ≠0:=lift _ (nz _ (C_ne_zero.mpr A.AoP))
 have an:a≠0:=lift _ (nz _ D.ucc)
 have γ0:ord z γ=0:=uiZ z _
 have ratio:ABn=K2/BSM^3:=by simp only[ABn,K2,BSM,DED,map_div₀,map_pow]
 have Kj:ord z ABn=ord z K2-3*ord z BSM:=by
  rw[ratio,AOi z gn (pow_ne_zero 3 dn),Vj z dn]<;>rfl
 have left:ext data.fourthErrA=K4*(γ^2*a)*ABn^2*K3^2/Egg:=by
  simp only[AFC.fourthErrA,K4,γ,a,ABn,K3,Egg,map_mul,map_pow,map_div₀]
 have right:ext data.fourthErrB=(K2/BSM)*K3*K7*K5*K6*Egg:=by
  simp only[AFC.fourthErrB,K2,BSM,K3,K7,K5,K6,Egg,map_mul,map_div₀]
 change ord z (ext data.fourthErrA)=ord z K4+ord z a+
   2*(ord z K2-3*ord z BSM)+2*ord z K3-ord z Egg/\
  ord z (ext data.fourthErrB)=ord z K2-ord z BSM+ord z K3+ord z K7+
   ord z K5+ord z K6+ord z Egg
 constructor
 .let part:=K4*(γ^2*a)
  have pn:part≠0:=mul_ne_zero K8 (mul_ne_zero (pow_ne_zero 2 γn) an)
  have K9:ord z part=ord z K4+ord z a:=by
   unfold part
   rw[Tp z K8 (mul_ne_zero (pow_ne_zero 2 γn) an),
    Tp z (pow_ne_zero 2 γn) an,Vj z γn,γ0,mul_zero,zero_add]
  rw[left,AOi z (mul_ne_zero (mul_ne_zero pn (pow_ne_zero 2 zn)) (pow_ne_zero 2 sn)) vn,
   Tp z (mul_ne_zero pn (pow_ne_zero 2 zn)) (pow_ne_zero 2 sn),
   Tp z pn (pow_ne_zero 2 zn),Vj z zn,Vj z sn,Kj,K9]
  push_cast
  ring
 .rw[right,Tp z (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
   (div_ne_zero gn dn) sn) yn) ydn) fn) vn,
   Tp z (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero gn dn) sn) yn) ydn) fn,
   Tp z (mul_ne_zero (mul_ne_zero (div_ne_zero gn dn) sn) yn) ydn,
   Tp z (mul_ne_zero (div_ne_zero gn dn) sn) yn,
   Tp z (div_ne_zero gn dn) sn,AOi z gn dn]
