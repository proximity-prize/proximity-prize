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
private lemma nz (f:K[X])(h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
lemma TerminalData.fourth_error_orders (data:TerminalData A B r)(z:L):
  let d:=ord z (ext (A.terminalD B));let g:=ord z (ext (planeMap (A.secondG B)));let v:=ord z (ext (A.terminalV B));let sc:=ord z (ext data.S);let a:=ord z (ext (planeMap (D.gj 2)));let zd:=ord z (ext (planeMap B.den));let yd:=ord z (ext (planeMap A.layer.den));let y:=ord z (ext (A.terminalY B));let f:=ord z (ext B.next)
  ord z (ext data.fourthErrA)=zd+a+2*(g-3*d)+2*sc-v /\
   ord z (ext data.fourthErrB)=g-d+sc+y+yd+f+v:=by
 let c:=ext (A.terminalD B);let k:=ext (A.terminalV B);let j:=ext data.S;let p:=ext (A.terminalY B);let e:=ext (planeMap (A.secondG B));let Z₀:=ext (A.terminalZ B);let m:=ext (planeMap B.den);let n:=ext (planeMap A.layer.den);let o:=ext B.next;let γ:=ext (planeMap (C A.gamma));let a:=ext (planeMap (D.gj 2));have b (u:E) (un:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr un;have h:c≠0:=b _ data.den_ne;have vn:k≠0:=b _ data.terminalV_ne;have i:j≠0:=b _ data.S_ne;have yn:p≠0:=b _ (A.ulL B);have l:e≠0:=b _ (nz _ data.secondG_ne);have q:Z₀≠0:=b _ data.terminalZ_ne;have x:m≠0:=b _ (nz _ B.den_ne);have t:n≠0:=b _ (nz _ A.layer.den_ne);have fn:o≠0:=b _ B.next_ne;have γn:γ≠0:=b _ (nz _ (C_ne_zero.mpr A.gamma_ne));have an:a≠0:=b _ (nz _ D.ucc);have γ0:ord z γ=0:=uiZ z _;have ab:Z₀=e/c^3:=by simp only[Z₀,e,c,terminalZ,map_div₀,map_pow]
 have ad:ord z Z₀=ord z e-3*ord z c:=by
  rw[ab,ord_div z l (pow_ne_zero 3 h),ord_pow z h]<;>rfl
 have ae:ext data.fourthErrA=m*(γ^2*a)*Z₀^2*j^2/k:=by
  simp only[TerminalData.fourthErrA,m,γ,a,Z₀,j,k,map_mul,map_pow,map_div₀]
 have ac:ext data.fourthErrB=(e/c)*j*p*n*o*k:=by
  simp only[TerminalData.fourthErrB,e,c,j,p,n,o,k,map_mul,map_div₀]
 change ord z (ext data.fourthErrA)=ord z m+ord z a+
   2*(ord z e-3*ord z c)+2*ord z j-ord z k /\
  ord z (ext data.fourthErrB)=ord z e-ord z c+ord z j+ord z p+
   ord z n+ord z o+ord z k
 constructor
 .let s:=m*(γ^2*a)
  have w:s≠0:=mul_ne_zero x (mul_ne_zero (pow_ne_zero 2 γn) an)
  have aa:ord z s=ord z m+ord z a:=by
   unfold s
   rw[ord_mul z x (mul_ne_zero (pow_ne_zero 2 γn) an),
    ord_mul z (pow_ne_zero 2 γn) an,ord_pow z γn,γ0,mul_zero,zero_add]
  rw[ae,ord_div z (mul_ne_zero (mul_ne_zero w (pow_ne_zero 2 q)) (pow_ne_zero 2 i)) vn,
   ord_mul z (mul_ne_zero w (pow_ne_zero 2 q)) (pow_ne_zero 2 i),
   ord_mul z w (pow_ne_zero 2 q),ord_pow z q,ord_pow z i,ad,aa]
  push_cast
  ring
 .rw[ac,ord_mul z (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
   (div_ne_zero l h) i) yn) t) fn) vn,
   ord_mul z (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero l h) i) yn) t) fn,
   ord_mul z (mul_ne_zero (mul_ne_zero (div_ne_zero l h) i) yn) t,
   ord_mul z (mul_ne_zero (div_ne_zero l h) i) yn,
   ord_mul z (div_ne_zero l h) i,ord_div z l h]
