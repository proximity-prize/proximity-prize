import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrors6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl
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
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(f:K[X])(h:f≠0):ji f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
namespace CQ
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma OR.fAh(data:OR A B r)(z:L):
  let d:=ord z (ext (A.aeo B))
  let g:=ord z (ext (ji (A.tA B)))
  let v:=ord z (ext (A.apl B))
  let Q:=ord z (ext data.S)
  let a:=ord z (ext (ji (D.gj 2)))
  let U:=ord z (ext (ji B.den))
  let T:=ord z (ext (ji A.lU.den))
  let y:=ord z (ext (A.Rq B))
  let f:=ord z (ext B.next)
  ord z (ext data.bcM)=U+a+2*(g-3*d)+2*Q-v /\
   ord z (ext data.bF2)=g-d+Q+y+T+f+v:=by
 let e:=ext (A.aeo B)
 let k:=ext (A.apl B)
 let j:=ext data.S
 let o:=ext (A.Rq B)
 let h:=ext (ji (A.tA B))
 let l:=ext (A.bcW B)
 let c:=ext (ji B.den)
 let m:=ext (ji A.lU.den)
 let n:=ext B.next
 let γ:=ext (ji (C A.gamma))
 let a:=ext (ji (D.gj 2))
 have b (u:E)(un:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr un
 have s:e≠0:=b _ data.abU
 have R:k≠0:=b _ data.aMX
 have t:j≠0:=b _ data.aL9
 have J:o≠0:=b _ (A.ulL B)
 have w:h≠0:=b _ (nz _ data.secondG_ne)
 have M:l≠0:=b _ data.bYG
 have I:c≠0:=b _ (nz _ B.abU)
 have G:m≠0:=b _ (nz _ A.lU.abU)
 have P:n≠0:=b _ B.next_ne
 have γn:γ≠0:=b _ (nz _ (C_ne_zero.mpr A.gamma_ne))
 have N:a≠0:=b _ (nz _ D.GV)
 have γ0:ord z γ=0:=uiZ z _
 have x:l=h/e^3:=by simp only[l,h,e,bcW,map_div₀,map_pow]
 have H:ord z l=ord z h-3*ord z e:=by
  rw[x,Xq z w (pow_ne_zero 3 s),tI z s]<;>rfl
 have left:ext data.bcM=c*(γ^2*a)*l^2*j^2/k:=by
  simp only[OR.bcM,c,γ,a,l,j,k,map_mul,map_pow,map_div₀]
 have right:ext data.bF2=(h/e)*j*o*m*n*k:=by
  simp only[OR.bF2,h,e,j,o,m,n,k,map_mul,map_div₀]
 change ord z (ext data.bcM)=ord z c+ord z a+
   2*(ord z h-3*ord z e)+2*ord z j-ord z k /\
  ord z (ext data.bF2)=ord z h-ord z e+ord z j+ord z o+
   ord z m+ord z n+ord z k
 constructor
 ·let p:=c*(γ^2*a)
  have O:p≠0:=mul_ne_zero I (mul_ne_zero (pow_ne_zero 2 γn) N)
  have q:ord z p=ord z c+ord z a:=by
   unfold p
   rw[sC z I (mul_ne_zero (pow_ne_zero 2 γn) N),
    sC z (pow_ne_zero 2 γn) N,tI z γn,γ0,mul_zero,zero_add]
  rw[left,Xq z (mul_ne_zero (mul_ne_zero O (pow_ne_zero 2 M)) (pow_ne_zero 2 t)) R,
   sC z (mul_ne_zero O (pow_ne_zero 2 M)) (pow_ne_zero 2 t),
   sC z O (pow_ne_zero 2 M),tI z M,tI z t,H,q]
  push_cast
  ring
 ·rw[right,sC z (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
   (div_ne_zero w s) t) J) G) P) R,
   sC z (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero w s) t) J) G) P,
   sC z (mul_ne_zero (mul_ne_zero (div_ne_zero w s) t) J) G,
   sC z (mul_ne_zero (div_ne_zero w s) t) J,
   sC z (div_ne_zero w s) t,Xq z w s]
