import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" h:max g:max i:max u:max => (by clear * - h g i u;omega)
local notation:max "Q2" h:max g:max i:max => (by clear * - h g i;omega)
local notation:max "Q3" h:max g:max => (by clear * - h g;omega)
set_option Elab.async false
set_option linter.all false
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def XJ:=0x1d2e0a74179429b24010a685064428029510900a483a5c29005810a30502c49c428398010400
private def _h1:=0x127f0a7c359829e08420a74208429c08470a60319829637d40a5410902940d4d0a381434211c2830100
private def TP:=0x63302a10c800a80040029e020f0a7407b829c02140a602454109029406330a439c38143408502830100
private def _h3:=0x3264025011c011a0118051502060103
private def _h4:=0xa0000a943b302a906000a78123c29d046e0a70125029816890a54109029403b30a40179c28e050d05000a1812502830100
private def _h5:=0x3d540ab834002ad18e70a7849fc29a0cac0a602f202978a3a0a54636029418510a387835a01832b02830600
private def _h6:=0x31540ae258102b729810a780ec029d01f10a6dac4829529680a50a21c28e320d4b020a1005f02810a00
private def _h7:=0xd09cc6a82a908330a78421029d03dc0a7018cc29a04280a60212029408010a38283410a02830200
open ProximityPrize.SubmissionBinaryLower.ar2
namespace fLC
abbrev Wa:_F:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 2125 oH) (_m 2119 oJ)) (_m 2114 oD)) (_m 1311 oA)) (_m 1064 lT)) (_m 3474 oW)) (_m 25 oI)) (_m 1509 rM)) (_m 5 pR)) (_m 1060 pI))))
abbrev Wb:_F:=(_p (_s (_a (_s (_s (_m 2 oH) oA) (_m 4 rM)) (_m 3 oW)) oI))
abbrev Wd:_F:=(_p (_s (_a (_s (_a (_s oH oJ) oA) oH) oJ) oA))
abbrev We:_F:=(_p (_g (_s (_a (_s (_a (_s oH oJ) oA) oH) oJ) oA)))
abbrev Wf:_F:=(_p (_s (_a pR (_a (_s oH oJ) oA)) (_m 2 rX)))
abbrev Wg:_F:=(_p (_a (_s (_n 1) (_a (_s oH oJ) oA)) (_m 2 rX)))
abbrev Wh:_F:=(_p (_s (_a (_a (_s oH oJ) oA) oD) (_m 4 Dl)))
abbrev Wi:_F:=(_p (_a (_s (_s (_n 1) (_a (_s oH oJ) oA)) oD) (_m 4 Dl)))
abbrev Wj:_F:=(_p (_s (_a (_a (_s oH oJ) oA) oD) (_m 2 tR)))
abbrev Wk:_F:=(_p (_a (_s (_s (_n 1) (_a (_s oH oJ) oA)) oD) (_m 2 tR)))
abbrev Wc:_F:=(_p (_s (_a (_a pI (_m 2 (_a (_s oH oJ) oA))) (_m 2 oD)) (_m 4 tR)))
end fLC
open fLC
section ProofsMid72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
local notation "jK" => (algebraMap K L)
structure Mid72 (i k r e w g a y:ℤ):Prop where
 raw:0<=y+i
 odd:0<g->3<=r->e=1->a<=1->(i=0\/a=1)->2<=y
 third:0<g->3<=r->e=1->a=0->i=0->3<=y
 even:e=0->i=0->a=2->2<=y
 zero:k=0->r=1->g=0->w=0->i=0->2<=y
private lemma l21{a:oY}{n:TerminalPointNumbers}
 (p:aaH a n):
 Mid72 a.qW n.determinantRoot (2*n.terminalDenominator+n.finalSource)
   n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading n.middle:=by
 have f:=p.first_factor
 have e:=p.second_factor
 have M:=p.first_source_simple
 have D:=p.middle_lower
 have J:=p.uiX
 have A:a.qW<=1:=by cases a<;>decide
 have x:=p.cross_polynomial_nonneg
 have I:2*n.terminalDenominator+n.finalSource=n.firstCoefficient+2*n.crossPolynomial:=by
  have q:=p.D_eq
  omega
 have b (c:0<n.secondNumerator)(d:n.finalSource=1)
     (hc:0<n.crossPolynomial):n.initialSource=1:=by
  have j:a.isNode=1:=by
   have k:a.isNode=0\/a.isNode=1:=by cases a<;>decide
   exact k.resolve_left (fun t=>by have:=p.exteriorY1 t c;omega)
  have z:=p.coprime_second
  have h:=p.cross_upper_first
  have G:=p.first_denominator_nonneg
  have s:0<n.firstNumerator:=by omega
  rw[p.originY j,if_pos s]
 constructor
 ·omega
 ·intro c o d m r
  by_cases l:0<n.crossPolynomial
  ·have:=b c d l;omega
  omega
 ·intro c o d m g
  by_cases l:0<n.crossPolynomial
  ·have:=b c d l;omega
  omega
 ·intro d g m;omega
 ·intro B o c C g
  have y:=p.first_numerator_nonneg
  have u:=p.amv
  have w:=p.w_eq
  have H:=p.root_triangle
  have v:=p.polar_eq
  omega
lemma bNa(data:A.OR B r)(a:aeF A r)(x:L)
  :Mid72 (Fb D x) (ord x (ext A.adO))
   (2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))) (ord x (ext (A.Rq B)))
   (ord x (ext (ji (A.tA B)))-ord x (ext R))
   (ord x (ext (ji (A.tA B)))) (ord x (ext (ji (D.gj 2))))
   (ord x (ext (ji (D.gj 1)))-ord x (ext (ji jF))):=by
 obtain⟨kind,h⟩:=ujT D a.cap x
 obtain⟨m,p⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x h
 obtain⟨_,ai,av⟩:=h.aiF
 rw[ai]
 exact l21 p
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMid72
section ProofsTLocalF3std64
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ}{j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF3std64
section ProofsRatioVolume70
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y:ℤ}
lemma mji(ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4<=1)(V: -2*((e+u)%2)<=y)
 (ny:u=0->0<n->0<g->n-n%2<=D/\D-8<=y/\(g-2*e<=y\/2*D-g+2*e<=y))
 (no:0<g->i<=e)(ca:4*c<=a)(ck:2*c<=k+i)(cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i)(cv:c=0\/v=0):
  0<=2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨B,zz,ve,ht⟩
 have C:0<=i:=Q0 ii
 have T:0<=i-b:=Q0 bi
 have I:0<=b:=Q0 bn
 have M:0<=v:=Q0 vn
 have P:0<=1-e:=Q0 eu
 have h7:0<=r:=Q0 rn
 have h8:0<=k+i:=Q0 ki
 have Q:0<=2*k-w-4*v+3*i-b:=Q0 so
 have G:0<=r-e:=Q1 er rn en eu
 have m:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 er
 have o:0<=(k-r+w)-k+r-w/\0 <=-((k-r+w)-k+r-w):=Q0 ii
 have H:0<=D+(k-r+w)-2*((k-r+w)/2):=Q2 lo ord zd
 have p:0<=(k-r+w)-2*((k-r+w)/2)/\0<=1-(k-r+w)+2*((k-r+w)/2):=Q0 ii
 have q:0<=D+1:=Q0 lo
 have s:0<=(k-r+w)+e-4*((k-r+w+e)/4)/\0<=1-(k-r+w)-e+4*((k-r+w+e)/4):=Q2 tw ord zd
 have t:0<=(k-r+w)+e-2*((k-r+w+e)/2)/\0<=1-(k-r+w)-e+2*((k-r+w+e)/2):=Q0 ii
 have J:0<=y+2*(k-r+w)+2*e-4*((k-r+w+e)/2):=Q2 V ord zd
 have x:0<=y+2:=Q0 V
 have l:0<=g/\0 <=-(g):=Q0 g0
 have wa:0<=r+i-w:=Q0 wi
 have f:0 <=-v\/0<=r-2/\0 <=-w:=Q1 z3 vn iv ii
 by_contra! d
 have j:0 <=-1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y):=Q0 d
 exact Hc 20 (_B 7 (_B 3 (_B 1 (_L k) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L g) (_L e)) (_B 6 (_L i) (_L b)))) (_B 11 (_B 9 (_B 8 (_L v) (_L ((r-e)/2))) (_B 10 (_L D) (_L y))) (_B 13 (_B 12 (_L (0:ℤ)) (_L ((k-r+w)/2))) (_B 14 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4)))))) (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L Wa) (_L (_p oW))) (_B 3 (_L (_p (_s oW oI))) (_L (_p (_s oJ oD))))) (_B 6 (_B 5 (_L (_p (_s (_s oJ oD) (_m 2 qE)))) (_L (_p (_g (_s (_s oJ oD) (_m 2 qE)))))) (_B 7 (_L Wd) (_B 8 (_L We) (_L Wf))))) (_B 13 (_B 11 (_B 10 (_L (_p (_s (_a (_s oH oJ) oA) (_m 2 rX)))) (_L Wg)) (_B 12 (_L (_p (_a pR (_n 1)))) (_L (_p oI)))) (_B 15 (_B 14 (_L Wh) (_L Wi)) (_B 16 (_L Wj) (_B 17 (_L Wk) (_L Wc)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L (_p (_a pI (_n 2)))) (_L (_p rM))) (_B 21 (_L (_p lT)) (_L (_p (_g lT))))) (_B 24 (_B 23 (_L (_p (_s (_a oJ oW) oA))) (_L (jQ (_p (_g rM)) (Bp (_p (_s oJ (_n 2))) (_p (_g oA)))))) (_B 25 (_L (_p (_s (_n 1) oD))) (_B 26 (_L (_p oJ)) (_L (_p (_a oH oW))))))) (_B 31 (_B 29 (_B 28 (_L Wb) (_L _0)) (_B 30 (_L _0) (_L _0))) (_B 33 (_B 32 (_L _0) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0))))))) (_C 8 0 (_C 13 (-2) (_V 12 XJ) (_C 14 (-1) (_V 13 (kS XJ 289 0x17db814f2fb7 109 0x6424000f)) (_C 13 (-1) (_V 4 0x21f041e0110010d) (_C 14 0 (_E (_s (_s (_a (_s (_m 2 oH) oA) (_m 3 oW)) oI) (_m 4 rM)) 1 (_C 12 (-1) (_V 13 0x35920a88c6c029f0d6c0a6c6ae82980c780a5490042930c6c0a44348428c0f0b1ac90a285b9028372010300) (_J 23 (_E (_a oH oW) 0 (_V 13 0x1ac40a8c2888424029f0d620a6c285810a02952fa30a4c10902910d490a301420422828326010100) (_V 12 0x36382a30d21149c0a801864297051604280a54109029205270a38142c0c6c28326020100)) (_V 4 0x21c011801170105))) (_V 12 0xd670a841e702a00f160c780a548fb42930c6c0a48079c28e0d1c0a303c2c5b7c28372010300)) (_V 12 (iY (iY (iY XJ 198 0x55a87e383e4477e29819a64b9a568f) 108 0x6ff401d) 48 0x3d)))))) (_V 12 0x74e829c084d0a6c079c29801f10a582140295156a0a4c2120292081b0a30282c3a742844c010200)) 28 ⟨⟨⟨⟨⟨j,C⟩,⟨T,G⟩⟩,⟨⟨m.1,m.2⟩,⟨o.1,⟨o.2,H⟩⟩⟩⟩,⟨⟨⟨p.1,p.2⟩,⟨q,I⟩⟩,⟨⟨s.1,s.2⟩,⟨t.1,⟨t.2,J⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,M⟩,⟨l.1,l.2⟩⟩,⟨⟨wa,f⟩,⟨P,⟨h7,h8⟩⟩⟩⟩,⟨⟨⟨Q,iX⟩,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,⟨iX,iX⟩⟩⟩⟩⟩⟩ (by decide+kernel);rcases ht with ⟨gr,wr,fd,wf,wc⟩|⟨S,lg,vr,un,W,R⟩|⟨wm,wv,wp,va⟩
 have C:0<=i:=Q0 ii
 have I:0<=b:=Q0 bn
 have M:0<=v:=Q0 vn
 have P:0<=1-e:=Q0 eu
 have Q:0<=2*k-w-4*v+3*i-b:=Q0 so
 have q:0<=D+1:=Q0 lo
 have x:0<=y+2:=Q0 V
 have l:0<=g-32:=Q3 gd B
 have f:0<=r-g:=Q0 gr
 have A:0<=2*r+i-w:=Q0 wc
 by_contra! d
 have j:0 <=-1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y):=Q0 d
 linarith only[j,C,q,I,x,M,l,f,A,P,Q]
 have h:=ny un W (by omega)
 have C:0<=i:=Q0 ii
 have T:0<=i-b:=Q0 bi
 have I:0<=b:=Q0 bn
 have M:0<=v:=Q0 vn
 have h4:0<=1-i-v:=Q0 iv
 have h5:0<=e:=Q0 en
 have P:0<=1-e:=Q0 eu
 have h8:0<=k+i:=Q0 ki
 have Q:0<=2*k-w-4*v+3*i-b:=Q0 so
 have G:0<=r-e:=Q1 er rn en eu
 have N:0<=y-D+8:=Q0 h
 have f:0<=y-g+2*e\/0<=y-2*D+g-2*e:=Q0 h
 have O:0<=g-32:=Q3 gd B
 have wd:0<=e-i:=Q3 no B
 have A:0<=k-r+w/\0 <=-(k-r+w):=Q0 S
 have we:0 <=-v\/0<=r-2:=Q1 vr vn iv ii
 have wg:0<=r+i-g+D:=Q0 lg
 have wh:0<=2*r-3*w+3*i-4*v:=Q2 S so bn
 have wj:0<=n-2*g+w+r\/0<=2*n-2*g+r+i:=Q2 R an W
 have wk:0<=D+1-n:=Q0 h
 have wl:0<=r+i-2\/0<=D-g:=by clear*-h R an gd B S so bn vn ii iv W;omega
 have wn:0<=r+i-6\/0<=D-g+2:=by clear*-h R an gd B S so bn vn ii iv W;omega
 have wo:0<=k+i-e:=by clear*-S so bn vn ki er eu en rn;omega
 have wq:0<=3*k-r+3*i-4*v-b:=Q3 S so
 by_contra! d
 have j:0 <=-1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y):=Q0 d
 exact Hc 20 (_B 9 (_B 4 (_B 2 (_B 1 (_L k) (_L r)) (_B 3 (_L w) (_L g))) (_B 6 (_B 5 (_L e) (_L i)) (_B 7 (_L b) (_B 8 (_L v) (_L (0:ℤ)))))) (_B 14 (_B 11 (_B 10 (_L D) (_L y)) (_B 12 (_L (0:ℤ)) (_B 13 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 16 (_B 15 (_L (0:ℤ)) (_L (0:ℤ))) (_B 17 (_L (0:ℤ)) (_B 18 (_L (0:ℤ)) (_L n)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wa) (_B 2 (_L (_p oW)) (_L (_p (_s oW oI))))) (_B 5 (_B 4 (_L (_p (_s oJ oD))) (_L (_p oI))) (_B 6 (_L (_p rM)) (_L (_p (_a (_s pI pR) (_n 8))))))) (_B 10 (_B 8 (_L (jQ (_p (_a (_s pI lT) (_m 2 oD))) (_p (_s (_a (_s pI (_m 2 pR)) lT) (_m 2 oD))))) (_B 9 (_L (_p (_s lT (_n 32)))) (_L (_p (_s oD oW))))) (_B 12 (_B 11 (_L (_p (_a (_s oH oJ) oA))) (_L (_p (_g (_a (_s oH oJ) oA))))) (_B 13 (_L (jQ (_p (_g rM)) (_p (_s oJ (_n 2))))) (_L (_p (_s (_s (_n 1) oW) rM))))))) (_B 21 (_B 17 (_B 15 (_L (_p (_a (_s (_a oJ oW) lT) pR))) (_B 16 (_L (_p (_s (_a (_s (_m 2 oJ) (_m 3 oA)) (_m 3 oW)) (_m 4 rM)))) (_L (jQ (_p (_a (_a (_s DO (_m 2 lT)) oA) oJ)) (_p (_a (_a (_s (_m 2 DO) (_m 2 lT)) oJ) oW)))))) (_B 19 (_B 18 (_L (_p (_s (_a pR (_n 1)) DO))) (_L (jQ (_p (_s (_a oJ oW) (_n 2))) (_p (_s pR lT))))) (_B 20 (_L (jQ (_p (_s (_a oJ oW) (_n 6))) (_p (_a (_s pR lT) (_n 2))))) (_L (_p oD))))) (_B 24 (_B 22 (_L (_p (_s (_a oH oW) oD))) (_B 23 (_L (_p (_s (_s (_a (_s (_m 3 oH) oJ) (_m 3 oW)) (_m 4 rM)) oI))) (_L (_p (_s (_n 1) oD))))) (_B 26 (_B 25 (_L (_p (_a oH oW))) (_L Wb)) (_B 27 (_L _0) (_L _0)))))) (_J 16 (_V 12 0x18ac29702120a58085c29504290a4410a429003180a3c100c28d042a0a20109028612c60a1407e42840100) (_E (_s pI lT) (-1) (_J 7 (_J 12 (_V 11 0x14686b602950a0e0bca0a3028f828b0208084d0a1c1918283320210010200) (_V 11 0x1e270a5c900429505e50a3c503849c428c02cd0a2c10204240287640220010400)) (_J 18 (_E (_a oH oW) 0 (_V 7 0x41b011601150112010904050104) (_J 19 (_V 12 0x426829614e10a4cc73829118e70a4028f828f2cc00a3490241820636028774c20a1440102840600) (_J 12 (_V 11 0x35b029b05250a4c0ca028e03150a340b4028c051f0a2c18240420109028719020100) (_V 11 0x24010a6d9064821029305810a3ec038475428c03950a2c6024102042402870400)))) (_V 4 0x11a021402120107))) (_V 11 0x109029a04e30a600da829501b50a3c14380423bc141360283190208010100))) 26 ⟨⟨⟨⟨j,⟨C,T⟩⟩,⟨⟨G,I⟩,⟨M,N⟩⟩⟩,⟨⟨f,⟨O,wd⟩⟩,⟨⟨A.1,A.2⟩,⟨we,h4⟩⟩⟩⟩,⟨⟨⟨wg,⟨wh,wj⟩⟩,⟨⟨wk,wl⟩,⟨wn,h5⟩⟩⟩,⟨⟨wo,⟨wq,P⟩⟩,⟨⟨h8,Q⟩,⟨iX,iX⟩⟩⟩⟩⟩ (by decide+kernel)
 have C:0<=i:=Q0 ii
 have T:0<=i-b:=Q0 bi
 have I:0<=b:=Q0 bn
 have M:0<=v:=Q0 vn
 have h4:0<=1-i-v:=Q0 iv
 have P:0<=1-e:=Q0 eu
 have Q:0<=2*k-w-4*v+3*i-b:=Q0 so
 have F:0<=a:=Q0 an
 have m:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 er
 have U:0<=g-32*(g/32)/\0 <=-(g-32*(g/32)):=Q0 gd
 have o:0<=(k-r+w)-k+r-w/\0 <=-((k-r+w)-k+r-w):=Q0 ii
 have H:0<=D+(k-r+w)-2*((k-r+w)/2):=Q2 lo ord zd
 have p:0<=(k-r+w)-2*((k-r+w)/2)/\0<=1-(k-r+w)+2*((k-r+w)/2):=Q0 ii
 have q:0<=D+1:=Q0 lo
 have s:0<=(k-r+w)+e-4*((k-r+w+e)/4)/\0<=1-(k-r+w)-e+4*((k-r+w+e)/4):=Q2 tw ord zd
 have t:0<=(k-r+w)+e-2*((k-r+w+e)/2)/\0<=1-(k-r+w)-e+2*((k-r+w+e)/2):=Q0 ii
 have J:0<=y+2*(k-r+w)+2*e-4*((k-r+w+e)/2):=Q2 V ord zd
 have x:0<=y+2:=Q0 V
 have l:0<=g-32:=Q3 gd B
 have N:0<=e-i:=Q3 no B
 have f:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=Q0 wm
 have O:0<=2*r+i-4*v-w:=Q0 wv
 have wb:0<=4*g+4*r-2*e+5*i+2-5*w:=Q0 wp
 by_contra! d
 have j:0 <=-1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y):=Q0 d
 exact Hc 25 (_B 10 (_B 5 (_B 2 (_B 1 (_L k) (_L r)) (_B 3 (_L w) (_B 4 (_L g) (_L e)))) (_B 7 (_B 6 (_L i) (_L b)) (_B 8 (_L v) (_B 9 (_L ((r-e)/2)) (_L D))))) (_B 15 (_B 12 (_B 11 (_L y) (_L a)) (_B 13 (_L ((k-r+w)/2)) (_B 14 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4))))) (_B 17 (_B 16 (_L (0:ℤ)) (_L (0:ℤ))) (_B 18 (_L (0:ℤ)) (_B 19 (_L (0:ℤ)) (_L (g/32))))))) (_B 36 (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L Wa) (_L (_p oW))) (_B 3 (_L (_p (_s oW oI))) (_L (_p sZ)))) (_B 6 (_B 5 (_L (_p (_s (_s oJ oD) (_m 2 qE)))) (_L (_p (_g (_s (_s oJ oD) (_m 2 qE)))))) (_B 7 (_L (_p (_s lT (_m 32 FS)))) (_B 8 (_L (_p (_g (_s lT (_m 32 FS))))) (_L Wd))))) (_B 13 (_B 11 (_B 10 (_L We) (_L Wf)) (_B 12 (_L (_p (_s (_a (_s oH oJ) oA) (_m 2 rX)))) (_L Wg))) (_B 15 (_B 14 (_L (_p (_a pR (_n 1)))) (_L (_p oI))) (_B 16 (_L Wh) (_B 17 (_L Wi) (_L Wj)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L Wk) (_L Wc)) (_B 21 (_L (_p (_a pI (_n 2)))) (_L (_p rM)))) (_B 24 (_B 23 (_L (_p (_s lT (_n 32)))) (_L (_p (_s oD oW)))) (_B 25 (_L (_p (_a (_s (_s oA (_m 2 lT)) sZ) oJ))) (_B 26 (_L (_p (_g (_a (_s (_s oA (_m 2 lT)) sZ) oJ)))) (_L (_p (_s (_s (_a (_m 2 oJ) oW) (_m 4 rM)) oA))))))) (_B 31 (_B 29 (_B 28 (_L (_p (_s (_a (_a (_s (_a (_m 4 lT) (_m 4 oJ)) (_m 2 oD)) (_m 5 oW)) (_n 2)) (_m 5 oA)))) (_L (_p (_s (_s (_n 1) oW) rM)))) (_B 30 (_L (_p (_s (_n 1) oD))) (_L Wb))) (_B 33 (_B 32 (_L _0) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0))))))) (_B 54 (_B 45 (_B 40 (_B 38 (_B 37 (_L _0) (_L _0)) (_B 39 (_L _0) (_L _0))) (_B 42 (_B 41 (_L _0) (_L _0)) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))))) (_B 49 (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))) (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_B 53 (_L _0) (_L _0)))))) (_B 63 (_B 58 (_B 56 (_B 55 (_L _0) (_L _0)) (_B 57 (_L _0) (_L _0))) (_B 60 (_B 59 (_L _0) (_L _0)) (_B 61 (_L _0) (_B 62 (_L _0) (_L _0))))) (_B 67 (_B 65 (_B 64 (_L _0) (_L _0)) (_B 66 (_L _0) (_L _0))) (_B 69 (_B 68 (_L _0) (_L _0)) (_B 70 (_L _0) (_B 71 (_L _0) (_L _0)))))))) (_E (_a oH oW) 20 (_V 12 _h1) (_E (_a oH oW) 21 (_C 14 10 (_C 8 10 (_V 11 0x4220421011f011d011c011802160115011002050103) (_C 19 1 (_V 15 0x20f000e8c92e82a23aac0a84905429f05e50a78506042402940eab0a40160428e140d10780a1c4974284140384010400) (_V 13 (kS _h1 302 0x18cc00e8c000003f 46 0x3bb2000ccfc0001096900682100197878b)))) (_V 8 0x8210420011e021d011a0815020f010e)) (_C 14 10 (_V 13 TP) (_C 13 21 (_V 4 0x22204210112010f) (_C 1 21 (_V 13 0x41ec2a310900a881480422829d02070a703dec29a02140a60e83829504240a4c1434085028319020100) (_C 8 10 (_V 4 0x2240123011d0105) (_C 19 1 (_V 14 0x1c64800e940404d03a4d6240a8875e429e479e0a74900429b1d470a50d6242931b850a3990378c90287809a0a100be02811400) (_C 1 42 (_V 8 _h3) (_E (_a oH oW) 42 (_C 13 41 (_C 14 20 (_V 14 _h4) (_V 4 0x42902280112010f)) (_V 13 (iY TP 69 0x3de2153b6a59044452041405bd91cc316c474832b11d8148847c0ed08d621ce82500290cb))) (_E (_s (_s (_a (_s (_m 2 oH) oA) (_m 3 oW)) oI) (_m 4 rM)) 0 (_C 7 0 (_C 19 2 (_C 14 21 (_V 13 0x16e40a9c84702ab85000aa83dbc2a903280aa00c5829c051704240a50211c290050d04280a1c0d042820100) (_V 13 0x258102ab063e000ea8c7002a90e9a0aa05b7c29d0e8d0a702dc829b04240a50960428f050d31f00a1c3acc2820100)) (_C 13 63 (_E (_a oH oW) 63 (_V 13 (kS _h1 302 0x127f0ab0067afc135 46 0x3bb2000ccfc0001096900682100197878b)) (_V 13 (kS TP 274 0x144c0034039800b 79 0x1))) (_E (_a oH oW) 64 (_C 8 31 (_V 10 0x82d042b0128061d011c031a0915021104050102) (_V 14 0x1cf60ab47bc42ac10900aac3dec29e020f0a7407b829c02140a60e7d429504240a4c3d8828e050d0e7b0a1008502830100)) (_C 19 3 (_V 12 0x637800eb52c082ac567d0aa4539c2a8107a0a7452cc29c08470a6c4240294140d31bc0a1c552c2820400) (_C 4 0 (_V 13 _h5) (_E (_a oH oW) 85 (_C 14 42 (_E (_a oH oW) 84 (_V 13 (kS _h1 303 0x93f8562033d7e099 46 0x3bb2000ccfc0001096900682100197878b)) (_V 13 (iY TP 278 0x144c0040513001))) (_V 8 0x830042f011e021d011a0815020f010e)) (_C 8 42 (_V 9 0x430022f0128021d011c011a011502050102) (_C 19 4 (_V 13 0x18aa003b196040ac0a60429e03b00a7407c429b6b120a54a5a029428870a38c834c5502874b020a1005f02810a00) (_C 1 106 (_V 8 (iY _h3 98 0x50005)) (_E (_a oH oW) 106 (_C 13 105 (_V 14 (kS _h4 197 0x53b300235d9800c0000000018e4000007d000801f40078249 123 0x1)) (_V 13 (iY TP 69 0x212015a3ee0906e78f641905bd91cc348847482d611d0137c47b8e298d621ce82500290cb))) (_C 14 53 (_V 13 (kS TP 198 0x54000001300000000005c000000b 139 0x1)) (_C 13 107 (_V 4 0x23504340112010f) (_E (_a oH oW) 107 (_V 8 0x4360435011e021d011a08150211010e) (_C 8 53 (_V 9 0x43702360128021d011c011a011502050102) (_C 3 162 (_V 12 _h6) (_C 19 5 (_V 3 0x203901380107) (_C 8 63 (_V 10 0x63a4039031d011c011a01180515020603050103) (_C 3 192 (_V 12 (iY _h6 272 0xc000000d)) (_C 19 6 (_V 3 0x203c013b0107) (_C 2 298 (_V 13 0x49fc2bd0319800ef0213429e10840a744238298156a0a542120294081b0a3828346330286108e0a0c08f42810200) (_C 12 148 (_V 13 (kS _h1 287 0x633057c287e0110513 30 0xf0000294c000132f000ccfc0001030300682100302c7810a53)) (_C 6 0 (_C 14 74 (_V 5 0x440023e012e0110010b) (_C 13 149 (_V 4 0x24104400112010f) (_C 1 149 (_V 13 0x42002c210900b0464fc28f8422829d01ee0a703e0029a02140a60e82429504240a4c142808502830100) (_C 8 74 (_V 4 0x2430142011d0105) (_C 3 226 (_V 12 (iY _h6 274 0x7c000001d)) (_C 19 7 (_V 3 0x204501440107) (_C 1 170 (_V 8 (iY _h3 101 0x30003)) (_C 19 8 (_V 13 (kS _h6 182 0x5f1800f1de40807ebf8500a59e6c003018d00180234003 17 0x324700060000001)) (_V 13 (iY _h5 155 0x60a80348af3806652d60018cdb800c3da600103b2001e387)))))))))) (_V 13 0x102c2bf0a3e083d04240a78210829d01f60a700c7029a02140a60644429504240a50142808502830100))))))))))))))))))))))) (_V 12 _h7)) (_C 13 42 (_C 8 21 (_V 15 0x12c80a9f93002a5101a0aa855682a9192805a20a74160429c05a70a6010902940aad0a4814341c98286080d0a14169c2830100) (_V 14 0x19000aa830c82a90f800aa02fdc29d063c0a6017282972c510a5431b029406190a483cd428e0f0d0c800a1018f02830300)) (_E (_a oH oW) 43 (_V 13 (iY TP 69 0x1cf61533ee0905c452041485bd91a0348847482d611d0137c47b8e298d621ce82500290cb)) (_C 2 85 (_V 12 0x34082a616e70aac84d02aa21080a74179429a08500a604240294140d08500a0d90083b2c2810400) (_C 19 2 (_C 7 0 (_V 12 0x14b30a9875e42ad052f000eb104aca6042aa1ef20a7414b029b14b40a506434a5e02877d020500) (_V 12 (kS _h7 197 0xc16763cc41003f006c00000000015 77 0xd))) (_C 8 31 (_V 10 0x62d402c031d011c011a01180515020603050103) (_C 3 96 (_V 12 (iY _h6 243 0xb00000034000001b)) (_C 19 3 (_V 3 0x202f012e0107) (_E (_a oH oW) 85 (_V 13 (kS _h1 273 0x24fe15800cf5f8260000001b 46 0x3bb2000ccfc0001096900682100197878b)) (_C 2 170 (_V 13 0x23e90ac484d02b00340800ebc842029d05e50a68554829810900a505034681028615520a0d90083b2c2810400) (_C 13 85 (_V 13 (kS TP 245 0x295400980000020000001b 79 0x1)) (_C 3 128 (_V 12 0x58702b321200ac868c428c068b829d03730a6c26a429a1ada0a5421202930a0d32020200) (_C 19 4 (_V 3 0x203401330107) (_C 1 106 (_V 8 (iY _h3 96 0x130011)) (_C 3 160 (_V 11 (iY (BH _h6 30 197 0x76e830004000001b2681) 2 0x4a7e00142df)) (_C 19 5 (_V 3 0x203701360107) (_C 1 127 (_V 8 (iY _h3 97 0xf0009)) (_C 19 6 (_V 13 0x3dc002b90bc80ae021342a810840a7408f429a4c181e5e0a542120294081b0a3828341ee02874c030200) (_V 13 (iY _h5 155 0x60a800b8af3800a52d60018cdb800c3da600103b2001e387))))))))))))))))))))))))))))) 31 ⟨⟨⟨⟨⟨⟨j,C⟩,⟨T,F⟩⟩,⟨⟨m.1,m.2⟩,⟨U.1,⟨U.2,o.1⟩⟩⟩⟩,⟨⟨⟨o.2,H⟩,⟨p.1,p.2⟩⟩,⟨⟨q,I⟩,⟨s.1,⟨s.2,t.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨t.2,J⟩,⟨x,M⟩⟩,⟨⟨l,N⟩,⟨f.1,⟨f.2,O⟩⟩⟩⟩,⟨⟨⟨wb,h4⟩,⟨P,Q⟩⟩,⟨⟨iX,iX⟩,⟨iX,⟨iX,iX⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨iX,iX⟩,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,⟨iX,iX⟩⟩⟩⟩,⟨⟨⟨iX,iX⟩,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,⟨iX,iX⟩⟩⟩⟩⟩,⟨⟨⟨⟨iX,iX⟩,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,⟨iX,iX⟩⟩⟩⟩,⟨⟨⟨iX,iX⟩,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,⟨iX,iX⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioVolume70
section ProofsTLongNarrow68
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 4000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma l0H(R:Site i b v k r e w)(T:0<=a)(q:g%16=0)
  (u:(k-r+w)%2=0)(O:4∣d)(U:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (H:g=0)(A:w<=r+i)(zero:w<0 -> -w<=k)(S:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(db:-64<=d)(V:512∣g)(F:64∣d)(pt:64∣k-r+w):
  0<=53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases R with ⟨J,B,p,x,M,C,G,D,Q,N,t⟩
 have m:i=0->r=1->w<=0:=by
  intro I P
  clear*-I P A f u t p x
  omega
 clear*-J B p x M C G D Q N t u H A zero S zl c m
 have o:i=0/\v=0\/e=0:=by omega
 clear c
 subst g
 rcases zl with y|y
 ·rcases o with ⟨j,l⟩|s
  ·by_cases h:r=1<;>omega
  ·omega
 ·by_cases h:w<0
  ·rcases o with ⟨j,l⟩|s<;>omega
  ·rcases o with ⟨j,l⟩|s
   ·have W:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private lemma l0I(M:Site i b v k r e w)(N:0<=a)(n:g%16=0)
  (W:(k-r+w)%2=0)(I:4∣d)(y:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (o:4<=g)(F:v=1->e=1)(S:g<=r)(A:2*g<=w+r\/2*g-i<=r)(R:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-64<=d)(B:512∣g)(T:64∣d)(U:64∣k-r+w):
  0<=53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases M with ⟨D,O,x,vn,G,z,Q,P,V,H,J⟩
 have p:0<=i:=Q0 D
 have q:0<=b:=Q0 x
 have s:0<=1-i-v:=Q0 G
 have t:0<=e:=Q0 z
 have C:0<=k+i:=Q0 H
 have u:0<=2*k-w-4*v+3*i-b:=Q0 J
 have j:0<=g+8*d:=Q3 y o
 have l:0<=g-512:=Q3 B o
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((53)*k+(53)*r+(36)*e+-10*w+-53*g+(63)*i+(0)*b+-212*v+(53)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,p,j,l,q,m,c,s,t,u]
 ·linarith only[h,p,j,l,q,c,s,t,C,u]
private lemma l0J(H:Site i b v k r e w)(M:0<=a)(p:g%16=0)
  (R:(k-r+w)%2=0)(n:4∣d)(O:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (P:4<=g)(s:v=1->e=1)(B:k=r-w)(J:v=1->2<=r)(l:g-d<=r+i)(db:-64<=d)(f:512∣g)(m:64∣d)(Q:64∣k-r+w):
  0<=53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases H with ⟨h,N,t,o,j,y,z,q,D,A,G⟩
 have u:d+r+2*i-g-e>=0:=by omega
 clear*-h o j y z q D A G t B l u f m s J
 by_cases I:v=1
 ·by_cases C:k<=3
  ·have c:r<=5:=by omega
   have x:g<=d:=by clear*-l h j o c f m;omega
   omega
  have n:1<=d+r-g:=by clear*-l h j I q s f m;omega
  omega
 by_cases S:i=1
 ·by_cases C:k<=0
  ·have c:r<=3:=by omega
   have x:g<=d:=by clear*-l h j o c f m;omega
   omega
  omega
 omega
private lemma l0K(st:Site i b v k r e w)(F:0<=a)(wb:g%16=0)
  (te:(k-r+w)%2=0)(U:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g)(ve:v=1->e=1)(V:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (Q:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-64<=d)(gp:512∣g)(W:64∣d)(pt:64∣k-r+w):
  0<=53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨u,bi,t,vn,iv,en,eu,er,rn,k0,x⟩
 have C:0<=b:=Q0 t
 have M:0<=v:=Q0 vn
 have T:0<=1-i-v:=Q0 iv
 have D:0<=e:=Q0 en
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 x
 have y:0<=a:=Q0 F
 have z:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 er
 have S:0<=k-r+w-64*((k-r+w)/64)/\0 <=-(k-r+w-64*((k-r+w)/64)):=Q0 pt
 have I:0<=g+8*d:=Q3 dp ge
 have A:0<=d+64:=Q0 db
 have l:0<=g-512:=Q3 gp ge
 have o:0 <=-v\/0<=e-1:=by omega
 have p:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have J:0<=2*r+i-4*v-w:=by omega
 have n:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have f:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=Q3 Q W
 have c:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q3 Q W
 have m:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases R:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl R
  have ie:i=0/\v=0/\w=2*r:=by clear*-R V wv u vn;omega
  have s:a+e<=1:=Q2 wp V ie
  have U:3*(r-e)=2*g+a-3*e:=Q3 V ie
  have eq:a=e:=by clear*-er U s F en;omega
  have ze:a=0/\e=0:=Q1 eq s F en
  right
  clear*-ze V ie
  omega
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear*-tv a1 e1 gp pt ge V wv x db u iv t W Q
  by_cases g2:g<=512
  ·have g1:g=512:=by omega
   have wa:k-r+w<=576\/704<=k-r+w\/0<=d:=Q1 Q g1 db W
   clear Q
   rcases wa with h|h|h<;>omega
  omega
 have G:v=0:=by omega
 by_contra! H
 have j:0 <=-1-((53)*k+(53)*r+(36)*e+-10*w+-53*g+(63)*i+(0)*b+-212*v+(53)*d):=Q0 H
 obtain f|f|f:=f
 ·linarith only[j,G,u,x,t,y,l,C,p,n,f,M,T,D,h9]
 ·obtain m|m:=m
  ·obtain N|N:=lt_or_ge ((k-r+w)/64) 12
   ·obtain c|c|c|c|c:=c
    ·linarith only[l,f,c]
    ·linarith only[f,c]
    ·linarith only[I,c]
    ·linarith only[j,G,u,x,t,y,I,l,C,p,c,M,T,D,h9]
    ·obtain q|q:=lt_or_ge ((r-e)/2) 171
     ·linarith only[j,G,u,x,t,y,z,I,l,C,J,c,M,m,T,q]
     ·obtain o|o:=o
      ·obtain O|O:=lt_or_ge k 362
       ·linarith only[z,l,n,c,M,T,D,q,O]
       ·obtain B|B:=lt_or_ge i 1
        ·obtain P|P:=lt_or_ge k 363
         ·linarith only[l,p,n,c,M,m,D,B,P]
         ·linarith only[j,G,u,x,t,A,C,p,f,c,m,D,B,P]
        ·linarith only[j,G,u,x,t,z,S,A,o,C,f,D,N,q,O,B]
      ·linarith only[j,G,u,x,t,z,A,o,C,J,n,f,c,q]
   ·linarith only[j,G,u,x,t,S,A,C,J,n,f,M,D,N]
  ·linarith only[f,m]
 ·linarith only[j,G,u,x,t,y,l,C,p,n,f,M,T,D,h9]
lemma hKR(o:g=0->(i=1\/v=1)->e=0)(m:g=0->r=1->w=1->k<=1)(R:Frame j l i b v k r e w g a z u n D)(W:4<=j)(F:1<=l)(M:l+3<=j)(h:2<=l)(H:l=6):
  0<=53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*((2:ℤ)^l*D)+142*(if 0<g then e else 0):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=R
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ W) gd
 have P:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have O:=upM j l g (2^l) u D z (k-r+w) (.inl M) rfl gd zd (by linarith only[ord]) lo
 have q:=O.2 h
 have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have y:(k-r+w)%2=0:=by
  have V:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) F
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left V _
  omega
 have s:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have t:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have x:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have p:-64<=(2:ℤ)^l*D:=by rw[H];norm_num;omega
 rcases cs with ⟨C,wi,zero,z3,zl⟩|⟨G,zz,I,ht⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact l0H st an c y f q C wi zero z3 zl (o C) (m C) p s t x
 rcases ht with ⟨S,B,Q,wf,wc⟩|⟨kn,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have d:=l0I st an c y f q G I S B Q wf wc p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 ·have d:=l0J st an c y f q G I kn vr lg p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 have N:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro A
  have J:=upK j l g (2^l) u D (by omega) (.inl M) rfl gd (by omega) lo A
  rw[zz,zero_add] at ord
  rw[ord] at J
  rcases J with h|h|⟨T,hg,U⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨T,by omega,U⟩)
 have d:=l0K st an c y f q G I wm wv va wp N p s t x
 rw[if_pos (by omega:0<g)]
 linarith only[d]
private lemma l1t(R:Site i b v k r e w)(T:0<=a)(q:g%16=0)
  (u:(k-r+w)%2=0)(O:4∣d)(U:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (H:g=0)(A:w<=r+i)(zero:w<0 -> -w<=k)(S:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(db:-64<=d)(V:512∣g)(F:64∣d)(pt:64∣k-r+w):
  0<=26*k+26*r-52*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases R with ⟨J,B,p,x,M,C,G,D,Q,N,t⟩
 have m:i=0->r=1->w<=0:=by
  intro I P
  clear*-I P A f u t p x
  omega
 clear*-J B p x M C G D Q N t u H A zero S zl c m
 have o:i=0/\v=0\/e=0:=by omega
 clear c
 subst g
 rcases zl with y|y
 ·rcases o with ⟨j,l⟩|s
  ·by_cases h:r=1<;>omega
  ·omega
 ·by_cases h:w<0
  ·rcases o with ⟨j,l⟩|s<;>omega
  ·rcases o with ⟨j,l⟩|s
   ·have W:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private lemma l1u(M:Site i b v k r e w)(N:0<=a)(n:g%16=0)
  (W:(k-r+w)%2=0)(I:4∣d)(y:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (o:4<=g)(F:v=1->e=1)(S:g<=r)(A:2*g<=w+r\/2*g-i<=r)(R:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-64<=d)(B:512∣g)(T:64∣d)(U:64∣k-r+w):
  0<=26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases M with ⟨D,O,x,vn,G,z,Q,P,V,H,J⟩
 have p:0<=i:=Q0 D
 have q:0<=b:=Q0 x
 have s:0<=1-i-v:=Q0 G
 have t:0<=e:=Q0 z
 have C:0<=k+i:=Q0 H
 have u:0<=2*k-w-4*v+3*i-b:=Q0 J
 have j:0<=g+8*d:=Q3 y o
 have l:0<=g-512:=Q3 B o
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((26)*k+(26)*r+(108)*e+-5*w+-26*g+(31)*i+(0)*b+-104*v+(26)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,p,j,l,q,m,c,s,t,u]
 ·linarith only[h,p,j,l,q,c,s,t,C,u]
private lemma l1v(H:Site i b v k r e w)(M:0<=a)(p:g%16=0)
  (R:(k-r+w)%2=0)(n:4∣d)(O:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (P:4<=g)(s:v=1->e=1)(B:k=r-w)(J:v=1->2<=r)(l:g-d<=r+i)(db:-64<=d)(f:512∣g)(m:64∣d)(Q:64∣k-r+w):
  0<=26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases H with ⟨h,N,t,o,j,y,z,q,D,A,G⟩
 have u:d+r+2*i-g-e>=0:=by omega
 clear*-h o j y z q D A G t B l u f m s J
 by_cases I:v=1
 ·by_cases C:k<=3
  ·have c:r<=5:=by omega
   have x:g<=d:=by clear*-l h j o c f m;omega
   omega
  have n:1<=d+r-g:=by clear*-l h j I q s f m;omega
  omega
 by_cases S:i=1
 ·by_cases C:k<=0
  ·have c:r<=3:=by omega
   have x:g<=d:=by clear*-l h j o c f m;omega
   omega
  omega
 omega
private lemma l1w(st:Site i b v k r e w)(an:0<=a)(wb:g%16=0)
  (te:(k-r+w)%2=0)(W:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g)(ve:v=1->e=1)(F:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (T:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-64<=d)(gp:512∣g)(pd:64∣d)(pt:64∣k-r+w){cash:ℤ}(p:0<=cash)(c:8*k-4*w-34-31*i+a+e<=cash):
  0<=52*k+52*r+216*e-10*w-52*g+92*i+0*b-208*v+52*d+cash:=by
 rcases st with ⟨A,bi,z,vn,iv,en,eu,er,rn,k0,B⟩
 have H:0<=b:=Q0 z
 have P:0<=v:=Q0 vn
 have t:0<=1-i-v:=Q0 iv
 have I:0<=e:=Q0 en
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 B
 have o:0<=a:=Q0 an
 have C:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 er
 have V:0<=k-r+w-64*((k-r+w)/64)/\0 <=-(k-r+w-64*((k-r+w)/64)):=Q0 pt
 have N:0<=g+8*d:=Q3 dp ge
 have D:0<=d+64:=Q0 db
 have f:0<=g-512:=Q3 gp ge
 have u:0 <=-v\/0<=e-1:=by omega
 have m:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have O:0<=2*r+i-4*v-w:=by omega
 have l:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have n:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=Q3 T pd
 have j:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q3 T pd
 have s:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases U:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl U
  have ie:i=0/\v=0/\w=2*r:=by clear*-U F wv A vn;omega
  have y:a+e<=1:=Q2 wp F ie
  have W:3*(r-e)=2*g+a-3*e:=Q3 F ie
  have eq:a=e:=by clear*-er W y an en;omega
  have ze:a=0/\e=0:=Q1 eq y an en
  right
  clear*-ze F ie
  omega
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear*-p c tv a1 e1 gp pt ge F wv B db A iv z pd T
  by_cases g2:g<=512
  ·have g1:g=512:=by omega
   have wa:k-r+w<=576\/704<=k-r+w\/0<=d:=Q1 T g1 db pd
   clear T
   rcases wa with h|h|h<;>omega
  omega
 have J:v=0:=by omega
 by_contra! M
 have q:0 <=-1-((52)*k+(52)*r+(216)*e+-10*w+-52*g+(92)*i+(0)*b+-208*v+(52)*d+cash):=Q0 M
 obtain n|n|n:=n
 ·linarith only[q,p,c,o,m,l,f,t,J,A,B,z,o,f,H,m,l,n,P,t,I,h9]
 ·obtain s|s:=s
  ·obtain Q|Q:=lt_or_ge ((k-r+w)/64) 12
   ·obtain j|j|j|j|j:=j
    ·linarith only[f,n,j]
    ·linarith only[n,j]
    ·linarith only[N,j]
    ·linarith only[q,p,c,o,m,l,f,t,J,A,B,z,o,N,f,H,m,j,P,t,I,h9]
    ·obtain x|x:=lt_or_ge ((r-e)/2) 171
     ·linarith only[q,p,c,o,m,l,f,t,J,A,B,z,o,C,N,f,H,O,j,P,s,t,x]
     ·obtain u|u:=u
      ·obtain R|R:=lt_or_ge k 362
       ·linarith only[C,f,l,j,P,t,I,x,R]
       ·obtain G|G:=lt_or_ge i 1
        ·obtain S|S:=lt_or_ge k 363
         ·linarith only[f,m,l,j,P,s,I,G,S]
         ·linarith only[q,p,c,o,m,l,f,t,J,A,B,z,D,H,m,n,j,s,I,G,S]
        ·linarith only[q,p,c,o,m,l,f,t,J,A,B,z,C,V,D,u,H,n,I,Q,x,R,G]
      ·linarith only[q,p,c,o,m,l,f,t,J,A,B,z,C,D,u,H,O,l,n,j,x]
   ·linarith only[q,p,c,o,m,l,f,t,J,A,B,z,V,D,H,O,l,n,P,I,Q]
  ·linarith only[n,s]
 ·linarith only[q,p,c,o,m,l,f,t,J,A,B,z,o,f,H,m,l,n,P,t,I,h9]
lemma hKS(q:g=0->(i=1\/v=1)->e=0)(p:g=0->r=1->w=1->k<=1)(T:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(O:l+3<=j)(h:2<=l)(J:l=6){cash:ℤ}(f:0<=cash)(o:8*k-4*w-34-31*i+a+e<=cash):
  0<=52*k+52*r-104*e-10*w-52*g+92*i+0*b-208*v+52*((2:ℤ)^l*D)+320*(if 0<g then e else 0)+cash:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=T
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have R:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have Q:=upM j l g (2^l) u D z (k-r+w) (.inl O) rfl gd zd (by linarith only[ord]) lo
 have t:=Q.2 h
 have m:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have B:(k-r+w)%2=0:=by
  have F:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left F _
  omega
 have x:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have y:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have A:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have s:-64<=(2:ℤ)^l*D:=by rw[J];norm_num;omega
 rcases cs with ⟨H,wi,zero,z3,zl⟩|⟨I,zz,M,ht⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  have d:=l1t st an c B m t H wi zero z3 zl (q H) (p H) s x y A
  linarith only[d,f,st.1]
 rcases ht with ⟨U,G,S,wf,wc⟩|⟨kn,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have d:=l1u st an c B m t I M U G S wf wc s x y A
  rw[if_pos (by omega:0<g)]
  linarith only[d,f,st.1]
 ·have d:=l1v st an c B m t I M kn vr lg s x y A
  rw[if_pos (by omega:0<g)]
  linarith only[d,f,st.1]
 have P:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro C
  have N:=upK j l g (2^l) u D (by omega) (.inl O) rfl gd (by omega) lo C
  rw[zz,zero_add] at ord
  rw[ord] at N
  rcases N with h|h|⟨V,hg,W⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨V,by omega,W⟩)
 have d:=l1w st an c B m t I M wm wv va wp P s x y A f o
 rw[if_pos (by omega:0<g)]
 linarith only[d,f,st.1]
