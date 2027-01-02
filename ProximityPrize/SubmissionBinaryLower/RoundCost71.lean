import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Round71
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" h:max g:max i:max u:max => (by clear * - h g i u;omega)
local notation:max "Q2" h:max g:max i:max => (by clear * - h g i;omega)
local notation:max "Q3" h:max g:max i:max u:max v:max w:max => (by clear * - h g i u v w;omega)
local notation:max "Q4" h:max g:max => (by clear * - h g;omega)
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def XJ:=0x962b6027401d1e1906170415111409130c12430f240515043e010200
private def _h1:=0x3a4bba4ac078c2aacd294b280d1f0b1be91701140a5098340598288e907ed030200
private def TP:=0x1270126011e0119081406120110020d
private def _h3:=0x1f202be4137f93406e70ab817b82ab018c0aa805342a83f1b06e70a5422c829401440a34298c28806e70a1c1b782830f00f902
private def _h4:=0xd3715090ad820d02a90b670a9d3884378c2a004410a780fbc28801230a1004ec2830f00
private def _h5:=0x5b37061b0ac017b82ae0bdc0aac2df02a803870a90081c29e061b0a5c1db8294960d0b540a201cf82831500
private def _h6:=0x653604350ad409342ae04350ab006902a9df2602c70a80686006ac28fcc0e270635043f030300
open ProximityPrize.SubmissionBinaryLower.ar2
namespace fLE
abbrev Wa:_F:=(_p (_s sZ (_m 4 oA)))
abbrev Wb:_F:=(_p (_s (_s (_a (_s (_s (_m 2 oH) rM) (_m 4 qE)) (_m 3 oJ)) pI) (_m 3 oA)))
abbrev Wc:_F:=(_p (_a oW (_n 2)))
abbrev Wd:_F:=(_p (_s (_s (_n 1) oJ) qE))
abbrev We:_F:=(_p (_s (_a (_s (_s (_m 2 oH) rM) (_m 4 qE)) (_m 3 oJ)) pI))
abbrev Wf:_F:=(_p (_a (_s (_a pR (_a (_a (_s oH lT) rM) oD)) (_m 4 rX)) oD))
abbrev Wg:_F:=(_p (_s (_a (_s (_a pR (_n 2)) (_a (_a (_s oH lT) rM) oD)) (_m 4 rX)) oD))
abbrev Wh:_F:=(_p (_s (_a oW (_m 2 (_a (_a (_s oH lT) rM) oD))) (_m 8 rX)))
abbrev Wi:_F:=(_p (_s (_n 1) oD))
abbrev Wj:_F:=(_p (_s oI (_n 32)))
abbrev Wk:_F:=(_p (_s (_n (-1)) (_a (_s (_a (_a (_s (_a (_s (_s (_s (_a (_m 38 oH) (_m 24 lT)) (_m 10 oD)) (_m 6 rM)) (_m 32 oI)) (_m 75 oJ)) (_m 75 qE)) (_m 13 pR)) (_m 5 oW)) (_m 75 oA)) (_m 15 Dl))))
abbrev Wl:_F:=(_p (_s (_a oH oJ) (_m 2 oA)))
abbrev Wm:_F:=(_p (_a (_s (_a oH oJ) (_m 3 oA)) (_m 2 tR)))
abbrev Wn:_F:=(_p (_a (_s (_s (_a (_s (_s (_m 2 oH) rM) (_m 4 qE)) (_m 3 oJ)) pI) (_m 4 oA)) (_m 2 tR)))
abbrev Wo:_F:=(jQ (_p (_g oA)) (_p (_g qE)))
abbrev Wp:_F:=(_p (_s (_n (-1)) (_s (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 359 oH) (_m 122 lT)) (_m 43 oD)) (_m 68 rM)) (_m 219 oI)) (_m 662 oJ)) (_m 160 pI)) (_m 578 qE)) (_m 79 pR)) (_m 140 oW)) (_m 1003 oA))))
abbrev Wq:_F:=(_p (_s (_s lT oD) (_m 2 tS)))
abbrev Wr:_F:=(_p (_g (_s (_s lT oD) (_m 2 tS))))
abbrev Ws:_F:=(_p (_a (_s (_n 1) (_a (_a (_s oH lT) rM) oD)) (_m 4 rX)))
abbrev Wt:_F:=(_p (_s (_s (_a (_s lT (_m 3 oA)) oA) (_m 2 tR)) oD))
abbrev Wu:_F:=(jQ (_p (_s (_s (_a oH oJ) (_m 2 oA)) (_n 1))) (_p (_s (_s (_m 2 oA) oH) oJ)))
abbrev Wv:_F:=(jQ (_p (_g qE)) (_p (_s oD (_n 1))))
abbrev Ww:_F:=(_p (_a (_s (_n 5) (_a (_a (_s oH lT) rM) oD)) (_m 8 tP)))
abbrev Wx:_F:=(_p (_s (_a Dl (_a (_a (_s oH lT) rM) oD)) (_m 8 tP)))
abbrev Wy:_F:=(_p (_a (_s (_a Dl (_a (_a (_s oH lT) rM) oD)) (_m 4 rX)) (_n 4)))
abbrev Wz:_F:=(jQ (_p (_a (_s (_s oH sZ) (_m 2 oI)) (_m 2 rM))) (_p (_a (_s (_m 2 oH) lT) (_m 2 rM))))
abbrev WA:_F:=(jQ (_p (_g qE)) (Bp (_p (_s lT (_n 2))) (_p (_g rM))))
abbrev WB:_F:=(jQ (_p (_a (_s (_a pR oH) lT) rM)) (_p (_s (_a (_s pR oH) lT) rM)))
abbrev WC:_F:=(jQ (_p (_g qE)) (jQ (Bp (_p (_a (_s oH (_n 1)) (_m 2 rM))) (_p (_s (_s (_n 1) oH) (_m 2 rM)))) (_p (_a (_s (_s (_m 2 oH) (_n 2)) lT) (_m 2 rM)))))
abbrev WD:_F:=(_p (_s (_s (_s (_a (_s (_m 3 oH) lT) (_m 3 oJ)) (_m 4 qE)) pI) (_m 3 oA)))
abbrev WE:_F:=(_p (_a (_s (_s (_s (_a (_s (_m 3 oH) lT) (_m 3 oJ)) (_m 4 qE)) pI) (_m 4 oA)) (_m 2 tR)))
abbrev WF:_F:=(jQ (_p (_a (_s oW oI) (_m 2 oD))) (_p (_s (_a (_s oW (_m 2 pR)) oI) (_m 2 oD))))
abbrev WG:_F:=(jQ (_p (_a (_a (_s (_s DP sZ) (_m 2 oI)) rM) lT)) (_p (_a (_a (_s (_s (_m 2 DP) (_m 2 oI)) (_m 3 oA)) lT) oJ)))
abbrev WH:_F:=(_p (_s (_a (_a (_s (_a (_m 4 oI) (_m 4 lT)) (_m 2 oD)) (_m 5 oJ)) (_n 2)) (_m 5 rM)))
abbrev WI:_F:=(jQ (_p (_s (_m 2 tR) oA)) (_p (_s (_s oA (_m 2 tR)) (_n 1))))
abbrev WJ:_F:=(_p (_a (_s (_a (_s lT (_m 3 oA)) oD) oA) (_m 2 tR)))
abbrev WK:_F:=(jQ (_p (_a (_g (_a (_a (_s oH lT) rM) oD)) (_m 4 rX))) (_p (_a (_s (_n 1) (_a (_a (_s oH lT) rM) oD)) (_m 8 tP))))
end fLE
open fLE
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y zh:ℤ}
lemma hHQ(ft:Frame 5 0 i b v k r e w g a z u n D)
 (p:(e+u)%4<=1)(yl: -2*((e+u)%2)<=y)
 (ny:u=0->0<n->0<g->n-n%2<=D/\D-8<=y/\(g-2*e<=y\/2*D-g+2*e<=y))
 (no:0<g->i<=e)(ca:4*c+c%2<=a)(cn:0<=c)(ck:2*c+c%2<=k+i)(M:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r)(cv:c=0\/v=0)
 (wj:ads i v k r e w g a)
 (q:0<g->r+i<2*g+3*c->w+r<a+2*g->u=0/\0<n /\
   (a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n))
 (wK:g=0->i+v>0->e=0)
 (L:Z5.usl false (e+u) (zh+(e+u)))
 (sn:u=0->0<n->0<g->Z5.usl false (e+n) (zh+e)):
 75*c<=38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=wj.shift
 have three:=wj.three
 have large:=wj.large
 simp[Z5.usl] at L
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,wJ,ve,ht⟩
 ·have Q:0<=i:=Q0 ii
  have W:0<=b:=Q0 bn
  have h3:0<=v:=Q0 vn
  have h4:0<=1-i-v:=Q0 iv
  have h5:0<=e:=Q0 en
  have h6:0<=1-e:=Q0 eu
  have h8:0<=k+i:=Q0 ki
  have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
  have t:0<=a:=Q0 an
  have m:0<=a-4*c:=Q0 ca
  have R:0<=k+i-2*c:=Q0 ck
  have S:0<=r-3*c:=Q0 cr
  have o:0<=2*k-w-4*v+3*i-b-3*c:=Q0 M
  have x:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 er
  have T:0<=r-e:=Q1 er rn en eu
  have U:0<=c-2*(c/2)/\0<=1-c+2*(c/2):=Q0 cn
  have V:0<=k+i-3*c+2*(c/2):=Q0 ck
  have F:0<=2*k-w-4*v+3*i-b-4*c+2*(c/2):=Q0 M
  have wa:0 <=-c\/0 <=-v:=Q0 cv
  have wo:0 <=-c\/0<=k+i-3\/0<=c-2:=Q0 ck
  have H:0<=(k-r+w+e)-4*((k-r+w+e)/4)/\0<=1-(k-r+w+e)+4*((k-r+w+e)/4):=Q2 p ord zd
  have s:0<=(k-r+w+e)-8*((k-r+w+e)/8)/\0<=5-(k-r+w+e)+8*((k-r+w+e)/8):=Q2 p ord zd
  have f:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=Q3 lo p ord zd en eu
  have A:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=Q1 yl p ord zd
  have B:0<=y+2:=Q0 yl
  have wd:0<=zh+(k-r+w+e)-8*((k-r+w+e)/8):=Q2 L ord zd
  have C:0<=zh+5:=Q1 L p ord zd
  have we:0<=zh+(k-r+w+e)-4*((k-r+w+e)/4)+4:=Q1 L p ord zd
  have wr:0<=k-a-2*g+2*w\/0<=2*k-r+2*w:=Q0 shift
  have j:0<=g/\0 <=-(g):=Q0 g0
  have I:0<=r+i-w:=Q0 wi
  have wg:0 <=-v\/0<=r-2/\0 <=-w:=Q1 z3 vn iv ii
  have E:0<=D+k-r+w\/0<=D-k+r-w:=Q0 zl
  have G:0 <=-v\/0<=k-1+2*w/\0<=1-k-2*w\/0<=2*k-2-r+2*w:=by clear*-three g0 vn iv ii;omega
  by_contra! d
  have l:0 <=-1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh):=Q0 d
  exact Hc 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L k) (_L i)) (_B 3 (_L c) (_L r))) (_B 6 (_B 5 (_L e) (_L y)) (_B 7 (_L g) (_L w)))) (_B 12 (_B 10 (_B 9 (_L v) (_L D)) (_B 11 (_L b) (_L a))) (_B 14 (_B 13 (_L ((k-r+w+e)/4)) (_L (c/2))) (_B 15 (_L zh) (_B 16 (_L ((k-r+w+e)/8)) (_L ((r-e)/2))))))) (_B 22 (_B 11 (_B 5 (_B 2 (_B 1 (_L Wk) (_L (_p oJ))) (_B 3 (_L (_p sZ)) (_B 4 (_L Wa) (_L Wl)))) (_B 8 (_B 6 (_L (_p (_s lT (_m 3 oA)))) (_B 7 (_L Wb) (_L Wq))) (_B 9 (_L Wr) (_B 10 (_L (_p (_s lT oD))) (_L (_p (_s oA (_m 2 tR)))))))) (_B 16 (_B 13 (_B 12 (_L Wm) (_L (_p pI))) (_B 14 (_L Wn) (_B 15 (_L Wo) (_L (jQ (_p (_g oA)) (jQ (_p (_s (_a oH oJ) (_n 3))) (_p (_s oA (_n 2))))))))) (_B 19 (_B 17 (_L Ws) (_B 18 (_L (_p (_s (_a (_a (_s oH lT) rM) oD) (_m 8 tP)))) (_L Ww))) (_B 20 (_L Wf) (_B 21 (_L Wg) (_L Wh)))))) (_B 33 (_B 27 (_B 24 (_B 23 (_L (_p qE)) (_L Wc)) (_B 25 (_L Wx) (_B 26 (_L (_p (_a Dl (_n 5)))) (_L Wy)))) (_B 30 (_B 28 (_L Wz) (_B 29 (_L (_p oI)) (_L (_p (_g oI))))) (_B 31 (_L (_p (_s (_a lT oJ) rM))) (_B 32 (_L WA) (_L Wd))))) (_B 39 (_B 36 (_B 34 (_L WB) (_B 35 (_L WC) (_L (_p oD)))) (_B 37 (_L Wi) (_B 38 (_L (_p (_a oH oJ))) (_L We)))) (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))))))) (_C 15 (-1) (_C 7 0 (_C 16 1 (_J 27 (_V 8 0x22901280827021c011b011201080102) (_V 6 0x22910270123011b02120108)) (_C 12 (-2) (_J 27 (_V 15 0x18002aa622510234c1c01260a6fc065405f404c0940290012c0a3004b02864b03db02ca011000) (_V 14 0x6c02aa27233120601d431b2d190f17271393102c0c2c061f058e010300)) (_C 8 0 (_J 15 (_V 13 0x4b2b982a7c292c280123201d0f1a05150d134b0f3e074b010100) (_J 15 (_V 14 XJ) (_V 14 (iY XJ 40 0xc50000004d)))) (_J 34 (_Z 34 43) (_J 34 (_J 14 (_V 15 0x622b07800a9e308f1088050029d9619321741144113f012720ed40cd40672010a00) (_Z 14 43)) (_V 15 0x6c00a9e708e1889888300756864785c9c509c4f604960316018f81404702810600)))))) (_V 15 0x5902a807800a9e7494288cb880050029d961932178213f0128210b00cb0066f040a00)) (_J 33 (_C 5 (-1) (_J 15 (_J 31 (_C 0 0 (_C 3 0 (_C 12 (-1) (_V 4 0x42b082701110110) (_V 14 0x5202ab922a3e291f28f0271a21961f961e401d1e182915840932050200)) (_V 14 0x362a3e29f0270821401d1e180117321609151214320c200932060200)) (_V 14 0x1429782703214b1f181e201d0f1805150a14420f0f09030533010100)) (_V 15 0x78270f24032123200e292a1f201d0f1805150a142d0f0a0c0a0650010100)) (_J 15 (_J 14 (_J 31 (_V 14 0xf027961f2a1e401d1e180a15171403132e0f840e1e0906053e010200) (_V 14 0x328f027182496202a294e1f401d1e180d151a142e0f960efe010200)) (_V 15 0x328f0271824231e401d1e180d151a14200f7a0e070c07062b053e010200)) (_V 15 0xd02711243120601d091a0a191a180f152714c90f2c0c2c0662058e010300))) (_C 13 0 (_C 0 0 (_V 14 0x1b8a850a007802a7162634213d1e801d3c184b0c640935062f050e010400) (_J 31 (_J 15 (_V 14 0x222a0328f0270c21961f361e401d1e1807150e14960f240960010200) (_J 15 (_V 16 0x182914285027fc1f161e801d321a0a1833140113760f0c0d0c0c54057c010400) (_V 16 0x68290a28282701214e1f401d191a05181914ba0f120d120c220b36053e010200))) (_J 14 (_V 14 0x528782719240d2137201d2b341f201d0f183c0e050c050673010100) (_V 14 0x14290528782719240d21222b251f201d0f184b0e0a0b0f0541010100)))) (_V 16 0x6482a90528d02711243120601d131a1a180a1527142c0cc90a2c0662058e010300))) (_C 0 0 (_C 12 (-1) (_V 4 0x429082701110110) (_V 15 0x14c0aa684a00f002a7652101000a75e060a0540c4e58300478289960608053f0457010800)) (_C 12 0 (_J 31 (_J 15 (_V 14 0x1c292b2878270d214b1f011e201d0f18051707104b0f12094a010100) (_J 15 (_V 15 0x2429f02729241a217a1f401d1e180a170910430f070c07062b053e010200) (_V 15 0x5a02a737241321311f601d2d1805170a151414c90f2c0c2c0662055d010300))) (_J 14 (_V 15 0x5a02a7372413213120621f601d2d1805170a1514145d0e2c0c2c068e010300) (_V 14 0x5a02a72d240921362a551f601d2d180f151e14e10e17054e0493010300))) (_V 14 0x642910240d211720051e201d0f1a05150d0c13090d060c0536010100))))) 39 (_6 (_2 l Q) (_q t m R) (_q S o x.1) (_q x.2 T U.1) (_2 V W) (_q F wa wo) (_q H.2 s.1 s.2) (_q f.1 f.2 A) (_2 h3 B) (_q wd C we) (_q wr j.1 j.2) (_q I wg h4) (_q E G h5) (_q h6 h8 h9) (_q iX iX iX) (_q iX iX iX)) (by decide+kernel)
 have gp:0<g:=by omega
 have P (kn:k=r-w)(lg:g-D<=r+i)(vr:v=1->2<=r)(K:u=0)(O:0<n):
     75*c<=38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
  have N:=ny K O gp
  have sn:=sn K O gp
  simp[Z5.usl] at sn
  have ch:a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n:=by
   by_cases h:2*g+3*c<=r+i
   ·right;omega
   by_cases hp:a+2*g<=w+r
   ·left;omega
   exact(q gp (by omega) (by omega)).2.2
  have Q:0<=i:=Q0 ii
  have W:0<=b:=Q0 bn
  have h3:0<=v:=Q0 vn
  have h4:0<=1-i-v:=Q0 iv
  have h5:0<=e:=Q0 en
  have h6:0<=1-e:=Q0 eu
  have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
  have t:0<=a:=Q0 an
  have wn:0<=c:=Q0 cn
  have m:0<=a-4*c:=Q0 ca
  have o:0<=2*k-w-4*v+3*i-b-3*c:=Q0 M
  have T:0<=r-e:=Q1 er rn en eu
  have U:0<=c-2*(c/2)/\0<=1-c+2*(c/2):=Q0 cn
  have V:0<=k+i-3*c+2*(c/2):=Q0 ck
  have F:0<=2*k-w-4*v+3*i-b-4*c+2*(c/2):=Q0 M
  have wq:0<=r-3*c+c-2*(c/2)-e:=Q1 cr er en eu
  have s:0<=k+i-2*c-1\/0<=2*c-k-i:=Q0 ki
  have j:0<=y+2:=Q0 yl
  have G:0<=g-32:=Q4 ge gd
  have wt:0 <=-v\/0<=e-1:=Q1 ve vn iv ii
  have wu:0<=e-i:=Q4 no ge
  have J:0<=k-r+w/\0 <=-(k-r+w):=Q0 kn
  have ww:0<=r+i-g+D:=Q0 lg
  have wx:0<=3*k-r+3*i-4*v-b-3*c:=Q4 kn M
  have wy:0<=k+i-e:=by clear*-kn so bn vn ki er eu en rn;omega
  have wz:0<=k+i-3*v:=by clear*-kn so bn vn ki er eu en rn vr ii iv ve;omega
  have wA:0<=3*k-r+3*i-4*v-b-4*c+2*(c/2):=Q4 kn M
  have wB:0<=y-g+2*e\/0<=y-2*D+g-2*e:=Q0 N
  have wC:0<=D+1-n:=Q0 N
  have wD:0<=n-a-2*g+w+r\/0<=2*n-2*g-3*c+r+i:=Q0 ch
  have wE:0<=zh+e:=Q1 L K en eu
  have wF:0<=zh+5-n:=Q0 sn
  have wG:0<=g-n-e-1\/0<=zh+e-g+0:=Q4 sn gd
  have wH:0<=g-n-e-3\/0<=zh+e-g+4:=Q4 sn gd
  by_contra! d
  have l:0 <=-1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh):=Q0 d
  exact Hc 16 (_B 9 (_B 4 (_B 2 (_B 1 (_L k) (_L i)) (_B 3 (_L c) (_L r))) (_B 6 (_B 5 (_L e) (_L y)) (_B 7 (_L g) (_B 8 (_L w) (_L v))))) (_B 13 (_B 11 (_B 10 (_L D) (_L b)) (_B 12 (_L a) (_L (0:ℤ)))) (_B 15 (_B 14 (_L (c/2)) (_L zh)) (_B 16 (_L (0:ℤ)) (_B 17 (_L (0:ℤ)) (_L n)))))) (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L Wk) (_L (_p oJ))) (_B 3 (_L (_p sZ)) (_L (_p oA)))) (_B 6 (_B 5 (_L Wa) (_L Wb)) (_B 7 (_L (_p (_s lT oD))) (_B 8 (_L (_p (_a (_s (_n 1) oA) (_m 2 tR)))) (_L Wm))))) (_B 13 (_B 11 (_B 10 (_L (_p pI)) (_L Wn)) (_B 12 (_L Wt) (_L Wu))) (_B 15 (_B 14 (_L (_p qE)) (_L Wc)) (_B 16 (_L Wd) (_B 17 (_L Wj) (_L Wv)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L (_p (_s oD oJ))) (_L (_p (_a (_s oH lT) rM)))) (_B 21 (_L (_p (_g (_a (_s oH lT) rM)))) (_L (_p (_a (_s (_a lT oJ) oI) pR))))) (_B 24 (_B 23 (_L WD) (_L (_p oD))) (_B 25 (_L (_p (_s (_a oH oJ) oD))) (_B 26 (_L (_p (_s (_a oH oJ) (_m 3 qE)))) (_L WE))))) (_B 31 (_B 29 (_B 28 (_L Wi) (_L WF)) (_B 30 (_L (_p (_s (_a pR (_n 1)) DP))) (_L WG))) (_B 33 (_B 32 (_L (_p (_a Dl oD))) (_L (_p (_s (_a Dl (_n 5)) DP)))) (_B 34 (_L (jQ (_p (_s (_s (_s oI DP) oD) (_n 1))) (_p (_a (_s (_a Dl oD) oI) (_n 0))))) (_B 35 (_L (jQ (_p (_s (_s (_s oI DP) oD) (_n 3))) (_p (_a (_s (_a Dl oD) oI) (_n 4))))) (_L We))))))) (_J 30 (_V 15 0x8420a81f01880a78041029d01700a6d60524041903b103406a028901a80a14e410053c282e4011400) (_J 12 (_J 34 (_J 28 (_V 14 0x39239a224b20931e411d191c311936171b1305103909420308010500) (_V 14 0x2c2352222d20621e451d0f1c52171a130310310f2c0945032c010300)) (_J 28 (_J 33 (_V 14 0x19234b22af215d1e0b1d191c31191b16361505103909050508010500) (_V 14 0x4b21191c5d1b1b1a311941150510440b1e0a39090b070e065a010500)) (_J 33 (_J 17 (_V 14 0x1230f220f21131e171d051c051447110110290c010940030c010100) (_V 14 0x39234b22b321931e731d191c31191b13681105103909420308010500)) (_V 15 0x4b21121e241d191c191b141a311907164f150510320b1e0a39093a010500)))) (_J 33 (_V 8 0x221011e011701160112040d030c0109) (_J 28 (_V 14 0xb4213c1c991a87189c150c1001400a30041c28b480ae10926081606d8010c00) (_V 15 0xf021091e121d501ccc1a0b18015e0a5440433c33942c642804b0289470589011000))))) 36 (_6 (_2 l Q) (_2 t wn) (_2 m o) (_q T U.2 V) (_2 W F) (_2 wq s) (_2 h3 j) (_q h4 G wt) (_2 wu J.1) (_2 J.2 ww) (_2 wx h5) (_q wy wz wA) (_2 h6 wB) (_2 wC wD) (_2 wE wF) (_q wG wH h9)) (by decide+kernel)
 rcases ht with ⟨gr,wl,fd,wf,wc⟩|⟨kn,lg,vr,K,O,wL⟩|⟨wm,wv,wp,va⟩
 ·by_cases wk:2*g+3*c<=r+i\/a+2*g<=w+r
  case neg=>
   obtain⟨K,O,_⟩:=q gp (by omega) (by omega)
   have wI:=ny K O gp
   exact P (Q2 K ord wJ) (Q1 gr ii wI O) (Q4 ge gr) K O
  have ne:=wk
  have Q:0<=i:=Q0 ii
  have W:0<=b:=Q0 bn
  have h3:0<=v:=Q0 vn
  have h4:0<=1-i-v:=Q0 iv
  have h6:0<=1-e:=Q0 eu
  have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
  have m:0<=a-4*c:=Q0 ca
  have R:0<=k+i-2*c:=Q0 ck
  have S:0<=r-3*c:=Q0 cr
  have o:0<=2*k-w-4*v+3*i-b-3*c:=Q0 M
  have wb:0<=D+1:=Q0 lo
  have f:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=Q3 lo p ord zd en eu
  have A:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=Q1 yl p ord zd
  have B:0<=y+2:=Q0 yl
  have C:0<=zh+5:=Q1 L p ord zd
  have j:0<=g-32:=Q4 ge gd
  have wh:0<=r-g:=Q0 gr
  have E:0<=w+r-2*g\/0<=r+i-2*g:=Q0 wl
  have J:0<=r+i-2*g-3*c\/0<=w+r-a-2*g\/0<=D+1-a-2*g+w+r\/0<=2*D+2-2*g+r+i-3*c:=Q0 ne
  by_contra! d
  have l:0 <=-1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh):=Q0 d
  exact Hc 16 (_B 7 (_B 3 (_B 1 (_L k) (_B 2 (_L i) (_L c))) (_B 5 (_B 4 (_L r) (_L e)) (_B 6 (_L y) (_L g)))) (_B 11 (_B 9 (_B 8 (_L w) (_L v)) (_B 10 (_L D) (_L b))) (_B 13 (_B 12 (_L a) (_L ((k-r+w+e)/4))) (_B 14 (_L (0:ℤ)) (_L zh))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L Wk) (_L (_p oJ))) (_B 3 (_L Wa) (_B 4 (_L Wl) (_L (_p (_s lT (_m 3 oA))))))) (_B 7 (_B 6 (_L Wb) (_L (_p pI))) (_B 8 (_L (_p (_a pR (_n 1)))) (_B 9 (_L Wf) (_L Wg))))) (_B 15 (_B 12 (_B 11 (_L Wh) (_L (_p qE))) (_B 13 (_L Wc) (_B 14 (_L (_p (_a Dl (_n 5)))) (_L Wj)))) (_B 18 (_B 16 (_L Wd) (_B 17 (_L (_p (_s lT oI))) (_L (jQ (_p (_s (_a rM lT) (_m 2 oI))) (_p (_s (_a lT oJ) (_m 2 oI))))))) (_B 19 (_L (jQ (_p (_s (_s (_a lT oJ) (_m 2 oI)) (_m 3 oA))) (jQ (_p (_s (_s (_a rM lT) sZ) (_m 2 oI))) (jQ (_p (_a (_a (_s (_s (_a pR (_n 1)) sZ) (_m 2 oI)) rM) lT)) (_p (_s (_a (_a (_s (_a (_m 2 pR) (_n 2)) (_m 2 oI)) lT) oJ) (_m 3 oA))))))) (_B 20 (_L Wi) (_L We)))))) (_J 17 (_J 18 (_V 13 0x401487129911c00eb40d3c0a8a091208e106a105060354010c00) (_J 18 (_V 14 0x912111116100a0e1e0d020b0a0a1409060726062605090224010200) (_J 18 (_V 15 0x613121222112c10140e3c0d030c040b110a22094c064c05120248010400) (_V 13 0x11414130d121a110910170e1e0d0a0c020b2606250517010200)))) (_V 13 0x861101320a3d30396834782914242420901890142812700c05982810600)) 21 (_6 l Q m (_2 R S) o W wb (_2 f.1 f.2) A h3 B (_2 C j) h4 (_2 wh E) J (_2 h6 h9)) (by decide+kernel)
 ·exact P kn (Q0 lg) vr K O
 ·have Q:0<=i:=Q0 ii
  have W:0<=b:=Q0 bn
  have h3:0<=v:=Q0 vn
  have h4:0<=1-i-v:=Q0 iv
  have h5:0<=e:=Q0 en
  have h6:0<=1-e:=Q0 eu
  have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
  have t:0<=a:=Q0 an
  have m:0<=a-4*c:=Q0 ca
  have o:0<=2*k-w-4*v+3*i-b-3*c:=Q0 M
  have x:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 er
  have wa:0 <=-c\/0 <=-v:=Q0 cv
  have H:0<=(k-r+w+e)-4*((k-r+w+e)/4)/\0<=1-(k-r+w+e)+4*((k-r+w+e)/4):=Q2 p ord zd
  have s:0<=(k-r+w+e)-8*((k-r+w+e)/8)/\0<=5-(k-r+w+e)+8*((k-r+w+e)/8):=Q2 p ord zd
  have wb:0<=D+1:=Q0 lo
  have f:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=Q3 lo p ord zd en eu
  have A:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=Q1 yl p ord zd
  have B:0<=y+2:=Q0 yl
  have wd:0<=zh+(k-r+w+e)-8*((k-r+w+e)/8):=Q2 L ord zd
  have C:0<=zh+5:=Q1 L p ord zd
  have we:0<=zh+(k-r+w+e)-4*((k-r+w+e)/4)+4:=Q1 L p ord zd
  have j:0<=g-32:=Q4 ge gd
  have I:0<=g-32*(g/32)/\0 <=-(g-32*(g/32)):=Q0 gd
  have ws:0 <=-v\/0<=e-1:=Q1 ve vn iv ii
  have wg:0<=e-i:=Q4 no ge
  have wh:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=Q0 wm
  have E:0<=2*r+i-4*v-w:=Q0 wv
  have G:0<=4*g+4*r-2*e+5*i+2-5*w:=Q0 wp
  by_contra! d
  have l:0 <=-1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh):=Q0 d
  exact Hc 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L k) (_L i)) (_B 3 (_L c) (_L r))) (_B 6 (_B 5 (_L e) (_L y)) (_B 7 (_L g) (_B 8 (_L w) (_L v))))) (_B 14 (_B 11 (_B 10 (_L D) (_L b)) (_B 12 (_L a) (_B 13 (_L ((k-r+w+e)/4)) (_L (0:ℤ))))) (_B 16 (_B 15 (_L zh) (_L ((k-r+w+e)/8))) (_B 17 (_L ((r-e)/2)) (_B 18 (_L (0:ℤ)) (_L (g/32))))))) (_B 24 (_B 12 (_B 6 (_B 3 (_B 1 (_L Wk) (_B 2 (_L (_p oJ)) (_L (_p sZ)))) (_B 4 (_L Wa) (_B 5 (_L Wb) (_L Wq)))) (_B 9 (_B 7 (_L Wr) (_B 8 (_L (_p pI)) (_L Wo))) (_B 10 (_L (_p (_s (_a (_a (_s oH lT) rM) oD) (_m 4 rX)))) (_B 11 (_L Ws) (_L Ww))))) (_B 18 (_B 15 (_B 13 (_L (_p (_a pR (_n 1)))) (_B 14 (_L Wf) (_L Wg))) (_B 16 (_L Wh) (_B 17 (_L (_p qE)) (_L Wc)))) (_B 21 (_B 19 (_L Wx) (_B 20 (_L (_p (_a Dl (_n 5)))) (_L Wy))) (_B 22 (_L Wj) (_B 23 (_L (_p (_s oI (_m 32 DO)))) (_L (_p (_g (_s oI (_m 32 DO)))))))))) (_B 36 (_B 30 (_B 27 (_B 25 (_L Wv) (_B 26 (_L (_p (_s oD oJ))) (_L Wd))) (_B 28 (_L (_p (_a (_s (_s rM (_m 2 oI)) sZ) lT))) (_B 29 (_L (_p (_s (_s (_a (_m 2 lT) oJ) (_m 4 qE)) rM))) (_L WH)))) (_B 33 (_B 31 (_L (_p oD)) (_B 32 (_L Wi) (_L We))) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0))))) (_B 42 (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0)))) (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))))))) (_C 12 7 (_V 15 0x1600a8406a02a001880a6e405404b02935811c4100c0f700e940c01a80a1c05dc2831102e4011400) (_C 15 3 (_V 4 0x8220421010b0109) (_C 16 11 (_C 15 4 (_V 12 0x10240a230120031f031b031a06150710020b010705060302) (_C 6 33 (_C 18 1 (_C 2 0 (_C 7 43 (_C 12 10 (_V 16 0x6100aa425802a401880a6e405404b02926411c410700e940c01140a2806a028701a80a10e40c053c282e4011400) (_C 16 10 (_V 15 0x3b80aa809802a9029c0a7c04b029c7c1b78153c1403840a40503cd030d02407702864b0331020400) (_V 16 0x1880aa809e02a93828017d0a9c80002a64d1c01000a5de050a03ca838f831241f1015241004c02810800))) (_V 17 0xba02a803930a9eb0002a60a100a90a08e60766c701580297261401420a49e03c049c28e110d01270a1c5018049c2841800)) (_V 16 0x8482a7d623381f121d9b1b4e150f143c130510190f410e5f076b065f049b030500)) (_V 3 0x202601250116)) (_C 18 1 (_V 3 0x202601250117) (_V 10 0xc0261223071f011d051b051a0616051009060502)))) (_C 7 40 (_C 12 8 (_V 16 0x6100a9425802a201880a6e405404b02926411c410ba0e4a0d01140a2806a028701a80a10e40c053c282e4011400) (_J 24 (_C 5 (-1) (_V 15 0x472604c00a9407d82a402b40a8e586c09602982c1578146f0f470e210d015a0a16580c09602810800) (_C 6 32 (_V 16 0x6a27372603100a9404482a402a20a8dec6c05f4298a514380e570d6f0701510a15bc11ec0c07b02810b00) (_V 13 0x5c02a702600a9406a02a4f41ff81b012c0a60f050503cd0352c0eb40804b02810400))) (_C 5 (-1) (_C 9 (-1) (_V 5 0x22701260218010f020e) (_C 8 0 (_V 16 0x5a82a84e27112602e00a9404982a401d00a8c307d806d6850bc3c581fa0145811800c06002810600) (_C 0 21 (_V 10 0x6290e280126082504230220061a010f02070205) (_J 8 (_C 18 1 (_V 15 0x68a4349cc08c10002aa331a0e1820170f13051139080607180506046c010100) (_V 16 0xd09c06402a501260a9084002aa1a208c1fc41bc41a01080a58f050503c681d2c0de40806882810400)) (_Z 8 40))))) (_C 6 32 (_V 16 0x3027142620258023281b0c1a44183c14340e4807400548041503130260010400) (_V 15 0x1100a9d409880971090062029b2818d8141813d00e012c0a1c04b02844b03013d0a0804b02811000))))) (_C 0 20 (_C 1 0 (_V 6 0x32602250124012004100107) (_C 18 1 (_V 18 0x93002a703250a980a782a302200a89746de46804e029901260a5cb451c04d10492c3f0c3bec1c053c285fb045d030f00) (_V 16 0x8002a716250520181b0c1a0319101603140c133910050f0d0e1e07190418020100))) (_C 12 8 (_V 16 0x4500a999894e49016802a2b520c01bb4123c11180e840cfc0ae1072c04c003e1010c00) (_C 16 12 (_C 12 9 (_V 6 0x428022701250124010a0106) (_C 15 4 (_V 4 0x8290428010b0109) (_C 18 1 (_V 17 0x24c00aa808802a9029e0a8dd479746de46804982979d1344124b11c30cfb07014f0a17ec11740c07b42810f00) (_V 10 0xc02a1227071f011d051b051a0616051009060502)))) (_C 6 33 (_V 16 0x16a0aa009e82a7202679248d1e4b1bf0135011080dc80c012c0a1c04f4285012c0a112c0c04b02811000) (_C 18 1 (_V 3 0x202901280117) (_C 7 84 (_V 15 0x58a810002a9301b20161e1302100a0f140e060c260726040903270224010200) (_C 12 20 (_V 15 0x1b2a602b3a20301b2d130f113310060e210c120a45070b04300312010300) (_C 3 42 (_V 15 0x362a662c2e203f1c301b091909142413ff100f0f270e39070b0430030300) (_C 0 42 (_V 14 0x2d2d212c242b4020301b12141b134b100f0f270e4b070b0430030300) (_C 18 2 (_C 7 85 (_C 8 0 (_V 14 0xb530372f5c2d182c301b2d130f0f1e0e090c0b070b043003c0010300) (_V 14 0x32a33302e200c1c301b2d130f0f1e0e090c39070b0430032a010300)) (_V 15 0x44bc17002ae272c091b2e171e1302100a0f140e060c26072604090324010200)) (_V 16 0x3000ab85874056029b1816010e0a4c58444841103e20398830055828701560a11440c041c282d6011200))))))))))))))) 33 (_6 (_q l Q t) (_q m o x.1) (_q x.2 W wa) (_q H.1 H.2 s.2) (_q wb f.1 f.2) (_q A h3 B) (_q wd C we) (_q j I.1 I.2) (_q ws wg h4) (_q wh.1 E G) (_q h5 h6 h9) (_q iX iX iX) (_q iX iX iX) (_q iX iX iX) (_q iX iX iX) (_4 iX iX iX iX)) (by decide+kernel)
lemma hHR(ft:Frame 5 0 i b v k r e w g a z u n D)
 (C:(e+u)%4<=1)(M: -2*((e+u)%2)<=y)
 (ny:u=0->0<n->0<g->n-n%2<=D/\D-8<=y/\(g-2*e<=y\/2*D-g+2*e<=y))
 (no:0<g->i<=e)(G:4*c+c%2<=a)(cn:0<=c)(ck:2*c+c%2<=k+i)(K:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r)(cv:c=0\/v=0)
 (wh:ads i v k r e w g a)
 (p:0<g->r+i<2*g+3*c->w+r<a+2*g->u=0/\0<n /\
   (a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n))
 (wq:g=0->i+v>0->e=0)
 (zr:Z5.usl true (e+u) (zh+(e+u)))
 (sn:u=0->0<n->0<g->Z5.usl true (e+n) (zh+e)):
 1003*c<=359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=wh.shift
 have three:=wh.three
 have large:=wh.large
 simp[Z5.usl] at zr
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,wW,ve,ht⟩
 ·have N:0<=i:=Q0 ii
  have h1:0<=i-b:=Q0 bi
  have R:0<=b:=Q0 bn
  have h3:0<=v:=Q0 vn
  have h4:0<=1-i-v:=Q0 iv
  have h5:0<=e:=Q0 en
  have h6:0<=1-e:=Q0 eu
  have q:0<=a:=Q0 an
  have m:0<=a-4*c:=Q0 G
  have O:0<=k+i-2*c:=Q0 ck
  have ws:0<=r-3*c:=Q0 cr
  have o:0<=2*k-w-4*v+3*i-b-3*c:=Q0 K
  have wt:0<=r-e:=Q1 er rn en eu
  have P:0<=c-2*(c/2)/\0<=1-c+2*(c/2):=Q0 cn
  have Q:0<=k+i-3*c+2*(c/2):=Q0 ck
  have S:0<=2*k-w-4*v+3*i-b-4*c+2*(c/2):=Q0 K
  have T:0<=2*(c/2)-c\/0<=c-2*(c/2)-1:=Q0 cn
  have U:0<=r-3*c+c-2*(c/2)-e:=Q1 cr er en eu
  have V:0<=r-3*c+e-c+2*(c/2):=Q1 cr er en eu
  have W:0<=k+i-2*c-1\/0<=2*c-k-i:=Q0 ki
  have j:0 <=-c\/0 <=-v:=Q0 cv
  have s:0 <=-c\/0<=r-4\/0<=e-1:=Q1 cr er en eu
  have wa:0<=(k-r+w+e)-4*((k-r+w+e)/4)/\0<=1-(k-r+w+e)+4*((k-r+w+e)/4):=Q2 C ord zd
  have wx:0<=D+1:=Q0 lo
  have H:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=Q3 lo C ord zd en eu
  have t:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=Q1 M C ord zd
  have wb:0<=y+2:=Q0 M
  have wy:0 <=-(k-r+w+e)+4*((k-r+w+e)/4)\/0<=1-(k-r+w+e)+8*((k-r+w+e)/8):=Q1 zr C ord zd
  have wz:0<=4*((k-r+w+e)/4)-8*((k-r+w+e)/8)/\0<=4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8):=Q2 C ord zd
  have x:0<=k-a-2*g+2*w\/0<=2*k-r+2*w:=Q0 shift
  have A:0<=g/\0 <=-(g):=Q0 g0
  have wl:0<=r+i-w:=Q0 wi
  have B:0 <=-v\/0<=r-2/\0 <=-w:=Q1 z3 vn iv ii
  have wd:0<=D+k-r+w\/0<=D-k+r-w:=Q0 zl
  have we:0 <=-v\/0<=k-1+2*w/\0<=1-k-2*w\/0<=2*k-2-r+2*w:=by clear*-three g0 vn iv ii;omega
  have wg:0 <=-i-v\/0 <=-e:=Q1 wq g0 ii vn
  by_contra! f
  have l:0 <=-1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c):=Q0 f
  exact Hc 19 (_B 8 (_B 4 (_B 2 (_B 1 (_L k) (_L i)) (_B 3 (_L c) (_L r))) (_B 6 (_B 5 (_L e) (_L y)) (_B 7 (_L g) (_L w)))) (_B 12 (_B 10 (_B 9 (_L v) (_L D)) (_B 11 (_L b) (_L a))) (_B 14 (_B 13 (_L ((k-r+w+e)/4)) (_L (c/2))) (_B 15 (_L (0:ℤ)) (_L ((k-r+w+e)/8)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L Wp) (_L (_p oJ))) (_B 3 (_L (_p (_s oJ pI))) (_B 4 (_L (_p sZ)) (_L Wa)))) (_B 7 (_B 6 (_L Wl) (_L (_p (_s lT (_m 3 oA))))) (_B 8 (_L Wb) (_B 9 (_L (_p (_s lT oD))) (_L (_p (_s oA (_m 2 tR)))))))) (_B 15 (_B 12 (_B 11 (_L Wm) (_L (_p pI))) (_B 13 (_L Wn) (_B 14 (_L WI) (_L Wt)))) (_B 17 (_B 16 (_L WJ) (_L Wu)) (_B 18 (_L Wo) (_B 19 (_L (_p qE)) (_L (jQ (_p (_g oA)) (jQ (_p (_s lT (_n 4))) (_p (_s oD (_n 1))))))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L Ws) (_L (_p (_a pR (_n 1))))) (_B 23 (_L Wf) (_B 24 (_L Wg) (_L Wh)))) (_B 27 (_B 26 (_L Wc) (_L WK)) (_B 28 (_L (_p (_s (_m 4 rX) (_m 8 tP)))) (_B 29 (_L Wz) (_L Wd))))) (_B 35 (_B 32 (_B 31 (_L (_p (_g oI))) (_L (_p (_s (_a lT oJ) rM)))) (_B 33 (_L WA) (_B 34 (_L WB) (_L WC)))) (_B 38 (_B 36 (_L (jQ (_p (_s (_g oJ) qE)) (_p (_g oD)))) (_B 37 (_L (_p oD)) (_L Wi))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_J 16 (_J 32 (_C 3 0 (_V 13 0x522604840a82207c06d829eed192b187a17241602ce0a42f818050028296010200) (_C 7 0 (_V 13 0x2209cd89812102a001b60a7bb464ac61e85c90580b38290be0601400a0804782810200) (_J 13 (_J 19 (_V 13 0x1b09812102a0881f01b60a7bb464ac61585d205408e829302ce0a40050028296010200) (_J 19 (_C 12 0 (_V 14 0x3300aa01b182a002910a7806902994a17a31582140d1305010a42543e54240780282e1010300) (_V 14 0x3b002a8d0204e1f0a440a78149c29901690a6378580b5829501440a3c1f5828e06920a33b80828582810c00)) (_V 14 0xa602a00d1f01b60a7b24653c62785c04bc29301d80a439c39b035ec33140804442810200))) (_C 12 0 (_V 14 0xac280d2701aa0a836c79e86448613c5c05182904f0f750d260c7a0264010100) (_V 14 0xec00aa34081387c291029e02de0a640ec829803b40a5c0e3428f058d0a38124828d06920a33b80828582810c00))))) (_J 17 (_C 8 0 (_V 13 0x4840a9e209bd08006d829eed192b187a172416023a0a440b3829001400a0804782810200) (_J 33 (_V 13 0x7325df21024d0a800a4429e1a1d019d0a641c60385c1b0029101ab0a1cd4080a982810300) (_J 35 (_V 3 0x12701230101) (_J 34 (_Z 34 39) (_J 34 (_V 12 0x1c89cac8d70893c84ac836c7a306407902910d0bad078f010100) (_V 12 0x8123e622ed2101670a800a4429e1a1d01a40a641b0029101ab0a1cd4080a982810300)))))) (_V 13 0x22098d88006d829eed192b187a17241604840a440b38290be0601400a0804782810200))) (_C 12 (-1) (_J 28 (_V 13 0x1e802a6521e018d0a7008c0299013c0a580c9029402420a1c05cc28501800a10340cf80807842810400) (_J 17 (_V 13 0x28102a6018d0a9006d829e018d0a7004602999e16031f0a5012342910d1001210a1c7c0806dc2810200) (_C 15 (-1) (_J 26 (_V 14 0xe602a602910a783470146c29a01a40a63b4581b18291880e880a0d0604790a140780282e1010300) (_V 15 0xe600a9c148829e1a1c01cc0a680d20299ed17ed160d8c0a47283f28258018280828503c00a0807082810600)) (_V 3 0x8270426011b)))) (_V 13 0x43502a602910a780690298ed160d3e0a482a5c29005960a38140428c03210a2e542834200b042810300))) 38 (_6 (_2 l N) (_q h1 q m) (_2 O ws) (_q o wt P.1) (_2 Q R) (_q S T U) (_2 V W) (_q j h3 s) (_2 wa.2 wx) (_q H.1 H.2 t) (_2 wb wy) (_q wz.1 x h4) (_2 A.2 wl) (_q B wd we) (_q wg h5 h6) (_q iX iX iX)) (by decide+kernel)
 have gp:0<g:=by omega
 have L (kn:k=r-w)(lg:g-D<=r+i)(vr:v=1->2<=r)(I:u=0)(E:0<n):
     1003*c<=359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
  have d:=ny I E gp
  have sn:=sn I E gp
  simp[Z5.usl] at sn
  have ch:a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n:=by
   by_cases h:2*g+3*c<=r+i
   ·right;omega
   by_cases hp:a+2*g<=w+r
   ·left;omega
   exact(p gp (by omega) (by omega)).2.2
  have wj:g=32*(g/32):=Q0 gd
  have N:0<=i:=Q0 ii
  have h1:0<=i-b:=Q0 bi
  have R:0<=b:=Q0 bn
  have h3:0<=v:=Q0 vn
  have h4:0<=1-i-v:=Q0 iv
  have h5:0<=e:=Q0 en
  have h6:0<=1-e:=Q0 eu
  have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
  have q:0<=a:=Q0 an
  have wr:0<=c:=Q0 cn
  have m:0<=a-4*c:=Q0 G
  have o:0<=2*k-w-4*v+3*i-b-3*c:=Q0 K
  have wk:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 er
  have P:0<=c-2*(c/2)/\0<=1-c+2*(c/2):=Q0 cn
  have Q:0<=k+i-3*c+2*(c/2):=Q0 ck
  have S:0<=2*k-w-4*v+3*i-b-4*c+2*(c/2):=Q0 K
  have T:0<=2*(c/2)-c\/0<=c-2*(c/2)-1:=Q0 cn
  have U:0<=r-3*c+c-2*(c/2)-e:=Q1 cr er en eu
  have V:0<=r-3*c+e-c+2*(c/2):=Q1 cr er en eu
  have W:0<=k+i-2*c-1\/0<=2*c-k-i:=Q0 ki
  have j:0 <=-c\/0 <=-v:=Q0 cv
  have wb:0<=y+2:=Q0 M
  have A:0<=g-32:=Q4 ge gd
  have wl:0<=g-32*(g/32)/\0 <=-(g-32*(g/32)):=Q0 gd
  have wA:0 <=-v\/0<=e-1:=Q1 ve vn iv ii
  have B:0<=e-i:=Q4 no ge
  have wn:0<=k-r+w/\0 <=-(k-r+w):=Q0 kn
  have wd:0<=r+i-g+D:=Q0 lg
  have we:0 <=-v\/0<=r-2:=Q1 vr vn iv ii
  have wB:0<=3*k-r+3*i-4*v-b-3*c:=Q4 kn K
  have wg:0<=k+i-e:=by clear*-kn so bn vn ki er eu en rn;omega
  have wC:0<=k+i-3*v:=by clear*-kn so bn vn ki er eu en rn vr ii iv ve;omega
  have wD:0<=y+2*e:=Q1 M I en eu
  have wE:0 <=-v\/0<=v-1:=Q0 vn
  have wF:0 <=-e\/0<=e-1:=Q0 en
  have wG:0 <=-i\/0<=i-1:=Q0 ii
  have wH:0<=3*k-r+3*i-4*v-b-4*c+2*(c/2):=Q4 kn K
  have wI:0<=r+i-3*c-2\/0<=D-g\/0<=D+1-2*g+w+r-4*c:=Q1 ch G d gd
  have wJ:0<=y-D+8:=Q0 d
  have wK:0<=y-g+2*e\/0<=y-2*D+g-2*e:=Q0 d
  have wL:0<=D+1-n:=Q0 d
  have wM:0<=D-2*(n/2):=Q0 d
  have wN:0<=n-2*(n/2)/\0<=1-n+2*(n/2):=Q0 E
  have wO:0<=n-a-2*g+w+r\/0<=2*n-2*g-3*c+r+i:=Q0 ch
  have wP:0<=D+1-2*g+w+r-4*c\/0<=2*D+2-2*g+r+i-3*c:=Q2 ch G d
  have wQ:0<=D+1-2*g+w+r-4*c\/0<=r+i-3*c-6\/0<=D-g+2:=Q1 ch G d gd
  have wR:0<=D+1-2*g+w+r-4*c\/0<=r+i-3*c-10\/0<=D-g+4:=Q1 ch G d gd
  have wS:0<=D+1-2*g+w+r-4*c\/0<=r+i-3*c-18\/0<=D-g+8:=Q1 ch G d gd
  have wo:0<=n+e-8*((n+e)/8)/\0<=7-n-e+8*((n+e)/8):=Q0 E
  have wT:0<=e-1\/0<=2*(n/2)-n\/0<=1-n-e+8*((n+e)/8):=Q2 sn en eu
  have wU:0<=D-g\/0<=g-n-2\/0<=e-1:=by clear*-sn gd d en eu;omega
  by_contra! f
  have l:0 <=-1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c):=Q0 f
  exact Hc 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L k) (_L i)) (_B 3 (_L c) (_B 4 (_L r) (_L e)))) (_B 7 (_B 6 (_L y) (_L g)) (_B 8 (_L w) (_B 9 (_L v) (_L D))))) (_B 15 (_B 12 (_B 11 (_L b) (_L a)) (_B 13 (_L (0:ℤ)) (_B 14 (_L (c/2)) (_L (0:ℤ))))) (_B 18 (_B 16 (_L (0:ℤ)) (_B 17 (_L ((r-e)/2)) (_L n))) (_B 19 (_L (g/32)) (_B 20 (_L (n/2)) (_L ((n+e)/8))))))) (_B 34 (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L Wp) (_L (jJ oI (_m 32 DO)))) (_B 3 (_L (jJ (_m 32 DO) oI)) (_L (_p oJ)))) (_B 6 (_B 5 (_L (_p (_s oJ pI))) (_L (_p sZ))) (_B 7 (_L (_p oA)) (_L Wa)))) (_B 12 (_B 10 (_B 9 (_L Wb) (_L Wq)) (_B 11 (_L Wr) (_L (_p (_s oA (_m 2 tR)))))) (_B 14 (_B 13 (_L Wm) (_L (_p pI))) (_B 15 (_L Wn) (_B 16 (_L WI) (_L Wt)))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L WJ) (_L Wu)) (_B 20 (_L Wo) (_L (_p qE)))) (_B 23 (_B 22 (_L Wc) (_L Wd)) (_B 24 (_L Wj) (_L Wv)))) (_B 29 (_B 27 (_B 26 (_L (_p (_s oD oJ))) (_L (_p (_a (_s oH lT) rM)))) (_B 28 (_L (_p (_g (_a (_s oH lT) rM)))) (_L (_p (_a (_s (_a lT oJ) oI) pR))))) (_B 31 (_B 30 (_L (jQ (_p (_g qE)) (_p (_s lT (_n 2))))) (_L WD)) (_B 32 (_L (_p (_s (_a oH oJ) oD))) (_B 33 (_L (_p oD)) (_L (_p (_s (_a oH oJ) (_m 3 qE)))))))))) (_B 51 (_B 42 (_B 38 (_B 36 (_B 35 (_L (_p (_a oW (_m 2 oD)))) (_L (jQ (_p (_g qE)) (_p (_s qE (_n 1)))))) (_B 37 (_L (jQ (_p (_g oD)) (_p (_s oD (_n 1))))) (_L (jQ (_p (_g oJ)) (_p (_s oJ (_n 1))))))) (_B 40 (_B 39 (_L WE) (_L (jQ (_p (_s (_s (_a lT oJ) (_m 3 oA)) (_n 2))) (jQ (_p (_s pR oI)) (_p (_s (_a (_a (_s (_a pR (_n 1)) (_m 2 oI)) rM) lT) (_m 4 oA))))))) (_B 41 (_L (_p (_a (_s oW pR) (_n 8)))) (_L WF)))) (_B 46 (_B 44 (_B 43 (_L Wi) (_L (_p (_s (_a pR (_n 1)) DP)))) (_B 45 (_L (_p (_s pR (_m 2 FS)))) (_L (_p (_a (_s (_n 1) DP) (_m 2 FS)))))) (_B 48 (_B 47 (_L WG) (_L (jQ (_p (_s (_a (_a (_s (_a pR (_n 1)) (_m 2 oI)) rM) lT) (_m 4 oA))) (_p (_s (_a (_a (_s (_a (_m 2 pR) (_n 2)) (_m 2 oI)) lT) oJ) (_m 3 oA)))))) (_B 49 (_L (jQ (_p (_s (_a (_a (_s (_a pR (_n 1)) (_m 2 oI)) rM) lT) (_m 4 oA))) (jQ (_p (_s (_s (_a lT oJ) (_m 3 oA)) (_n 6))) (_p (_a (_s pR oI) (_n 2)))))) (_B 50 (_L (jQ (_p (_s (_a (_a (_s (_a pR (_n 1)) (_m 2 oI)) rM) lT) (_m 4 oA))) (jQ (_p (_s (_s (_a lT oJ) (_m 3 oA)) (_n 10))) (_p (_a (_s pR oI) (_n 4)))))) (_L (jQ (_p (_s (_a (_a (_s (_a pR (_n 1)) (_m 2 oI)) rM) lT) (_m 4 oA))) (jQ (_p (_s (_s (_a lT oJ) (_m 3 oA)) (_n 18))) (_p (_a (_s pR oI) (_n 8))))))))))) (_B 59 (_B 55 (_B 53 (_B 52 (_L (_p (_s (_a DP oD) (_m 8 HU)))) (_L (_p (_a (_s (_s (_n 7) DP) oD) (_m 8 HU))))) (_B 54 (_L (jQ (_p (_s oD (_n 1))) (jQ (_p (_s (_m 2 FS) DP)) (_p (_a (_s (_s (_n 1) DP) oD) (_m 8 HU)))))) (_L (jQ (_p (_s pR oI)) (jQ (_p (_s (_s oI DP) (_n 2))) (_p (_s oD (_n 1)))))))) (_B 57 (_B 56 (_L We) (_L _0)) (_B 58 (_L _0) (_L _0)))) (_B 63 (_B 61 (_B 60 (_L _0) (_L _0)) (_B 62 (_L _0) (_L _0))) (_B 65 (_B 64 (_L _0) (_L _0)) (_B 66 (_L _0) (_B 67 (_L _0) (_L _0)))))))) (_J 41 (_J 15 (_J 18 (_J 29 (_J 46 (_V 14 _h1) (_V 13 0x1c0bb80ac0e902aa01a40aa41b1829d0d1ccc1b05010a489440943c078028464030300)) (_C 16 0 (_V 4 0x238012a011d010a) (_J 19 (_V 12 0x12102b8040d0aa80af02a91a21016b0a78062c29c0b5a0a4c090828901540a2184100aac2830500) (_J 46 (_V 14 _h1) (_V 14 0xd0e3b4b807682ab073b0aa80d202a901980a6c36302930a020a48f440f43c68240f00284d5030600))))) (_J 39 (_V 8 TP) (_J 39 (_V 12 0x1180aa6789c06142a60d1f03b00a500b7829202790a41b03e203b343407582830200) (_V 12 0x78c2aacd294b28e9270d1f0b1be91701140a5098340598288ed030200)))) (_J 46 (_V 14 _h1) (_J 19 (_J 29 (_V 12 0x230a4050c29f01de0a753c70ac6c0d98293360f190e1d0c870415030100) (_V 12 0x193c2aa02bc0aa405ac2a61a2102420a74062c29c0b5a0a4c0afc28f01540a3984100aac2830500)) (_V 13 0x702ee02b03a40aa806902a90d1ccc1b06c60a4c9440137028f05010a30078028464030300)))) (_J 15 (_J 18 (_J 46 (_E (_s lT (_m 3 oA)) 33 (_V 14 0x1fa02b80a440ab829102ab02040aa81a402a8035c0a6c29102970d480a500a6028d0a180a2028742872705c0030c00) (_J 36 (_V 14 0x298e014882ae05220aac05b82a80c480a9014882a2101e06700a538834214828804fb0a1c9c1417882830c00) (_C 16 16 (_V 5 0x2390138012a010a0306) (_E (_s (_a oH oJ) (_m 2 oA)) 11 (_V 5 0x33a0138011e0414010d) (_E (_s (_s (_a (_s (_s (_m 2 oH) rM) (_m 3 oA)) (_m 3 oJ)) pI) (_m 4 qE)) 0 (_J 35 (_E (_s pR oI) (-27) (_E (_s FS (_m 16 DO)) (-14) (_E (_s HU (_m 4 DO)) (-5) (_V 16 _h3) (_C 16 17 (_V 17 0x5d00ae814202bf01e80af404102b702300abbd0b404f02ab03300aa813e02a3023c0a6c08c029502840a28040c287012d0a1405f02840400f402) (_C 7 24 (_V 10 0x23b033a0340023f01240823011a010902040103) (_E (_s (_a oH oJ) (_m 2 oA)) 12 (_J 37 (_C 13 0 (_V 7 0x2420241014001250414010e010d) (_C 18 1 (_V 16 0x308e81e802c31a424f2e4f2b2b2aa2232b1b8c150d0b68084f073804640301003d01) (_V 16 0x1b600b0c690807e82c1db2edb2b2b2a8c28611e03be0a538034342c047c288db0710030100db02))) (_V 15 0x2ace8d0fc0a442ae02910aafa0aadca00bc42a5311b02910a540950294380d1a0903f80a200a442870600)) (_C 18 1 (_V 15 0x16e00b0809182c10d37ed2eed2b812a01e60a8e046c0690295012b0a23b41ea01004b02830300b701) (_V 16 (iY _h3 183 0x1b9c028512c487137006061200e8184800a1ab2000849f00046e5e188fec7))))))) (_V 4 0x23d013c012c0101)) (_V 11 0xaf3b06e70ae80a442bc0d37812a01a40aa025382a3016e0a6c0a082843f030300)) (_V 15 0x823906c00ab81b002ab02440aa8087c2a8087e0a8c946eac5c185429501370a3504242a5c28806c00a1c1c142830f00)) (_V 14 0xa502bba63a01b60ab806d82abac2a7a28321b01b60a540520294140d01a90a1c341407d82830400)))))) (_J 39 (_J 36 (_J 54 (_V 11 _h4) (_J 54 (_J 53 (_Z 36 53) (_J 53 (_V 13 (iY _h4 183 0x1a6e038a15b0a849f043cdc00c0e9e800a06a6007)) (_J 48 (_V 13 _h5) (_J 48 (_E (_s pR oI) (-4) (_E (_s HU (_m 4 DO)) (-1) (_E (_s (_a oH oJ) (_m 2 oA)) 4 (_V 10 0x33a10390235012e0120011e01190414010d0202) (_J 24 (_J 50 (_V 13 (iY _h5 303 0x1)) (_J 50 (_V 12 0x68dc08242b202910ab814882ab03480aa004082a401be0a78d06005f82886a047e030600) (_V 12 0x3560ae804242b26c2ed82b2b29ed28881b04840a60681805002842a030200))) (_Z 24 36))) (_V 6 0x13808390133012b01240101)) (_V 11 0x4350ae034dc09342b001a40aa40b1c2a0df1e1a16bf08350459030300)) (_V 12 (iY _h4 183 0x69b8b671f02000000301a9800e06a6007)))))) (_Z 36 54))) (_C 16 0 (_V 12 0x95c0ae004602a9024c0a9c24900b7429f02ce0a72206c1210296791204ae0a2805002840200) (_J 48 (_V 13 (iY _h5 184 0x23ec00208fb003)) (_J 48 (_J 37 (_C 16 2 (_V 6 0x2390130012a0125010a0306) (_C 0 2 (_V 9 0x239033a013703250124011a0414010d0109) (_E (_s (_s (_a (_s (_s (_m 2 oH) rM) (_m 3 oA)) (_m 3 oJ)) pI) (_m 4 qE)) 0 (_E (_s rM oA) 4 (_C 3 7 (_J 19 (_J 49 (_V 12 0xd242bd07a20af00d8c2b707c90ac40a9c2a9a128044c0a90069029a07c90a5d741013f82830600) (_J 49 (_V 5 0x13d013b013701310125) (_V 12 0x12682b904350ac406902a905140a937c7868581b00293024d0a273020d4100a982830300))) (_V 8 0x23d013b033a0130011b041301040103)) (_C 16 3 (_V 4 0x23e013d012a010a) (_C 13 0 (_V 11 0xc3f043e033c033b022602240416040f020901040603) (_J 19 (_V 3 0x23f0113010b) (_V 13 0x9c3f653004350ab821a82ab03480aa416382a401be0a78d04d382c06602886a047e030600))))) (_V 12 0x2c3c0d3a01670ab80b382ab01180aa407682a4731e1814b408190437030200)) (_V 13 0x343903560aed2cc010d42ae086a0aac0d202a905a80a9006f829a34161a096a04cc030600)))) (_V 12 0x1a37653004350ab821a82ab03480aa6c89416382a401be0a78d05805f82886a040600)) (_J 19 (_V 12 0x1e682b807030ac00af02a9086e0a90688405ac29e0b5a0a4c0f3428901540a21841010d82830500) (_V 13 0x68e00c2c2b0952e012a0aac06902a902d40a93306c1b1829305010a48342407802844c030300)))))) (_J 39 (_V 12 0x4600aa42ce02a73421015b0a8008f429e0d12060d0a44183428b02200a228c101ad42830800) (_V 13 (iY _h5 182 0xfd401e0e320014216c001000000001670003))))) (_J 39 (_V 8 TP) (_J 39 (_V 12 0x20d02a914fc0a9d38840a242a004410a7834702d682910b5a0a2c0ff028801230a1032542830f00) (_V 12 0xd37212a302901740aa00b042a701530a780b042970cba0a501b7829203000a340e002880300)))) (_J 47 (_V 13 0x24d0abf5cab08a0546d4c5c07e829502e60a500e3028f038c0a39b035041809282830500) (_J 39 (_J 24 (_J 36 (_J 54 (_V 12 0x34dc10d42b601a40aa409342a7df2602c70a806860067828fbf0e35043f030300) (_J 54 (_J 46 (_V 14 (iY (sD _h5 30 286 0x3f5007c0fd40000dc7) 8 0x125001048f828315)) (_J 53 (_Z 36 53) (_J 53 (_V 14 _h6) (_J 48 (_V 12 (iY _h5 244 0x5b37061a661c0fd401e0e32001)) (_J 48 (_E (_s HU (_m 4 DO)) (-1) (_V 15 0x19402b8ca3504350abd94b80d202a901be0a9819602a0341803560a3c066028e4e066a047e030600ca02) (_V 15 0x21a80ae010d42b3024d0ac010d42ab01a40aa77c9805b82a41a1801ab0a3f30389c18d410fc0c0c0010d4281)) (_V 13 (iY _h6 203 0xca6c015e001833c003c0cf0001))))))) (_Z 36 54))) (_V 12 0x2140abc06902a92c27df2602c70a903470686006ac28fcc0e35043f030300)) (_V 12 (iY _h4 77 0x53f03c59aec9022f15037400ff190c867a000001c063e00220026003))) (_J 39 (_V 12 0x20d02a914fc0a9c11042a64e2102890a8034702d6829113970a3c0ff028e01230a1032542830f00) (_V 12 (iY _h5 182 0x16cdc186998700000004216c001000000001670003))))))) 56 (_6 (_4 l (le_of_eq wj) (le_of_eq (wj).symm) N) (_4 h1 q wr m) (_4 o wk.1 wk.2 P.1) (_4 Q R S (_2 T U)) (_4 V W j h3) (_4 wb h4 A wA) (_4 B wn.1 wn.2 wd) (_4 we wB wg (_2 h5 wC)) (_4 wD wE wF wG) (_4 wH wI wJ wK) (_4 h6 wL wM wN.2) (_4 wO wP wQ (_2 wR wS)) (_4 wo.1 wo.2 wT wU) (_4 h9 iX iX iX) (_4 iX iX iX iX) (_4 iX iX iX (_2 iX iX))) (by decide+kernel)
 rcases ht with ⟨gr,wX,fd,wf,wc⟩|⟨kn,lg,vr,I,E,wY⟩|⟨wm,wv,wp,va⟩
 ·by_cases J:2*g+3*c<=r+i\/a+2*g<=w+r
  case neg=>
   obtain⟨I,E,_⟩:=p gp (by omega) (by omega)
   have wV:=ny I E gp
   exact L (Q2 I ord wW) (Q1 gr ii wV E) (Q4 ge gr) I E
  have ne:=J
  have N:0<=i:=Q0 ii
  have h1:0<=i-b:=Q0 bi
  have R:0<=b:=Q0 bn
  have h3:0<=v:=Q0 vn
  have h4:0<=1-i-v:=Q0 iv
  have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
  have m:0<=a-4*c:=Q0 G
  have O:0<=k+i-2*c:=Q0 ck
  have o:0<=2*k-w-4*v+3*i-b-3*c:=Q0 K
  have j:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=Q3 lo C ord zd en eu
  have F:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=Q1 M C ord zd
  have s:0<=y+2:=Q0 M
  have H:0<=r+i-w\/0<=r+2*g+2*i-2*w-e\/0<=8*r+8*g+10*i+4-10*w-4*e:=Q0 large
  have t:0<=g-32:=Q4 ge gd
  have x:0<=r-g:=Q0 gr
  have B:0<=r+i-2*g-3*c\/0<=w+r-a-2*g:=Q0 J
  by_contra! f
  have l:0 <=-1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c):=Q0 f
  exact Hc 21 (_B 6 (_B 3 (_B 1 (_L k) (_B 2 (_L i) (_L c))) (_B 4 (_L r) (_B 5 (_L e) (_L y)))) (_B 9 (_B 7 (_L g) (_B 8 (_L w) (_L v))) (_B 11 (_B 10 (_L D) (_L b)) (_B 12 (_L a) (_L ((k-r+w+e)/4)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L Wp) (_L (_p oJ))) (_B 3 (_L (_p (_s oJ pI))) (_L Wa))) (_B 6 (_B 5 (_L Wl) (_L Wb)) (_B 7 (_L (_p pI)) (_B 8 (_L Wf) (_L Wg))))) (_B 13 (_B 11 (_B 10 (_L Wh) (_L (_p qE))) (_B 12 (_L Wc) (_L (jQ (_p (_s (_a lT oJ) rM)) (jQ (_p (_s (_s (_a (_a lT (_m 2 oI)) (_m 2 oJ)) (_m 2 rM)) oD)) (_p (_s (_s (_a (_a (_a (_m 8 lT) (_m 8 oI)) (_m 10 oJ)) (_n 4)) (_m 10 rM)) (_m 4 oD)))))))) (_B 15 (_B 14 (_L Wj) (_L (_p (_s lT oI)))) (_B 16 (_L Wd) (_B 17 (_L (jQ (_p (_s (_s (_a lT oJ) (_m 2 oI)) (_m 3 oA))) (_p (_s (_s (_a rM lT) sZ) (_m 2 oI))))) (_L We)))))) (_J 16 (_V 13 0x1a1102dc0a401cb028f960d02c70a2e042405b82886c07017e0a1414e828402280a081ea82810600) (_J 12 (_V 14 0xa1105790a42b834fc30163828b06900a28040828902dc0a23601fa818218028505790a0c162c2810c00) (_J 12 (_V 14 0x3a10290720e01860a3528303bd428b11800a280a2c289077b0a20099428702700a1859c02850e840a0c3b702812000) (_V 14 0x9128290ae0e03aa0a349430954828b2bc00a2819b828912c60a2017a828706180a18e060285244a0a0c94982815000)))) 18 (_6 l N h1 m O o R (_2 j.1 j.2) F h3 s H t x h4 (_2 B h9)) (by decide+kernel)
 ·exact L kn (Q0 lg) vr I E
 ·have N:0<=i:=Q0 ii
  have R:0<=b:=Q0 bn
  have h3:0<=v:=Q0 vn
  have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
  have q:0<=a:=Q0 an
  have m:0<=a-4*c:=Q0 G
  have o:0<=2*k-w-4*v+3*i-b-3*c:=Q0 K
  have wu:0<=D+1:=Q0 lo
  have j:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=Q3 lo C ord zd en eu
  have F:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=Q1 M C ord zd
  have s:0<=y+2:=Q0 M
  have wa:0 <=-(k-r+w+e)+4*((k-r+w+e)/4)\/0<=1-(k-r+w+e)+8*((k-r+w+e)/8):=Q1 zr C ord zd
  have ww:0<=4*((k-r+w+e)/4)-8*((k-r+w+e)/8)/\0<=4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8):=Q2 C ord zd
  have t:0<=g-32:=Q4 ge gd
  have x:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=Q0 wm
  have A:0<=4*g+4*r-2*e+5*i+2-5*w:=Q0 wp
  by_contra! f
  have l:0 <=-1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c):=Q0 f
  exact Hc 21 (_B 8 (_B 4 (_B 2 (_B 1 (_L k) (_L i)) (_B 3 (_L c) (_L r))) (_B 6 (_B 5 (_L e) (_L y)) (_B 7 (_L g) (_L w)))) (_B 12 (_B 10 (_B 9 (_L v) (_L D)) (_B 11 (_L b) (_L a))) (_B 14 (_B 13 (_L ((k-r+w+e)/4)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L ((k-r+w+e)/8)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L Wp) (_L (_p oJ))) (_B 3 (_L (_p sZ)) (_L Wa))) (_B 6 (_B 5 (_L Wb) (_L (_p pI))) (_B 7 (_L (_p (_a pR (_n 1)))) (_B 8 (_L Wf) (_L Wg))))) (_B 14 (_B 11 (_B 10 (_L Wh) (_L (_p qE))) (_B 12 (_L Wc) (_B 13 (_L WK) (_L (_p (_s (_m 4 rX) (_m 8 tP))))))) (_B 16 (_B 15 (_L Wj) (_L (_p (_a (_s (_s rM (_m 2 oI)) sZ) lT)))) (_B 17 (_L WH) (_B 18 (_L We) (_L _0)))))) (_J 12 (_V 14 0x1d11151008400a3f1838435028c09d80a28276028904350a200564287015f0a14320828408400a0c21182811200) (_C 15 5 (_V 15 0x2a00a4824d028f014c0a39503025b028b0b980a28061028903080a200c9028601b00a1438c028408f30a0d040824a02811400) (_V 15 0x5700a4a0840800828f021a0a3ab83480ec28b24ec0a2818342890b6c0a2028b828604fe0a14c2f828420020a0c81002814600))) 18 (_6 l N q m o R wu (_2 j.1 j.2) F h3 s (_2 wa ww.1) t x.1 A (_2 h9 iX)) (by decide+kernel)
