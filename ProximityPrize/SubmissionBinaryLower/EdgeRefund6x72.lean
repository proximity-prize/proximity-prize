import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" h:max g:max => (by clear * - h g;omega)
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
namespace fMw
def WE:=0x809040b080308000a011e0d0c130f081505020e0a0c2a180110010a
def WP:=0x8090a021e0f0f081905020e170c01113218010a
def W7:=0x800aec06024e0a2c0984285b10001d80a400a2429403750a39d80c6c081ba829820083b04
def WF:=0x1109080c100310001601440d181221083005040e210b60180210010a
def WQ:=0x11091602440f21083805040e330b02137018010a
def WY:=0x16030407440116090600110d220a04051d0c020444180106
def W8:=0x50589020c082a0c05060c00210e8213620f09032a0dc4180304
def W9:=0x18830a42abc24094428562039202560b3900370f460d0f013a080507
def _h8:=0xf0202142d0b150e2706311229131b04120c030d5e080307
def _h9:=0x502020b020e020606011312021109040d09010d22081a170107
def Wl:=0x5020f0b02010d05130002110904060c010d0f080107
def WR:=0x502020102051300021109040f09060c010d0f081e170107
def WS:=0x502020b060f130009040d09060c010d110802181a170107
def WZ:=0x50202011312021909040f09060c010d24081e1a0107
def WJ:=0x502020601010205130009040f09060c11081e170107
def _hf:=0x140213140b151810130624043c09040d0b08311978170407
def _hg:=0x502020b0610130009040d09010d110802191a170107
def _hh:=0x502061002061312021a09040f09010d24081e1b0107
def WK:=0x203170e0c08120c0206280b06010f0f090503044302030a
def _hj:=0x2030c08120c0206110b06010f0f2005171203042c022e16030a
def _hk:=0x203010e120002060c010f0f3105281203042d025016030a
def WL:=0x2031d0e240806000c0c0206280b0f01090503044902030a
def _hm:=0x191029141103910829001e0d18070c0b0f05431105042e02050a
def WT:=0xf1002032e082900120d0206280b0905491103042c02030a
def _ho:=0x191017140b03370817001e0c0c07240b0f051f1105043a02050a
def W0:=0x290b1104f6060c0c29093e05180019100f0e1e08050127030502
def WG:=0x4714284010107e60a0c1f9828749d30a001f9829123890a18f36028b17b10a380fcc28f463a0a29e6c02970109
def W1:=0x471428407e60a345ec428249d30a008e2428634f20a2c5ec428e03f30a3d388028a07e60a61a7902970109
def _hs:=0x11c50a10f36028d010107e60a200fcc28334f20a1d274c28007e60a448e2428617b10a3918e828a0109
def WM:=0x80149d30a305ec428307e60a1c17b428011c50a2cf36029003f30a15388028a07e60a69e6c02980106
def W2:=0x1388028f9c400a2460051c4c283848e0a20471c280354f0a2c69202900bd90a156c1c293d2ae0a68d2402980306
def WH:=0xa8828f1fe30a50f3602892f680a0417b428d17b10a480a882873f4b0a38471428003f30a15b75028a0106
def _hw:=0xf3602890d7b0a05274c28c25270a0c5ec429207e60a1c471428b05ed0a100fcc28511480a281f9829a0106
end fMw
open fMw
open ProximityPrize.SubmissionBinaryLower.ar2
namespace fMx
abbrev Wa:_F:=(_p (_s oW (_n 16)))
abbrev Wb:_F:=(_p (_s (_n 16) oW))
abbrev Wc:_F:=(_p (_s (_s (_n 1) oH) oJ))
abbrev Wd:_F:=(_p (_a (_s (_s (_m 2 oD) lT) (_m 4 oJ)) (_m 3 oH)))
abbrev We:_F:=(_p (_s (_s oA pR) (_m 2 sZ)))
abbrev Wf:_F:=(_p (_s (_a (_m 2 sZ) pR) oA))
abbrev Wg:_F:=(_p (_s (_n 1) pR))
abbrev Wh:_F:=(_p (_a rM oW))
abbrev Wi:_F:=(_p (_a (_s pI qE) (_m 4 oW)))
abbrev Wj:_F:=(_p (_s qE (_m 4 oW)))
abbrev Wk:_F:=(_p (_s pR oJ))
abbrev Wm:_F:=(jQ (_p (_s (_s (_s oA lT) oD) oW)) (jQ (_p (_s (_a (_s oD oA) lT) oW)) (Bp (_p (_a (_s oD oA) lT)) (_p (_s (_s oA lT) oD)))))
abbrev Wn:_F:=(jQ (_p rM) (jQ (_p (_s (_s (_s oA lT) oD) oW)) (jQ (_p (_s (_a (_s oD oA) lT) (_m 3 oW))) (_p (_s oI (_m 4 oW))))))
abbrev Wo:_F:=(jQ (_p rM) (jQ (_p (_s (_s (_s oA lT) oD) oW)) (_p (_s (_a (_s oD oA) lT) oW))))
abbrev Wp:_F:=(jQ (_p (_g oJ)) (Bp (_p (_s oA (_n 2))) (_p (_g lT))))
abbrev Wq:_F:=(jJ (_s (_s (_s (_m 8 oD) (_m 4 lT)) (_n 34)) (_m 31 oH)) tR)
abbrev Wr:_F:=(_p (_s (_a oA oH) lT))
abbrev Ws:_F:=(jQ (_p lT) (_p (_a oD lT)))
abbrev Wt:_F:=(jQ (_p (_s qE (_m 12 oW))) (jQ (_p (_s (_m 4 oW) qE)) (_p (_s pI qE))))
abbrev Wu:_F:=(jQ (_p (_s qE (_m 8 oW))) (jQ (_p (_s rM (_m 6 oW))) (jQ (_p (_a (_a (_s (_s (_m 3 oW) rX) (_m 2 qE)) lT) oA)) (_p (_a (_a (_s (_m 6 oW) (_m 2 qE)) oA) oH)))))
abbrev Wv:_F:=(_p (_a (_a (_s rM qE) oA) oH))
abbrev Ww:_F:=(_p (_a (_s oD oA) lT))
abbrev Wx:_F:=(_p (_s (_s oA lT) oD))
abbrev Wy:_F:=(jQ (_p (_s qE (_m 8 oW))) (jQ (_p rM) (jQ (_p (_s (_a (_s (_m 5 oW) oD) oA) lT)) (_p (_s (_a (_s oD oA) lT) (_m 9 oW))))))
abbrev Wz:_F:=(_p (_a (_s (_s lT (_m 2 qE)) rX) oA))
abbrev WA:_F:=(_p (_s (_s (_a (_m 2 qE) rX) oA) lT))
abbrev WB:_F:=(jQ (_p (_g oJ)) (Bp (_p (_s rX (_n 1))) (_p (_s (_n 1) rX))))
abbrev WC:_F:=(_p (_s (_s (_a (_m 2 oA) oH) (_m 4 oJ)) lT))
abbrev WD:_F:=(_p (_s (_a (_a (_s (_a (_m 4 qE) (_m 4 oA)) (_m 2 pR)) (_m 5 oH)) (_n 2)) (_m 5 lT)))
abbrev WI:_F:=(jQ (_p (_s qE (_m 8 oW))) (_p (_s (_m 4 oW) qE)))
abbrev WN:_F:=(jQ (_p (_g oJ)) (_p (_s oA (_n 2))))
abbrev WO:_F:=(jQ (_p (_s rM qE)) (_p (_s (_a oA oH) oW)))
abbrev WU:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 56 oA) (_m 56 pR)) (_m 33 qE)) (_m 51 oH)) (_m 68 oJ)) (_m 22 rM)) (_m 17 pI)) (_m 4 oI)) (_m 2 tR))))
abbrev WV:_F:=(jQ (_p (_s qE (_m 8 oW))) (jQ (_p rM) (jQ (_p (_s (_a (_s oW oD) oA) lT)) (_p (_s (_a (_s oD oA) lT) (_m 5 oW))))))
abbrev WW:_F:=(jQ (_p (_s oA (_n 2))) (jQ (_p (_g oA)) (jQ (_p (_s lT (_n 2))) (_p (_g lT)))))
abbrev WX:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 2022 oD) (_m 13554 oA)) (_m 15576 pR)) (_m 9097 qE)) (_m 20000 oH)) (_m 18899 oJ)) (_m 6065 rM)) (_m 4549 pI)) (_m 1011 oI))))
abbrev W3:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 oA) (_m 25 pR)) (_m 15 qE)) (_m 23 oH)) (_m 30 oJ)) (_m 10 rM)) (_m 21 pR)) (_m 8 pI)) (_m 2 oI)) (_m 1 tR))))
abbrev W4:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 5 oD) (_m 31 oA)) (_m 36 pR)) (_m 21 qE)) (_m 19 oH)) (_m 50 oJ)) (_m 14 rM)) (_m 1 pR)) (_m 11 pI)) (_m 3 oI))))
abbrev W5:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 2 oD) (_m 13 oA)) (_m 15 pR)) (_m 9 qE)) (_m 17 oH)) (_m 19 oJ)) (_m 6 rM)) (_m 18 pR)) (_m 5 pI)) (_m 1 oI))))
abbrev W6:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 2 oD) (_m 13 oA)) (_m 15 pR)) (_m 9 qE)) (_m 18 oH)) (_m 19 oJ)) (_m 6 rM)) (_m 18 pR)) (_m 5 pI)) (_m 1 oI))))
end fMx
open fMx
section ProofsEdgeRefund6x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyW:sS:=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private lemma lep(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (d:h=16)(U:0<=fund)(S:8*k-4*w-34-31*i<=fund):0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain⟨M,o,N,p,L,m,n,f,q,H,O,V,F⟩:=j
 obtain⟨G,W,b,P,s,t,u,B,A,C⟩:=l
 have E:0<=h-16/\0<=16-h:=Q0 d
 have z:¬0<g:=Q1 G d
 suffices y:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[sS.value,uyW,if_neg z]
  linarith only[y]
 by_contra! I
 have K:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=Q0 I
 exact Hc 17 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L x)))) (_B 10 (_B 8 (_L D) (_B 9 (_L g) (_L e))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wm) (_B 2 (_L Wn) (_L Wo))) (_B 5 (_B 4 (_L Wa) (_L Wb)) (_B 6 (_L We) (_L Wf)))) (_B 10 (_B 8 (_L (_p qE)) (_B 9 (_L (_p (_g qE))) (_L (_p pI)))) (_B 12 (_B 11 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 oA) (_m 25 pR)) (_m 15 qE)) (_m 23 oH)) (_m 30 oJ)) (_m 10 rM)) (_m 21 (_n 0))) (_m 8 pI)) (_m 2 oI)) (_m 1 tR))))) (_L Wg)) (_B 13 (_L (_p oH)) (_L Wc))))) (_B 21 (_B 17 (_B 15 (_L (_p oI)) (_B 16 (_L Wp) (_L Wq))) (_B 19 (_B 18 (_L (_p tR)) (_L Wh)) (_B 20 (_L Wr) (_L Ws)))) (_B 24 (_B 22 (_L Wd) (_B 23 (_L (_p oA)) (_L (_p (_a oD oH))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x116010b01060218) (_J 20 (_J 0 (_V 13 0x28091c1545177d0b4b037d00260d99144b0832120a0e0511050a) (_J 0 (_J 1 (_V 14 WE) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 14 (iY WE 80 0x6000001140c121e031b1a0d1f17)) (_V 14 (kS WE 155 0x1c0000001 66 0x207))))) (_J 2 (_J 15 (_V 10 WP) (_C 11 0 (_V 4 0x10b010f0106021b) (_V 10 (kS WP 113 0x1 16 0x220000000003)))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))) (_J 0 (_V 13 0x1d80a275054170c28b03750a0c170c280039a0a34170c29403750a200938292760e061135103b0a) (_J 0 (_J 1 (_V 14 WE) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 14 (iY WE 80 0x6000001140c121e031b1a0d1f17)) (_V 14 (kS WE 155 0x1c0000001 66 0x207))))) (_J 2 (_J 15 (_V 10 WP) (_C 11 0 (_V 4 0x10b010f0106021b) (_V 10 (kS WP 113 0x1 16 0x220000000003)))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))))) 24 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F.1 F.2) G.1 (_2 G.2 H) (_2 K L) (_2 M N) O (_2 P S) (_2 U V) (_2 W b) f (_2 m n) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma ldu(C:HR i v k r e w g a c x D h)(E:agv i v k r e w g a c x D h)
 (A:h=16)(F:0<=fund)(G:8*k-4*w-34-31*i<=fund):0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-16/\0<=16-h:=Q0 A
 have J:0<g:=Q1 B A
 suffices I:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[sS.value,uyW,if_pos J]
  linarith only[I]
 by_contra! R
 have S:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=Q0 R
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private lemma ldv(f:HR i v k r e w g a c x D h)(j:afS i v k r e w g a c x D h)
 (V:h=16)(C:0<=fund)(K:8*k-4*w-34-31*i<=fund):0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain⟨W,n,G,o,L,Q,p,M,l,b,E,q,S⟩:=f
 obtain⟨U,d,s,T,A,t,u,y,z,Ua,Ub,m,N,Uc,O,Ud,Ue,B⟩:=j
 have H:0<=h-16/\0<=16-h:=Q0 V
 have J:0<g:=Q1 U V
 suffices I:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[sS.value,uyW,if_pos J]
  linarith only[I]
 by_contra! P
 have F:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=Q0 P
 exact Hc 18 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L x)))) (_B 10 (_B 8 (_L D) (_B 9 (_L g) (_L e))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L a) (_L fund))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L Wt) (_B 2 (_L Wu) (_L (_p tR)))) (_B 4 (_L (_p oI)) (_B 5 (_L W3) (_L Wc)))) (_B 9 (_B 7 (_L Wa) (_B 8 (_L Wb) (_L Wq))) (_B 10 (_L Wg) (_B 11 (_L Wd) (_L Wv))))) (_B 18 (_B 15 (_B 13 (_L WN) (_B 14 (_L (_p oA)) (_L We))) (_B 16 (_L Wf) (_B 17 (_L Wi) (_L Wj)))) (_B 21 (_B 19 (_L (_p oH)) (_B 20 (_L (_p pI)) (_L Wk))) (_B 23 (_B 22 (_L (_p rX)) (_L Ww)) (_B 24 (_L Wx) (_L _0)))))) (_C 11 (-1) (_V 4 0x10d0109010f0218) (_J 1 (_J 0 (_V 13 W7) (_J 0 (_V 3 0x40601010100) (_V 12 0x2b0280dd428dec0905880a1ac404093828b043a0a140760280760310022b083b04))) (_J 1 (_J 0 (_V 13 W7) (_J 0 (_J 12 (_V 11 0x150d0a011e0c07000810040e02031712010208180104) (_V 10 0x4090a01190c1e05070008100203351201020104)) (_V 12 0x2e028109828dec0904260a1ac404067428b040a0a14076028076030d022e083b04))) (_J 1 (_V 14 0x76029302130a54042428aec0905c30a18084c281024e0a2c058829702c60a140bfc2917603250216083b04) (_V 12 0x1d80a4dc02bb024093828603750a04093828b052a0a14170c29176031f021c083b04))))) 24 (_6 A (_2 B C) E (_2 F G) H.1 (_2 H.2 K) L (_2 M N) O (_2 Q S.1) S.2 (_2 T U) W (_2 b d) (_2 l m.1) (_2 m.2 iX)) (by decide+kernel)
private lemma ldw(l:HR i v k r e w g a c x D h)(m:afZ i v k r e w g a c x D h)
 (f:h=16)(C:0<=fund)(P:8*k-4*w-34-31*i<=fund):0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain⟨Q,n,S,o,O,q,s,E,F,T,G,K,j⟩:=l
 obtain⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0<=h-16/\0<=16-h:=Q0 f
 have d:0<g:=Q1 L f
 suffices b:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[sS.value,uyW,if_pos d]
  linarith only[b]
 by_contra! I
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=Q0 I
 exact Hc 22 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L x)))) (_B 10 (_B 8 (_L D) (_B 9 (_L g) (_L e))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L a) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wy) (_B 2 (_L Wz) (_L WA))) (_B 5 (_B 4 (_L (_p tR)) (_L Wd)) (_B 6 (_L (_p rX)) (_L (_p oI))))) (_B 10 (_B 8 (_L W3) (_B 9 (_L Wh) (_L Wj))) (_B 12 (_B 11 (_L WB) (_L Wa)) (_B 13 (_L Wb) (_L Wg))))) (_B 21 (_B 17 (_B 15 (_L Wq) (_B 16 (_L (_p oH)) (_L Wc))) (_B 19 (_B 18 (_L (_p pI)) (_L Wi)) (_B 20 (_L WC) (_L WD)))) (_B 25 (_B 23 (_B 22 (_L We) (_L Wf)) (_B 24 (_L (_p oJ)) (_L (_p pR)))) (_B 27 (_B 26 (_L Wk) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 0 (_V 14 0x7cc028503f80a1021a828d71740a2c08dc294141d0a4c7cc02811f0a0a0066c0292201c0a2019b028602380a0ff8380cd8287) (_J 0 (_V 14 0x66c02911f300a140fe0284086a0a3455a028b02370a5050742931f300a048070280055a0a2419b028602380a0ff8380cd8287) (_J 0 (_C 9 0 (_V 13 0x8110f0505040f010a000a190f090a080206080f01030e1a0107) (_C 11 21 (_V 11 0x3050104050d0e0b0301031002000609051607170a1b) (_J 10 (_V 15 0x54141c10050828c980a15010e00301273153c080c06750f0603e61b5b1a0607) (_V 13 0x8110504040d0f0a0f010a100a000f090a080206120f01030107)))) (_V 14 0x101e0a141af82981d100a2c177c2945b13101e0a04905029009100a0028002920c800a200a002861e0301220a380500287)))) 26 (_6 A (_2 B.1 B.2) (_2 C E) (_2 F G) H (_2 K L) (_2 M N.1) (_2 N.2 O) P (_2 Q S) (_2 T U) (_2 V W) (_2 j.1 j.2) (_2 n o) (_2 p iX) (_2 iX iX)) (by decide+kernel)
lemma leo(height:h=16):uyW.afT 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D l m j b
 rcases l with ⟨f,d|d|d|d⟩
 ·exact lep f d height j b
 ·exact ldu f d height j b
 ·exact ldv f d height j b
 ·exact ldw f d height j b
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund6x72
section ProofsEdgeRefund7x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyX:sS:=⟨0,56,-56,-33,51,-68,22,0,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private lemma ldy(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (d:h=16)(W:0<=fund)(S:8*k-4*w-34-31*i<=fund):0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain⟨L,o,N,p,M,m,n,f,q,H,O,U,F⟩:=j
 obtain⟨G,V,b,P,s,t,u,B,A,C⟩:=l
 have E:0<=h-16/\0<=16-h:=Q0 d
 have z:¬0<g:=Q1 G d
 suffices y:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[sS.value,uyX,if_neg z]
  linarith only[y]
 by_contra! I
 have K:0<=-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=Q0 I
 exact Hc 15 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L x)))) (_B 10 (_B 8 (_L D) (_B 9 (_L g) (_L e))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wm) (_B 2 (_L Wn) (_L Wo))) (_B 5 (_B 4 (_L Wa) (_L Wb)) (_B 6 (_L We) (_L Wf)))) (_B 10 (_B 8 (_L (_p qE)) (_B 9 (_L (_p (_g qE))) (_L (_p pI)))) (_B 12 (_B 11 (_L WU) (_L (_p oH))) (_B 13 (_L Wg) (_L Wc))))) (_B 21 (_B 17 (_B 15 (_L (_p oI)) (_B 16 (_L Wp) (_L Wq))) (_B 19 (_B 18 (_L Wh) (_L Wr)) (_B 20 (_L (_p tR)) (_L Ws)))) (_B 24 (_B 22 (_L Wd) (_B 23 (_L (_p oA)) (_L (_p (_a oD oH))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x116010c01060218) (_J 20 (_J 0 (_V 13 0x15424fc56685c046028caa0301180a016034055c294a5086e11140e0a13050a) (_J 0 (_J 1 (_V 14 WF) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 14 (iY WF 82 0x280000054831707ce4684434985)) (_V 14 (kS WF 153 0xd00000009 64 0x121f))))) (_J 2 (_J 15 (_V 10 WQ) (_C 11 0 (_V 4 0x10c010f0106021b) (_V 10 (kS WQ 113 0x1 16 0x440000000003)))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))) (_J 0 (_V 13 0x11090815380c22033800240d381421081611040e010b0210010a) (_J 0 (_J 1 (_V 14 WF) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 14 (iY WF 82 0x280000054831707ce4684434985)) (_V 14 (kS WF 153 0xd00000009 64 0x121f))))) (_J 2 (_J 15 (_V 10 WQ) (_C 11 0 (_V 4 0x10c010f0106021b) (_V 10 (kS WQ 113 0x1 16 0x440000000003)))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))))) 24 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F.1 F.2) G.1 (_2 G.2 H) (_2 K L) (_2 M N) O (_2 P S) (_2 U V) (_2 W b) f (_2 m n) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma ldz(C:HR i v k r e w g a c x D h)(E:agv i v k r e w g a c x D h)
 (A:h=16)(T:0<=fund)(F:8*k-4*w-34-31*i<=fund):0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-16/\0<=16-h:=Q0 A
 have J:0<g:=Q1 B A
 suffices I:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[sS.value,uyX,if_pos J]
  linarith only[I]
 by_contra! R
 have S:0<=-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=Q0 R
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private lemma ldA(j:HR i v k r e w g a c x D h)(l:afS i v k r e w g a c x D h)
 (d:h=16)(F:0<=fund)(P:8*k-4*w-34-31*i<=fund):0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain⟨N,o,T,p,E,V,q,Q,m,f,G,s,M⟩:=j
 obtain⟨W,b,t,O,A,u,y,z,Ua,Ub,Uc,n,L,Ud,B,Ue,Uf,C⟩:=l
 have K:0<=h-16/\0<=16-h:=Q0 d
 have J:0<g:=Q1 W d
 suffices I:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[sS.value,uyX,if_pos J]
  linarith only[I]
 by_contra! R
 have H:0<=-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=Q0 R
 exact Hc 21 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L x)))) (_B 10 (_B 8 (_L D) (_B 9 (_L g) (_L e))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L a) (_L fund))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wt) (_B 2 (_L WN) (_L Wu))) (_B 4 (_L Wg) (_B 5 (_L (_p tR)) (_L (_p oI))))) (_B 9 (_B 7 (_L WU) (_B 8 (_L Wa) (_L Wb))) (_B 11 (_B 10 (_L Wv) (_L We)) (_B 12 (_L Wf) (_L (_p oH)))))) (_B 19 (_B 16 (_B 14 (_L Wi) (_B 15 (_L Wq) (_L Wd))) (_B 17 (_L Wc) (_B 18 (_L (_p oA)) (_L Wj)))) (_B 22 (_B 20 (_L Wk) (_B 21 (_L (_p pI)) (_L (_p rX)))) (_B 24 (_B 23 (_L Ww) (_L Wx)) (_B 25 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x1110103010b0218) (_J 2 (_J 0 (_J 1 (_V 12 WY) (_V 11 0x7c030407220116090600110d441304051d0c02040106)) (_J 0 (_V 3 0x40701020100) (_V 12 0x1840a3c1f582910ce80a0c2c4028701620a081448289099c0a400fac280ec051504610e3b06))) (_J 2 (_J 1 (_J 0 (_V 12 WY) (_J 0 (_V 10 0x160244011000110d380a0405330c020470180106) (_V 12 0x2303c1ae029109680a0c183028701020a0824f028102b00a240b6c280ac053304230e2b06))) (_C 11 0 (_V 4 0x1030101010b0219) (_J 0 (_V 12 (kS WY 97 0x26000000290408048b86aa8f 16 0x1)) (_J 0 (_V 11 0x440316021000110d4413380a0405330c020470190106) (_V 12 0x19c0a3c33a0283084c0a1c058828209380a040ec0289093c0a400fac280ec050f04670e3b06))))) (_J 2 (_V 14 0x4e5c29417820a542ec828f40880a0d0b5828717820a0865682890fac0a5c7e5029022570a48127028501570a13dc38049c286) (_V 12 0xfac294fc0f0ce80a0c162028707d60a0814482890bbc0a40348c292ec0537043f0e3b06))))) 24 (_6 A (_2 B C) E (_2 F G) H (_2 K.1 K.2) (_2 L M.1) (_2 M.2 N) O (_2 P Q) T (_2 V W) b (_2 f m) (_2 n.1 n.2) (_2 iX iX)) (by decide+kernel)
private lemma ldB(l:HR i v k r e w g a c x D h)(m:afZ i v k r e w g a c x D h)
 (b:h=16)(H:0<=fund)(P:8*k-4*w-34-31*i<=fund):0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain⟨d,n,Q,o,C,p,q,K,L,f,E,M,j⟩:=l
 obtain⟨S,s,N,T,t,A,u,y,z,Ua,Ub,F,U,V,O⟩:=m
 have B:0<=h-16/\0<=16-h:=Q0 b
 have J:0<g:=Q1 S b
 suffices I:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[sS.value,uyX,if_pos J]
  linarith only[I]
 by_contra! R
 have G:0<=-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=Q0 R
 exact Hc 23 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L x)))) (_B 10 (_B 8 (_L D) (_B 9 (_L g) (_L e))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L a) (_L fund))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wy) (_B 2 (_L Wa) (_L Wb))) (_B 4 (_L Wg) (_B 5 (_L (_p oI)) (_L Wz)))) (_B 9 (_B 7 (_L WA) (_B 8 (_L WU) (_L (_p tR)))) (_B 11 (_B 10 (_L Wd) (_L (_p rX))) (_B 12 (_L Wh) (_L WI))))) (_B 20 (_B 16 (_B 14 (_L WB) (_B 15 (_L Wq) (_L Wc))) (_B 18 (_B 17 (_L Wj) (_L Wi)) (_B 19 (_L WC) (_L WD)))) (_B 23 (_B 21 (_L (_p oH)) (_B 22 (_L (_p pI)) (_L We))) (_B 25 (_B 24 (_L Wf) (_L (_p oJ))) (_B 26 (_L _0) (_L _0)))))) (_J 0 (_V 14 0x22ae0a28119028955320a0e0608281025b0a4c5b9c29222ae0a1489002801b4b0a448d4828b066c0a10087428801190a38066c287) (_J 0 (_V 14 0x1b4b0a548ab828a04640a2554c82831bd40a04096c29316e70a488ab828523520a001bd4290066c0a10087428801190a38066c287) (_J 0 (_C 11 21 (_V 11 0x30a010905030e010305030f02000610051707180a19) (_J 13 (_J 12 (_V 14 0x9ae028a10140a250220283ef3a0a049ae02850e0c0a3c674028013970a44ec0028c195a0a2c127028401830a232c38049c287) (_V 11 0x9a02440d1111100c3816160b04043314020870190107)) (_V 14 0x15454e02404602830e01a80da805740f7000ab106e0b1404cb140a080507))) (_V 13 0x47828a01620a0c087028167130b12011e0a1409f028fa000aa11dc0b2804140e0a07)))) 25 (_6 A (_2 B.1 B.2) C (_2 E F.1) F.2 (_2 G H) (_2 K L) (_2 M N) O (_2 P Q) (_2 S T) (_2 U V) d (_2 f j.1) (_2 j.2 n) (_2 iX iX)) (by decide+kernel)
lemma ldx(height:h=16):uyX.afT 2 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D l m j b
 rcases l with ⟨f,d|d|d|d⟩
 ·exact ldy f d height j b
 ·exact ldz f d height j b
 ·exact ldA f d height j b
 ·exact ldB f d height j b
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund7x72
section ProofsTEdgeCost7x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private lemma moA(f:HR i v k r e w g a c x D h)(j:afY i v k r e w g a c x D h)
 (m:h=16):0<=ur7.value i v k r e g c x D:=by
 obtain⟨M,n,Q,o,E,d,l,V,p,F,N,S,O⟩:=f
 obtain⟨G,W,T,A,q,s,t,C,B,L⟩:=j
 have H:0<=h-16/\0<=16-h:=by omega
 have u:¬0<g:=by omega
 suffices b:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*0+11*c+3*x by
  simp only[sS.value,ur7,if_neg u]
  linarith only[b]
 by_contra! y
 have K:0<=-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*0+11*c+3*x):=Q0 y
 exact Hc 14 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 10 (_L e) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wp) (_B 2 (_L Wm) (_L Wn))) (_B 4 (_L Wg) (_B 5 (_L (_p pI)) (_L (_p qE))))) (_B 9 (_B 7 (_L (_p (_g qE))) (_B 8 (_L Wa) (_L Wb))) (_B 11 (_B 10 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 5 oD) (_m 31 oA)) (_m 36 pR)) (_m 21 qE)) (_m 19 oH)) (_m 50 oJ)) (_m 14 rM)) (_m 1 (_n 0))) (_m 11 pI)) (_m 3 oI))))) (_L Wo)) (_B 12 (_L (_p oH)) (_L (_p oI)))))) (_B 20 (_B 16 (_B 14 (_L We) (_B 15 (_L Wf) (_L Wc))) (_B 18 (_B 17 (_L Wh) (_L Ws)) (_B 19 (_L Wd) (_L Wr)))) (_B 23 (_B 21 (_L (_p oA)) (_B 22 (_L (_p (_a oD oH))) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x1140103010e0216) (_J 1 (_J 17 (_V 12 0x370421127215b40355079b01760fbc11690646100f0c0509) (_V 12 0x210405126c0333075d01820f62113f062a10090cac0b0309)) (_J 1 (_J 2 (_V 13 0xb040503050705010e02320f051315061f0d030c400b3e160109) (_J 2 (_V 3 0x20701010102) (_J 2 (_J 0 (_V 13 0xb040503010705023200051315061f0d0e10030c0e0b3e160109) (_V 12 0xb04240301070502320f0517240015060e10030c450b0109)) (_J 0 (_V 13 0xb0405030307050103023200051315061f0d0e100e0b3e160109) (_V 12 0xb042403030705010302320f0517240015060e10450b0109))))) (_J 10 (_C 4 0 (_J 0 (_V 12 0x2104131204142a0a13014a003f066c0d090c2a18d8160309) (_V 4 0x101011901000118)) (_J 0 (_V 11 0xb0405030e0a320015061f0d030c130b05183e160109) (_C 11 0 (_V 4 0x1030100010e021a) (_V 11 0xb040e0a0501320f05191506240d030c450b481a0109)))) (_J 10 (_V 3 0x107010a0101) (_V 3 0x107010a0117)))))) 22 (_6 A (_2 B C) E (_2 F G.1) G.2 (_2 H.1 H.2) (_2 K L) (_2 M N) O.1 (_2 O.2 Q) (_2 S T) (_2 V W) d (_2 l iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma moB(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=16):0<=ur7.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[sS.value,ur7,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=Q0 R
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private lemma moC(m:HR i v k r e w g a c x D h)(n:afS i v k r e w g a c x D h)
 (o:h=16):0<=ur7.value i v k r e g c x D:=by
 obtain⟨O,p,M,q,C,V,s,G,l,d,E,t,Q⟩:=m
 obtain⟨f,W,b,P,A,u,y,z,Ua,Ub,Uc,H,S,N,L,Ud,Ue,B⟩:=n
 have K:0<=h-16/\0<=16-h:=by omega
 have I:0<g:=by omega
 suffices j:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[sS.value,ur7,if_pos I]
  linarith only[j]
 by_contra! J
 have F:0<=-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=Q0 J
 exact Hc 15 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 11 (_B 10 (_L e) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wt) (_B 2 (_L Wu) (_L Wg))) (_B 4 (_L (_p oI)) (_B 5 (_L W4) (_L Wd)))) (_B 9 (_B 7 (_L Ww) (_B 8 (_L Wx) (_L Wa))) (_B 11 (_B 10 (_L Wb) (_L WN)) (_B 12 (_L Wc) (_L WO))))) (_B 20 (_B 16 (_B 14 (_L (_p oH)) (_B 15 (_L Wi) (_L We))) (_B 18 (_B 17 (_L Wf) (_L Wv)) (_B 19 (_L (_p oA)) (_L Wk)))) (_B 23 (_B 21 (_L WI) (_B 22 (_L (_p pI)) (_L Wj))) (_B 25 (_B 24 (_L (_p rX)) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x112010201100218) (_J 12 (_J 1 (_J 0 (_V 13 W8) (_J 0 (_V 3 0x40801010100) (_V 11 0x5053812eb0260080c012a1105062100821309030304))) (_J 1 (_C 4 0 (_J 0 (_V 13 0x11414a448702188311419282c7001343bd43c540eb06407a82980704) (_J 0 (_J 10 (_V 12 0x130507122a014a0a13061e00210e690f09032a19d2180304) (_V 11 0x11417d4098804047828a45064a0b46004d0e1503ac190704)) (_V 12 0x3b05ce12f502a8081c0146113b06720b4d0015038e190704))) (_J 10 (_J 0 (_V 12 0x4020408320a0e0c04000b0e1f0f0303130d05193e180104) (_J 0 (_V 11 0x4020e01320a0a000b0e1f0f0303130d05193e180104) (_V 12 0x5054412690248080c01820a1e110506210009030c0d0304))) (_C 11 0 (_V 4 0x102010a0110021a) (_J 0 (_V 13 (iY W8 17 0x1)) (_J 0 (_V 12 0x50507022a010506820b1e00210e620f0903ac0dc41a0304) (_V 12 0x505690248080c01440a1e110506820b210009038e0d0304)))))) (_J 1 (_V 13 0xdc55885ca416bc0805782886201460c3907560ba1160f033a0d0504) (_V 12 0x211505056902700862012a0c0506820baf1609034a0d0304)))) (_J 1 (_V 12 0x505b30214080c01380c2a110506380b210e4a1309030304) (_J 1 (_J 20 (_V 12 0x505b3021408380c2a110506380b210e0c144a1309030304) (_V 12 0x505b30262082a01620c0506380b210e1e144a1309030304)) (_J 1 (_V 13 0x371538171b05af028c08380146111d078e0b4d160f03560d0504) (_V 12 0x2115050569021c0838012a110506820b5b1609034a0d0304)))))) 24 (_6 A (_2 B C) E (_2 F G) H.1 (_2 H.2 K.1) (_2 K.2 L) (_2 M N) O (_2 P Q.1) (_2 Q.2 S) (_2 V W) b (_2 d f) (_2 l iX) (_2 iX iX)) (by decide+kernel)
private lemma moD(j:HR i v k r e w g a c x D h)(l:afZ i v k r e w g a c x D h)
 (o:h=16):0<=ur7.value i v k r e g c x D:=by
 obtain⟨H,m,M,p,K,q,s,L,N,T,B,O,d⟩:=j
 obtain⟨U,f,P,Q,t,A,u,y,z,Ua,C,E,V,n,S⟩:=l
 have F:0<=h-16/\0<=16-h:=by omega
 have I:0<g:=by omega
 suffices b:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[sS.value,ur7,if_pos I]
  linarith only[b]
 by_contra! J
 have G:0<=-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=Q0 J
 exact Hc 16 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 11 (_B 10 (_L e) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wy) (_B 2 (_L (_p oI)) (_L WV))) (_B 5 (_B 4 (_L Wz) (_L WA)) (_B 6 (_L Wa) (_L Wb)))) (_B 10 (_B 8 (_L W4) (_B 9 (_L (_p oH)) (_L Wg))) (_B 12 (_B 11 (_L Wd) (_L Wc)) (_B 13 (_L (_p rX)) (_L Wh))))) (_B 21 (_B 17 (_B 15 (_L WI) (_B 16 (_L Wi) (_L WB))) (_B 19 (_B 18 (_L (_p pI)) (_L Wj)) (_B 20 (_L WC) (_L We)))) (_B 24 (_B 22 (_L Wf) (_B 23 (_L Wk) (_L (_p oJ)))) (_B 26 (_B 25 (_L WD) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 0 (_V 13 0x180c050a46096c0513131803040b1c00160f1c0d060108080207) (_J 0 (_V 13 0x1611180c050a4a091805131318031c0004160612060104080207) (_J 0 (_C 2 44 (_V 9 0x30c010a0e050303030b0200061207170519) (_J 2 (_V 13 W9) (_J 2 (_V 12 0x1611150c050a4609101315031c02100b0601170809190207) (_J 2 (_V 13 0x3711620c290aaf09ed0562033902560b5b12460d0f013a080507) (_J 14 (_V 13 (iY W9 64 0xc4096f0b0e0fa501)) (_J 16 (_V 12 0x1429a424043428682100502210f1e0e2a0d09012a0862190307) (_C 11 22 (_V 14 0x13445142804bc289af05ac10ac034a0b6700c5123a15620d1501741b0707) (_V 14 0x7106051a050405022c0b0b0f140e061629140e0d03013f08521b0107)))))))) (_V 13 0x8411aa0c02680a2404982850718e113aa035a00420ffc0d360152081207)))) 25 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F.1 F.2) G (_2 H K) (_2 L M) (_2 N O) P (_2 Q S) (_2 T U) (_2 V d.1) d.2 (_2 f m) (_2 n iX) (_2 iX iX)) (by decide+kernel)
lemma eeC(height:h=16):ur7.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact moA d b height
 ·exact moB d b height
 ·exact moC d b height
 ·exact moD d b height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost7x70
section ProofsTEdgeCost5x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private lemma mnt(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (n:h=16):0<=uyN.value i v k r e g c x D:=by
 obtain⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0<=h-16/\0<=16-h:=by omega
 have y:¬0<g:=by omega
 suffices u:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*0+5*c+1*x by
  simp only[sS.value,uyN,if_neg y]
  linarith only[u]
 by_contra! z
 have H:0<=-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*0+5*c+1*x):=Q0 z
 exact Hc 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 10 (_L e) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wp) (_B 2 (_L Wn) (_L (_p pI)))) (_B 5 (_B 4 (_L (_p qE)) (_L (_p (_g qE)))) (_B 6 (_L WW) (_L Wm)))) (_B 10 (_B 8 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 2 oD) (_m 13 oA)) (_m 15 pR)) (_m 9 qE)) (_m 17 oH)) (_m 19 oJ)) (_m 6 rM)) (_m 18 (_n 0))) (_m 5 pI)) (_m 1 oI))))) (_B 9 (_L (_p oH)) (_L We))) (_B 12 (_B 11 (_L Wf) (_L Wg)) (_B 13 (_L Wh) (_L (_p oI)))))) (_B 21 (_B 17 (_B 15 (_L Wa) (_B 16 (_L Wb) (_L Wo))) (_B 19 (_B 18 (_L Wr) (_L Wc)) (_B 20 (_L Ws) (_L Wd)))) (_B 24 (_B 22 (_L (_p oA)) (_B 23 (_L (_p (_a oD oH))) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010b010a0217) (_J 6 (_J 19 (_V 12 0x1902151421164b0b230e41060b1256132d041e0c050d0507) (_V 12 _h8)) (_J 6 (_J 1 (_V 13 _h9) (_J 1 (_V 3 0x20e01060101) (_J 1 (_C 4 48 (_J 0 (_J 5 (_V 11 Wl) (_J 5 (_V 12 WR) (_J 5 (_V 11 (kS Wl 88 0xd 24 0xd)) (_V 11 (kS WR 112 0x5020703000411051111 41 0xf))))) (_V 5 0x30e0101011901000118)) (_J 0 (_V 12 WS) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 WZ)))) (_C 4 16 (_J 0 (_J 5 (_V 11 (iY Wl 32 0x70c041e0511110b150f080701)) (_J 5 (_V 12 (iY WR 48 0x70304110511110b15060d09050701)) (_J 5 (_V 11 (iY Wl 24 0x70c041e05111106150f0807010d)) (_V 11 WJ)))) (_V 5 0x10e0106011901000118)) (_J 0 (_V 12 (iY WS 64 0x40012011a04040d0b050701)) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 (kS WJ 96 0x11171119 16 0x3500000d)))))))) (_J 16 (_C 4 0 (_V 12 _hf) (_J 0 (_V 11 _hg) (_C 11 0 (_V 4 0x10b0100010a021b) (_V 11 _hh)))) (_J 16 (_V 3 0x10e01100106) (_V 3 0x10e01100118)))))) 23 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O) T.1 (_2 T.2 U) (_2 V W) (_2 b d) f (_2 m iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mnu(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=16):0<=uyN.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[sS.value,uyN,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=Q0 R
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private lemma mot(b:HR i v k r e w g a c x D h)(d:afS i v k r e w g a c x D h)
 (j:h=16):0<=uyN.value i v k r e g c x D:=by
 obtain⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[sS.value,uyN,if_pos J]
  linarith only[I]
 by_contra! R
 have L:0<=-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=Q0 R
 exact Hc 14 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 11 (_B 10 (_L e) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L Wu) (_L Wt)) (_B 3 (_L (_p oH)) (_B 4 (_L Wd) (_L (_p oI))))) (_B 8 (_B 6 (_L Wk) (_B 7 (_L Ww) (_L Wx))) (_B 9 (_L Wa) (_B 10 (_L Wb) (_L W5))))) (_B 17 (_B 14 (_B 12 (_L Wc) (_B 13 (_L Wv) (_L WO))) (_B 15 (_L (_p oA)) (_B 16 (_L Wi) (_L (_p pI))))) (_B 20 (_B 18 (_L Wj) (_B 19 (_L We) (_L Wf))) (_B 21 (_L (_p rX)) (_B 22 (_L Wg) (_L _0)))))) (_J 13 (_J 0 (_J 1 (_V 12 WK) (_J 1 (_V 3 0x40801000101) (_V 12 (iY WK 65 0x1e000a060805150697050007)))) (_J 0 (_C 11 (-1) (_V 4 0x10e011501130216) (_J 1 (_V 13 _hj) (_J 1 (_V 12 _hk) (_V 12 WL)))) (_J 0 (_V 13 _hm) (_V 12 WT)))) (_J 0 (_V 12 (kS WK 81 0xe0305040280880515069705 24 0x6f)) (_J 0 (_V 12 (kS WL 128 0x180622081b0d 24 0xe0000000065)) (_J 0 (_V 13 _ho) (_V 12 (kS WT 112 0x24003e000001 58 0x1b)))))) 22 (_6 A B C (_2 E F) G (_2 H.1 H.2) K.1 (_2 K.2 L) M (_2 N O) P (_2 Q S) T (_2 V.1 V.2) W (_2 f iX)) (by decide+kernel)
private lemma mou(l:HR i v k r e w g a c x D h)(m:afZ i v k r e w g a c x D h)
 (p:h=16):0<=uyN.value i v k r e g c x D:=by
 obtain⟨F,n,o,S,q,s,t,G,M,O,B,H,j⟩:=l
 obtain⟨Q,P,u,T,y,A,z,Ua,Ub,Uc,K,L,U,b,N⟩:=m
 have C:0<=h-16/\0<=16-h:=by omega
 have f:0<g:=by omega
 suffices d:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[sS.value,uyN,if_pos f]
  linarith only[d]
 by_contra! I
 have E:0<=-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=Q0 I
 exact Hc 15 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 11 (_B 10 (_L e) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wy) (_B 2 (_L (_p oI)) (_L Wa))) (_B 5 (_B 4 (_L Wb) (_L W5)) (_B 6 (_L (_p oH)) (_L Wd)))) (_B 10 (_B 8 (_L Wh) (_B 9 (_L WV) (_L Wz))) (_B 12 (_B 11 (_L WA) (_L (_p rX))) (_B 13 (_L WB) (_L (_p pI)))))) (_B 21 (_B 17 (_B 15 (_L Wk) (_B 16 (_L Wj) (_L (_p pR)))) (_B 19 (_B 18 (_L Wi) (_L WC)) (_B 20 (_L WD) (_L We)))) (_B 24 (_B 22 (_L Wf) (_B 23 (_L (_p oJ)) (_L Wc))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 0 (_V 13 0xf82c30189840042028201132d123e0948003c1148070c0176050c04) (_J 0 (_V 13 0x3c0d3e0b0c062610300201132d123e0948000c0f0c0176050c04) (_J 0 (_J 12 (_C 4 42 (_J 8 (_V 13 0x110b08066f0211091a0809000a11060e0c0702010a0503180204) (_J 8 (_V 13 0xa0d0e0b05060a0203120e090c080600060e0a0f020110050204) (_J 8 (_V 13 0x190d290b11065e020c0c290918080f0e250f1e07050122050504) (_C 2 44 (_V 13 0xf0d2d0b110609105e022d091c003f0f120703010b1622190304) (_C 10 0 (_C 11 22 (_V 13 0x2067403310c02081b110915120703012d05121b0c1a32190304) (_V 13 0x2060110740302081b11310e2914120703012d05521b0c1a0304)) (_V 13 0x1b0b0d066a032c0c1b090e00120e240706013f051e1a25190604)))))) (_V 13 0xa0d0d0b2d03200c0d090d00060e080f0c070201220511180204)) (_V 13 0x190d11060203290c29090c1718000f0e250f1e0705012e050504)) (_V 13 0x1e036682e084300082c4eac4a68252000f047601c900406082852404)))) 24 (_6 A (_2 B C.1) (_2 C.2 E) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O) P (_2 Q S) (_2 T U) (_2 b j.1) j.2 (_2 n o) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma ldX(height:h=16):uyN.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mnt d b height
 ·exact mnu d b height
 ·exact mot d b height
 ·exact mou d b height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost5x70
section ProofsTEdgeCost6x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private lemma mow(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (n:h=16):0<=uyO.value i v k r e g c x D:=by
 obtain⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0<=h-16/\0<=16-h:=by omega
 have y:¬0<g:=by omega
 suffices u:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+1*x by
  simp only[sS.value,uyO,if_neg y]
  linarith only[u]
 by_contra! z
 have H:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+1*x):=Q0 z
 exact Hc 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 10 (_L e) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wp) (_B 2 (_L Wn) (_L (_p pI)))) (_B 5 (_B 4 (_L (_p qE)) (_L (_p (_g qE)))) (_B 6 (_L WW) (_L Wm)))) (_B 10 (_B 8 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 2 oD) (_m 13 oA)) (_m 15 pR)) (_m 9 qE)) (_m 18 oH)) (_m 19 oJ)) (_m 6 rM)) (_m 18 (_n 0))) (_m 5 pI)) (_m 1 oI))))) (_B 9 (_L (_p oH)) (_L We))) (_B 12 (_B 11 (_L Wf) (_L Wg)) (_B 13 (_L Wh) (_L (_p oI)))))) (_B 21 (_B 17 (_B 15 (_L Wa) (_B 16 (_L Wb) (_L Wo))) (_B 19 (_B 18 (_L Wr) (_L Wc)) (_B 20 (_L Ws) (_L Wd)))) (_B 24 (_B 22 (_L (_p oA)) (_B 23 (_L (_p (_a oD oH))) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010b010a0217) (_J 6 (_J 19 (_V 12 0x190216141f164b0b230e4106071257132d041e0c050d0507) (_V 12 (iY _h8 24 0x3f))) (_J 6 (_J 1 (_V 13 (iY _h9 40 0x1)) (_J 1 (_V 3 0x20e01060101) (_J 1 (_C 4 48 (_J 0 (_J 5 (_V 11 (iY Wl 24 0x1f)) (_J 5 (_V 12 (iY WR 40 0x1f)) (_J 5 (_V 11 (kS Wl 88 0xd 26 0x3)) (_V 11 (kS WZ 112 0x11171119 16 0x3600000d))))) (_V 5 0x30e0101011901000118)) (_J 0 (_V 12 (iY WS 56 0x3)) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 (iY WZ 40 0x1))))) (_C 4 16 (_J 0 (_J 5 (_V 11 (iY Wl 24 0x70c041e0511110b150f0807011f)) (_J 5 (_V 12 (sD WJ 16 0 0xb15060d090517040e1f1f100107)) (_J 5 (_V 11 (iY Wl 26 0x1c30107814444418543c201c043)) (_V 11 (iY WJ 40 0x3))))) (_V 5 0x10e0106011901000118)) (_J 0 (_V 12 (iY WS 56 0x40012011a04040d0b05070103)) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 (kS WJ 96 0x11171119 16 0x3400000d)))))))) (_J 16 (_C 4 0 (_V 12 (iY _hf 58 0x1)) (_J 0 (_V 11 (iY _hg 56 0x3)) (_C 11 0 (_V 4 0x10b0100010a021b) (_V 11 (iY _hh 40 0x1))))) (_J 16 (_V 3 0x10e01100106) (_V 3 0x10e01100118)))))) 23 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O) T.1 (_2 T.2 U) (_2 V W) (_2 b d) f (_2 m iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mox(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=16):0<=uyO.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[sS.value,uyO,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=Q0 R
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private lemma moy(b:HR i v k r e w g a c x D h)(d:afS i v k r e w g a c x D h)
 (j:h=16):0<=uyO.value i v k r e g c x D:=by
 obtain⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[sS.value,uyO,if_pos J]
  linarith only[I]
 by_contra! R
 have L:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=Q0 R
 exact Hc 14 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 11 (_B 10 (_L e) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L Wu) (_L Wt)) (_B 3 (_L (_p oH)) (_B 4 (_L Wd) (_L (_p oI))))) (_B 8 (_B 6 (_L Wk) (_B 7 (_L Ww) (_L Wx))) (_B 9 (_L Wa) (_B 10 (_L Wb) (_L W6))))) (_B 17 (_B 14 (_B 12 (_L Wc) (_B 13 (_L Wv) (_L WO))) (_B 15 (_L (_p oA)) (_B 16 (_L Wi) (_L (_p pI))))) (_B 20 (_B 18 (_L Wj) (_B 19 (_L We) (_L Wf))) (_B 21 (_L (_p rX)) (_B 22 (_L Wg) (_L _0)))))) (_J 13 (_J 0 (_J 1 (_V 12 (iY WK 24 0x5)) (_J 1 (_V 3 0x40801000101) (_V 12 (kS WL 121 0x5000a0000000f 24 0xf)))) (_J 0 (_C 11 (-1) (_V 4 0x10e011501130216) (_J 1 (_V 13 (iY _hj 40 0x3)) (_J 1 (_V 12 (iY _hk 40 0x1d)) (_V 12 (iY WL 24 0x5))))) (_J 0 (_V 13 (iY _hm 24 0x1d)) (_V 12 (iY WT 24 0x3))))) (_J 0 (_V 12 (kS WK 81 0xe0305040280880515069705 26 0x1b)) (_J 0 (_V 12 (kS WL 128 0x180622081b0d 25 0x70000000033)) (_J 0 (_V 13 (iY _ho 24 0x5)) (_V 12 (kS WT 112 0x24003e000001 24 0x6c00000003)))))) 22 (_6 A B C (_2 E F) G (_2 H.1 H.2) K.1 (_2 K.2 L) M (_2 N O) P (_2 Q S) T (_2 V.1 V.2) W (_2 f iX)) (by decide+kernel)
private lemma moz(j:HR i v k r e w g a c x D h)(l:afZ i v k r e w g a c x D h)
 (o:h=16):0<=uyO.value i v k r e g c x D:=by
 obtain⟨E,m,n,T,p,q,s,F,M,O,B,K,f⟩:=j
 obtain⟨U,P,Q,S,t,A,u,y,z,Ua,G,L,V,b,N⟩:=l
 have H:0<=h-16/\0<=16-h:=by omega
 have I:0<g:=by omega
 suffices d:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[sS.value,uyO,if_pos I]
  linarith only[d]
 by_contra! J
 have C:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=Q0 J
 exact Hc 15 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 11 (_B 10 (_L e) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wy) (_B 2 (_L (_p oI)) (_L W6))) (_B 4 (_L (_p oH)) (_B 5 (_L Wd) (_L WV)))) (_B 9 (_B 7 (_L Wa) (_B 8 (_L Wb) (_L Wh))) (_B 11 (_B 10 (_L Wz) (_L WA)) (_B 12 (_L (_p rX)) (_L WB))))) (_B 20 (_B 16 (_B 14 (_L (_p pI)) (_B 15 (_L Wk) (_L WI))) (_B 18 (_B 17 (_L Wi) (_L (_p pR))) (_B 19 (_L Wj) (_L WC)))) (_B 23 (_B 21 (_L WD) (_B 22 (_L We) (_L Wf))) (_B 25 (_B 24 (_L (_p oJ)) (_L Wc)) (_B 26 (_L _0) (_L _0)))))) (_J 0 (_V 13 0xf82c30109844042028601142d133e0948003c1048080c0182030c02) (_J 0 (_V 13 0x3c0d3e0b0c042611300601142d133e0948000c120c0182030c02) (_J 0 (_J 12 (_C 2 44 (_V 13 0x50d100b06040311240610090a0017120608010105170d190102) (_J 5 (_V 13 W0) (_J 5 (_V 13 0xf0d100b05040713100912050400090e05120301200305190302) (_J 5 (_V 13 (iY W0 66 0xc018e03f9c09482894145c3000145878a87)) (_J 15 (_V 13 (iY W0 80 0x26050110271f)) (_C 11 22 (_V 13 0x2047407310c02050f100c0f0916120803013003121a32190302) (_V 13 0x2040111740702050f100c0f310e2915120803013003521a0302))))))) (_V 13 0x190d11040207290c29090c1818000f0e25121e08050133030502)) (_V 13 0x1e036682e084700182c52ac4e68252000f0436020900406982832402)))) 25 (_6 A (_2 B C) E (_2 F G) H.1 (_2 H.2 K) (_2 L.1 L.2) (_2 M N) O (_2 P Q) (_2 S T) (_2 U V) b (_2 f.1 f.2) (_2 m n) (_2 iX iX)) (by decide+kernel)
lemma ldY(height:h=16):uyO.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mow d b height
 ·exact mox d b height
 ·exact moy d b height
 ·exact moz d b height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvH:sS:=⟨2022,13554,-15576,-9097,20000,-18899,6065,0,4549,1011⟩
private lemma mqv(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (n:h=16):0<=uvH.value i v k r e g c x D:=by
 obtain⟨L,o,W,p,N,f,m,d,q,E,P,O,M⟩:=j
 obtain⟨F,V,b,A,s,t,G,C,H,U⟩:=l
 have B:0<=h-16/\0<=16-h:=by omega
 have y:¬0<g:=by omega
 suffices u:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[sS.value,uvH,if_neg y]
  linarith only[u]
 by_contra! z
 have K:0<=-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=Q0 z
 exact Hc 23 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 10 (_L e) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wp) (_B 2 (_L Wa) (_L Wb))) (_B 5 (_B 4 (_L Wn) (_L (_p pI))) (_B 6 (_L (_p qE)) (_L (_p (_g qE)))))) (_B 10 (_B 8 (_L WW) (_B 9 (_L Wm) (_L WX))) (_B 12 (_B 11 (_L (_p oH)) (_L We)) (_B 13 (_L Wf) (_L Wg))))) (_B 21 (_B 17 (_B 15 (_L Wh) (_B 16 (_L (_p oI)) (_L Wo))) (_B 19 (_B 18 (_L Wr) (_L Wc)) (_B 20 (_L Ws) (_L Wd)))) (_B 24 (_B 22 (_L (_p oA)) (_B 23 (_L (_p (_a oD oH))) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010d010c0217) (_J 8 (_J 19 (_V 12 0x163642845b1b0a51e8082960130380e3649142810108ba0e2012cc2920163d50e4ec6b428676750a384efc28f0509) (_V 12 0x471428402a20a50f36028d1d410a04d3c82883f4b0a48de5029323890a185ec428e03f30a3e161428a0109)) (_J 8 (_J 3 (_V 13 0x11c50a101f9828d07e60a041f9828817b10a0d274c29207e60a448e2428634f20a2c0fcc28f900d0a29a7902970109) (_J 3 (_V 3 0x20101080103) (_J 3 (_C 4 48 (_J 0 (_J 7 (_V 12 0x11c50a10f36028d010107e60a0cd3c828749d30a001f9829123890a185ec428e03f30a3d18e828a0109) (_J 7 (_V 13 WG) (_J 7 (_V 12 0x11c50a10f36028d010107e60a0cd3c828749d30a00f36029123890a185ec428e03f30a3c452028a0109) (_V 12 (kS WG 196 0x471428410c40df60e0800000044e35001d38d4011 61 0x40d))))) (_V 5 0x3010103011901000118)) (_J 0 (_V 12 W1) (_C 11 0 (_V 4 0x10d0100010c021a) (_V 12 (kS WG 199 0x8e2850821881bec1c10000000800000090000001 16 0xd1c90000000000d))))) (_C 4 16 (_J 0 (_J 7 (_V 12 _hs) (_J 7 (_V 13 (iY WG 76 0x2c10540044e35001d38d4011246f005c7d4400d2b6900145108001)) (_J 7 (_V 12 (kS _hs 121 0x1d9f 31 0x2bb9)) (_V 12 (iY (BH WG 30 166 0x2c10540044e35001d38d4011) 0 0x4dd30014fe2801d78b9))))) (_V 5 0x1010108011901000118)) (_J 0 (_V 12 (iY W1 106 0x1054000128800036a5a00185dec00d234300145108001)) (_C 11 0 (_V 4 0x10d0100010c021a) (_V 12 (iY (BH WG 30 169 0x5820a800800000090000001) 0 0x94000014fe2801078b9)))))))) (_J 16 (_C 4 0 (_V 12 0x11c5028449d30a50a8ec2955ec40a41274c2888e240a1bcd8028b0fcc0a3d6c1c28abde10a64079b003970409) (_J 0 (_V 11 (iY (BH W1 30 227 0x9) 0 0x14420005374c00549c6004db80800f68ed)) (_C 11 0 (_V 4 0x10d0100010c021b) (_V 11 0x11c50a105ec429007e60a21274c29207e60a688e242863cd80a2c0fcc28f97f30a29e6c029b0109)))) (_J 16 (_V 3 0x10101100108) (_V 3 0x10101100118)))))) 23 (_6 A (_2 B.1 B.2) (_2 C E) (_2 F.1 F.2) G (_2 H K) (_2 L M.1) (_2 M.2 N) O (_2 P U) (_2 V W) (_2 b d) f (_2 m iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mqw(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=16):0<=uvH.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[sS.value,uvH,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=Q0 R
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private lemma mqx(n:HR i v k r e w g a c x D h)(o:afS i v k r e w g a c x D h)
 (q:h=16):0<=uvH.value i v k r e g c x D:=by
 obtain⟨L,b,P,s,K,d,t,Q,p,f,F,u,S⟩:=n
 obtain⟨m,y,E,M,A,z,Ua,Ub,Uc,Ud,Ue,H,T,C,N,Uf,Ug,O⟩:=o
 have B:0<=h-16/\0<=16-h:=by omega
 have l:0<g:=by omega
 suffices j:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[sS.value,uvH,if_pos l]
  linarith only[j]
 by_contra! I
 have G:0<=-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=Q0 I
 exact Hc 24 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 11 (_B 10 (_L e) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wt) (_B 2 (_L Wa) (_L Wb))) (_B 5 (_B 4 (_L WO) (_L WI)) (_B 6 (_L (_p oI)) (_L WX)))) (_B 10 (_B 8 (_L Ww) (_B 9 (_L Wx) (_L Wg))) (_B 12 (_B 11 (_L (_p oH)) (_L Wi)) (_B 13 (_L WN) (_L Wu))))) (_B 21 (_B 17 (_B 15 (_L Wc) (_B 16 (_L Wd) (_L We))) (_B 19 (_B 18 (_L Wf) (_L Wv)) (_B 20 (_L (_p oJ)) (_L (_p oA))))) (_B 24 (_B 22 (_L (_p pI)) (_B 23 (_L Wj) (_L (_p rX)))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114010901110218) (_C 3 17 (_J 13 (_J 3 (_J 0 (_C 3 0 (_J 12 (_V 12 WM) (_C 11 0 (_V 4 0x109010c0111021b) (_V 12 (kS WM 226 0x1798800f1057001138d4009 17 0x1b3a60003f2b0002fcac001)))) (_V 13 W2)) (_J 0 (_V 3 0x401010d0100) (_V 12 WH))) (_V 12 (kS WH 197 0x119d803a69de00415428018341c007 30 0x2c00000002025))) (_J 13 (_C 3 0 (_J 12 (_J 4 (_J 3 (_J 0 (_V 12 WM) (_J 0 (_V 3 0x40101000104) (_V 12 (kS WH 196 0xea98001 30 0xba3800e142800100000000435d)))) (_V 12 _hw)) (_V 12 (iY WM 166 0x280179880015e62003c00000001428002c000400f))) (_C 11 0 (_V 4 0x109010c0111021b) (_J 4 (_J 3 (_J 0 (_V 12 (kS WM 226 0x1798800f1057001138d4009 17 0x1b3a60003f2b0002fcac001)) (_J 0 (_V 3 0x40101000104) (_V 12 (iY WH 78 0x8cec01d13b00020c22c00d125c007c544c0153de90024ba3800e1428001)))) (_V 12 (kS _hw 166 0x6cf4003cca580111057005538d4009 60 0x4a53))) (_V 12 0x20117b10a341f9828749d30a38471428b11c40a10f36029003f30a165fcc28a79b00a6c1f9829a0106)))) (_J 4 (_J 3 (_J 0 (_V 13 W2) (_J 0 (_V 3 0x40101000104) (_V 12 0x2010828f038d0a5006a7a0389014bd80e06975c292c93a0a200ef428e7c630a00a5ec2841ba50a140525f039a0706))) (_V 12 (iY WH 30 0x8cec01d34ef0020c22c002125c007c544c0153de90024ba380051428001000000002025))) (_V 13 (iY W2 166 0x1e000000003800000002488002c000c00f)))) (_J 13 (_V 13 0x11c50a54750429703f30a3cf36028962e50a04750428d17b10a48e81c28e2eaa0a580fcc285649d0a2865382990106) (_V 12 (kS WH 211 0x9b380343a8200d800000007e1c0000d07 30 0x222b005800000002025))))) (_V 12 0x2f6829525270a3de6c02895ec00a08bd882923a820a200a5c28e17b00a2c1f98285038d0a4d7ea42990206))) 24 (_6 A (_2 B.1 B.2) (_2 C E) (_2 F G) H.1 (_2 H.2 K) (_2 L M) (_2 N O) P (_2 Q S.1) (_2 S.2 T) (_2 b d) f (_2 m p) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mqy(V:HR i v k r e w g a c x D h)(W:afZ i v k r e w g a c x D h)
 (f:h=16):0<=uvH.value i v k r e g c x D:=by
 obtain⟨H,b,d,j,B,l,m,O,K,L,C,M,n⟩:=V
 obtain⟨P,o,p,U,q,A,s,t,u,y,z,E,Q,S,N⟩:=W
 have F:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[sS.value,uvH,if_pos J]
  linarith only[I]
 by_contra! R
 have G:0<=-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=Q0 R
 exact Hc 24 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L x) (_B 8 (_L D) (_L g))) (_B 11 (_B 10 (_L e) (_L c)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L Wy) (_L Wg)) (_B 3 (_L (_p oI)) (_B 4 (_L Wz) (_L WA)))) (_B 7 (_B 6 (_L Wa) (_L Wb)) (_B 8 (_L WX) (_B 9 (_L (_p oH)) (_L (_p rX)))))) (_B 15 (_B 12 (_B 11 (_L (_p pI)) (_L Wh)) (_B 13 (_L WB) (_B 14 (_L Wd) (_L Wj)))) (_B 18 (_B 16 (_L WC) (_B 17 (_L WD) (_L Wi))) (_B 19 (_L (_p oJ)) (_B 20 (_L Wc) (_L _0)))))) (_J 0 (_V 13 0x55fe0a243f3028dee820a040579b0385026f0a40e81c28f55fe0a0d6cc028047140a457b1028b0fcc0a0b0ba82880407) (_J 0 (_V 13 0x47140a2957f82890fcc0a37ba0828150700a1409bc2903a070a3d57f82835ec40a00507028e0fcc0a0b0ba82880407) (_J 0 (_J 12 (_C 4 41 (_V 13 0x354f0a29d9ec2894e200a36da20281f8920a15d9ec283285b0a02096c28e47130a2c2f642825b070a4970cc2940307) (_V 13 0x11c50a2869e42893cd80a0559a828649d30a3069e42831a790a0045a428e17b10a2c0fcc2824e200a20897c2940107)) (_V 13 0x58d90a2912f828d0130380e043b04285a6bc0a329af02835e270a4d87f82809bcb0a39d9d428b13bf0a08045a343880507)) (_V 13 0x93300a2b5f6828902b6760e0404c23038511d50a4375e428fd7da0a0d7b20280420c0a4404713038b2f640a0809cb783880c07)))) 20 (_6 A B C (_2 E.1 E.2) F.1 F.2 G (_2 H K) L M N (_2 O P) Q (_2 S U) b (_2 d iX)) (by decide+kernel)
lemma hE2(height:h=16):uvH.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mqv d b height
 ·exact mqw d b height
 ·exact mqx d b height
 ·exact mqy d b height
