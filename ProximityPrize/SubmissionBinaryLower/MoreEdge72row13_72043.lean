import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
namespace fNj
def Wx:=0x20782830201039c0a180e6c28b36b00a000e70291103b0a146d602890ad20a38073828f039b0a34dac02970108
def WZ:=0x2078283039b0a302b4828236b00a0040ec28517bd0a242b4828e01ce0a3c1cdc28d039c0a60bde82970108
def TP:=0x1cdc28b039a0a0c30221cd028720760a341cdc285081f0a00616828c4e6e0a3815a82810ad10a6673702980302
def _h3:=0x3de70a2efda02831c08e4120a1d2ef828d3de70a161cd028a12f30a00e34828c0ca20a0681c42990702
def W0:=0x39b0a0c1020dac02870ad20a340ad4280081e0a305ef428e01ce0a041cdc291039c0a64bde82980102
def W1:=0x4080ad20a340e7028536af0a280ad4280081e0a30044c6d6428e01ce0a04f798291039c0a6cdac829a0102
def W2:=0xf79c28b7bc70a0c70212ef828d628a0a1a1cd028a12f30a00e34828c43a10a383288281a0710a6e1d0829a0702
def WK:=0x4d028b0e1f0a51180428315a80a200ad42840ad20a4804d028507370a2820782802aa90a4c07382810102
def WO:=0xef70a3818c42871b580a195d802830ef70a0457442891dec0a142318280081e0a3c2b4828d01ce0a204a40290010a
def _h9:=0xd03012d0a099024b402503dc82c34140418288660e520d15040307
def W4:=0x56028c910b01ff0a041f4c28801580a18083c28501580a131c03b838042828a310226190703
def _hb:=0x4fc2848e0301078e0205100a02385009f428603a10a3406a4290470c04d20a281d082960109
def WL:=0x2381019d829002150a3c600813ec28b8e0601410a040ef428d0cf80a2b541425ec2890308
def WP:=0x3bd0a46381033c82820b710a0013ec28c8e0602150a382b8c28a14660a4b541414682890308
def WQ:=0x1c024c080a00420764010a102d041e0d050a53060105
def W5:=0xa06760a01e80a0a1025682c281c9c01503c041028e0f049f030305
def _hg:=0x166fac383014b300e3c41505839512ea760e0823c37838a106b700e2446da8038d11b6a00e382cdf58385077a920e4804fe0c3870506
def WR:=0x47cbc3832a9a0a3c0f21f838201c9c60e280d22c038903e9780e340dcd2838e023e5e0e1405fba83923fe70a1c0fa5e03910106
def W6:=0x11f2f0e0c0d22c039403c87e0e09ff3828a7fce0a2405fba83810493e00e01ff38293023e5e0e14ff9c2870106
def W7:=0x11f2f0e0dff38282800a7fce0a04124f803807fce0a4c08f9783850348b00e2c05fba83923fe70a1c1a45803980106
def _hk:=0x11f2f0e0e0029ff382810493e00e35ff38299023e5e0e140f21f838b017eea0e48ff9c2870513ae0e441e43f039a0106
def WS:=0x2402790b10016905a50010114804300c080d83080107
def _hm:=0x10025b0d350c100524016c0e01af0a100458293180301540a2008b029a0307
def _hn:=0x5fd90a0caad8282560c2ab60a2c061a803802ab60a52fec828501181f0e1dff30292155b0a2808c0f83980106
def _ho:=0x5fd90a0d5830aad828b0186a00e3caad8299bfb20a14050b543877fcc0a48556c28a01b1560e440a16a839a0106
def W8:=0x2ab60a08aad829203e9080e2005fd903812ab60a117f64280011f8b0e380d217438f40110a0c1a42e83990306
def W9:=0xaad828201f3af0e480d217438902fec80e2d7f6428a017f640e44aad828403e9080e34047e2c38040110a0c09a6903930306
def _hr:=0x23f160e3c0cda5038480220a0c177f403890234a00e1d61d4293fc290a480cda503850336940e080bfb203818d280a42008828a060b
def WT:=0x373130e1005b62c38305789b0e24507ec03870373130e14141ba43800373130e0808162038101df3d0e3409fbf038c6ac70a2806207c38e050b
def _ht:=0x304010305090e0703050302020106100515070e0a1b
def WU:=0x5a9e0a0804c0e438b28460a04041fd03850171220e00a118290b53b0a11e34828c14230a340579683880107
def WJ:=0x16a7828228460a04a1142850171220e00a118290b53b0a1004c0e438978d20a30508c28d015e5a0e200981c83970107
def _hw:=0x5a9e0a08a11828614230a04a1142850171220e000442d4ec2840130390e25e34828c01869f0e200981c83970107
def WV:=0x28460a0c0756b038f0c0802af190e4005a9d838d28460a196a7c281010fda0e38040cd43853c690a100ac260382030a
def _hy:=0xa1182830c08d96d0a2e442428d28460a196a7c281010fda0e380ec93838502af190e4cf1a4284038a050e081578c8397030a
def WW:=0x43f6839128460a0c0ead603880340220e0005a9d838b28460a180abc6438c0103350e14172c243923c690a100e2814382030a
def W3:=0x340220e1805620038523a70a584b8bf03830340220e0412eccc38b01e7a20e0007145838f01d3aa0e3809706838a64af0a1c0e5e803890508
end fNj
open fNj
open ProximityPrize.SubmissionBinaryLower.ar2
namespace fNk
abbrev Wa:_F:=(_p (_a (_s (_s (_m 2 oW) oJ) (_m 4 lT)) (_m 3 oH)))
abbrev Wb:_F:=(_p (_s (_s (_n 1) oH) lT))
abbrev Wc:_F:=(_p (_s (_n 1) qE))
abbrev Wd:_F:=(_p (_s (_s oA qE) (_m 2 sZ)))
abbrev We:_F:=(_p (_s (_a (_m 2 sZ) qE) oA))
abbrev Wf:_F:=(_p (_a rM oI))
abbrev Wg:_F:=(_p (_a (_s pI oD) (_m 4 oI)))
abbrev Wh:_F:=(_p (_s oD (_m 4 oI)))
abbrev Wj:_F:=(_p (_s oI (_n 128)))
abbrev Wk:_F:=(_p (_s (_n 128) oI))
abbrev Wi:_F:=(_p (_s qE lT))
abbrev Wl:_F:=(_p (_s oI (_n 256)))
abbrev Wm:_F:=(jQ (_p (_g lT)) (Bp (_p (_s oA (_n 2))) (_p (_g oJ))))
abbrev Wn:_F:=(jQ (_p rM) (jQ (_p (_s (_s (_s oA oJ) oW) oI)) (jQ (_p (_s (_a (_s oW oA) oJ) (_m 3 oI))) (_p (_s pR (_m 4 oI))))))
abbrev Wo:_F:=(jQ (_p (_s (_s (_s oA oJ) oW) oI)) (jQ (_p (_s (_a (_s oW oA) oJ) oI)) (Bp (_p (_a (_s oW oA) oJ)) (_p (_s (_s oA oJ) oW)))))
abbrev Wp:_F:=(jQ (_p rM) (jQ (_p (_s (_s (_s oA oJ) oW) oI)) (_p (_s (_a (_s oW oA) oJ) oI))))
abbrev Wq:_F:=(_p (_s (_a oA oH) oJ))
abbrev Wr:_F:=(jQ (_p oJ) (_p (_a oW oJ)))
abbrev Ws:_F:=(_p (_a oW oH))
abbrev Wt:_F:=(jQ (_p (_s oD (_m 8 oI))) (jQ (_p rM) (jQ (_p (_s (_a (_s (_m 5 oI) oW) oA) oJ)) (_p (_s (_a (_s oW oA) oJ) (_m 9 oI))))))
abbrev Wu:_F:=(_p (_a (_s (_s oJ (_m 2 oD)) rX) oA))
abbrev Wv:_F:=(_p (_s (_s (_a (_m 2 oD) rX) oA) oJ))
abbrev Ww:_F:=(_p (_s (_s (_a (_m 2 oA) oH) (_m 4 lT)) oJ))
abbrev Wy:_F:=(jQ (_p (_s oA (_n 2))) (jQ (_p (_g oA)) (jQ (_p (_s oJ (_n 2))) (_p (_g oJ)))))
abbrev Wz:_F:=(jQ (_p (_s oD (_m 12 oI))) (jQ (_p (_s (_m 4 oI) oD)) (_p (_s pI oD))))
abbrev WA:_F:=(jQ (_p (_s oD (_m 8 oI))) (jQ (_p (_s rM (_m 6 oI))) (jQ (_p (_a (_a (_s (_s (_m 3 oI) rX) (_m 2 oD)) oJ) oA)) (_p (_a (_a (_s (_m 6 oI) (_m 2 oD)) oA) oH)))))
abbrev WB:_F:=(_p (_a (_s oW oA) oJ))
abbrev WC:_F:=(_p (_s (_s oA oJ) oW))
abbrev WD:_F:=(jQ (_p (_s oD (_m 8 oI))) (_p (_s (_m 4 oI) oD)))
abbrev WE:_F:=(_p (_a (_a (_s rM oD) oA) oH))
abbrev WF:_F:=(_p (_s (_a (_a (_s (_a (_m 4 oD) (_m 4 oA)) (_m 2 qE)) (_m 5 oH)) (_n 2)) (_m 5 oJ)))
abbrev WG:_F:=(jQ (_p (_g lT)) (_p (_s oA (_n 2))))
abbrev WH:_F:=(jQ (_p (_s rM oD)) (_p (_s (_a oA oH) oI)))
abbrev WI:_F:=(_p (_s (_n 256) oI))
abbrev WM:_F:=(jQ (_p (_s oD (_m 8 oI))) (jQ (_p rM) (jQ (_p (_s (_a (_s oI oW) oA) oJ)) (_p (_s (_a (_s oW oA) oJ) (_m 5 oI))))))
abbrev WN:_F:=(jQ (_p (_g lT)) (Bp (_p (_s rX (_n 1))) (_p (_s (_n 1) rX))))
abbrev WX:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 924 oW) (_m 6077 oA)) (_m 7000 qE)) (_m 4155 oD)) (_m 1847 oH)) (_m 14000 lT)) (_m 2770 rM)) (_m 2078 pI)) (_m 462 pR))))
abbrev WY:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 oW) (_m 66 oA)) (_m 76 qE)) (_m 45 oD)) (_m 93 oH)) (_m 100 lT)) (_m 30 rM)) (_m 28 pI)) (_m 5 pR))))
abbrev Waa:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 13 oW) (_m 83 oA)) (_m 96 qE)) (_m 57 oD)) (_m 13 oH)) (_m 132 lT)) (_m 38 rM)) (_m 23 qE)) (_m 34 pI)) (_m 7 pR))))
abbrev Wab:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 142 oW) (_m 929 oA)) (_m 1071 qE)) (_m 637 oD)) (_m 1376 oH)) (_m 1296 lT)) (_m 425 rM)) (_m 2000 qE)) (_m 319 pI)) (_m 71 pR))))
abbrev Wac:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 32718 oW) (_m 215216 oA)) (_m 247934 qE)) (_m 147038 oD)) (_m 32718 oH)) (_m 300000 lT)) (_m 98026 rM)) (_m 73519 pI)) (_m 16359 pR))))
abbrev Wad:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 16 oW) (_m 105 oA)) (_m 121 qE)) (_m 72 oD)) (_m 147 oH)) (_m 165 lT)) (_m 48 rM)) (_m 172 qE)) (_m 36 pI)) (_m 8 pR))))
abbrev Wae:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10934 oW) (_m 71711 oA)) (_m 82645 qE)) (_m 49074 oD)) (_m 10934 oH)) (_m 100000 lT)) (_m 32716 rM)) (_m 10934 qE)) (_m 24537 pI)) (_m 5467 pR))))
abbrev Waf:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10310 oW) (_m 67572 oA)) (_m 77881 qE)) (_m 46395 oD)) (_m 100000 oH)) (_m 94498 lT)) (_m 30930 rM)) (_m 100000 qE)) (_m 23198 pI)) (_m 5155 pR))))
end fNk
open fNk
section ProofsMoreEdge72row13_72043
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvE:sS:=⟨924,6077,-7000,-4155,1847,-14000,2770,0,2078,462⟩
private lemma mpM(l:HR i v k r e w g a c x D h)(m:afY i v k r e w g a c x D h)
 (o:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain⟨N,p,W,q,M,f,n,b,s,C,P,O,K⟩:=l
 obtain⟨E,V,d,A,t,u,L,F,G,U⟩:=m
 have B:0<=h-128/\0<=128-h:=by omega
 have y:¬0<g:=by omega
 suffices j:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[sS.value,uvE,if_neg y]
  linarith only[j]
 by_contra! z
 have H:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=Q0 z
 exact Hc 24 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 10 (_L x) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wm) (_B 2 (_L Wj) (_L Wk))) (_B 5 (_B 4 (_L (_p pI)) (_L (_p oD))) (_B 6 (_L (_p (_g oD))) (_L Wn)))) (_B 10 (_B 8 (_L Wo) (_B 9 (_L WX) (_L Wd))) (_B 12 (_B 11 (_L We) (_L Wy)) (_B 13 (_L Wc) (_L (_p oH)))))) (_B 21 (_B 17 (_B 15 (_L Wf) (_B 16 (_L (_p pR)) (_L Wp))) (_B 19 (_B 18 (_L Wq) (_L Wb)) (_B 20 (_L Wa) (_L Wr)))) (_B 24 (_B 22 (_L (_p oA)) (_B 23 (_L Ws) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010c010a0217) (_J 7 (_J 20 (_V 12 0xa258283228e0a4d0e8429688b80a31025c28176b10a1e1ce0292993f0a51449c285361a0a38241828f0508) (_V 12 0x207828301340a4c6d6028c0ceb0a045ef428731e00a4863c4294103b0a142b4828e01ce0a3cd5ec28d0108)) (_J 7 (_J 6 (_V 12 0x207828317bd0a546d6028c039c0a040e702870ad20a18dac0292039c0a4440ec28501ce0a3ce92c28d0108) (_J 6 (_V 3 0x20101070106) (_J 6 (_C 5 384 (_J 0 (_J 11 (_V 12 0x81e0a0c6d6028c0201039c0a185ef428b36b00a000e70291103b0a142b4828e01ce0a3c0e6c28d0108) (_J 11 (_V 13 Wx) (_J 11 (_V 13 (iY Wx 32 0x53709ac021c001c00d352b002cd4b0011170c00502d8c00c1ef0001c2c70001025500087bd)) (_V 13 (kS Wx 203 0x40f153a101a173008d04c182207939a1804ce07 60 0x4ad))))) (_V 5 0x3010106011901000118)) (_J 0 (_V 12 WZ) (_C 11 0 (_V 4 0x10c0100010a021a) (_V 13 (kS Wx 196 0x2078a9d080d0b980468260f43b3cf8047027e0391 16 0x3e7c0000000000d))))) (_C 5 128 (_J 0 (_J 11 (_V 12 0x81e0a0c6d6028c0201039c0a1c073828617bd0a2cdac0280039c0a4440ec2850ad20a380e6c28d0108) (_J 11 (_V 13 (iY Wx 76 0x4095400d352b002cd4b001113a700502d8c00c118a001c2c70001)) (_J 11 (_V 13 0x207828307360a3008040e7028701ce0a180e6c28b36b00a001cdc291103b0a1450882890ad20a38a1102970108) (_V 13 (BH Wx 14 2 0x4095400d352b002cd4b0011112a1a2f677445f085b00ea0d0034281163c84d09c2d5))))) (_V 5 0x1010107011901000118)) (_J 0 (_V 12 (iY WZ 106 0x9480000ddf8006268b00141e1800c1d6f001c2c70001)) (_C 11 0 (_V 4 0x10c0100010a021a) (_V 13 (BH Wx 14 2 0x4095400d000000480000008113b1a2f677445f085b00ea0d00df6c1163c84d0a82d5)))))))) (_J 16 (_C 5 0 (_C 0 0 (_V 12 (kS Wx 197 0x103c04240410718002a131400f1e3100201c6000b 48 0xb1c0004800c01526f3005)) (_V 12 0x207828301340a4c099c28c0ad20a4004d028731e00a4840ec28518f10a24073828f357b0a68c7882970108)) (_J 0 (_V 11 (iY (BH WZ 30 227 0x9) 1 0x58e00020df20010255802859cc0079739)) (_C 11 0 (_V 4 0x10c0100010a021b) (_V 12 0x103c0a0c044c569029007360a1db57029207350a6881d828536b00a240e7028f7bc70a35b58029b0208)))) (_J 16 (_V 3 0x10101100107) (_V 3 0x10101100118)))))) 23 (_6 A (_2 B.1 B.2) (_2 C E.1) (_2 E.2 F) G (_2 H K.1) (_2 K.2 L) (_2 M N) O (_2 P U) (_2 V W) (_2 b d) f (_2 n iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mpN(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128/\0<=128-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[sS.value,uvE,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=Q0 R
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private lemma mpO(p:HR i v k r e w g a c x D h)(q:afS i v k r e w g a c x D h)
 (s:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain⟨S,t,L,u,E,f,y,M,o,j,B,z,P⟩:=p
 obtain⟨l,b,Q,N,A,Ua,Ub,Uc,Ud,Ue,Uf,G,V,O,H,Ug,Uh,F⟩:=q
 have K:0<=h-128/\0<=128-h:=by omega
 have m:0<g:=by omega
 suffices d:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[sS.value,uvE,if_pos m]
  linarith only[d]
 by_contra! n
 have C:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=Q0 n
 exact Hc 25 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wz) (_B 2 (_L (_p pR)) (_L WX))) (_B 5 (_B 4 (_L Wc) (_L WA)) (_B 6 (_L WB) (_L WC)))) (_B 10 (_B 8 (_L WG) (_B 9 (_L Wj) (_L Wk))) (_B 12 (_B 11 (_L Wb) (_L Wa)) (_B 13 (_L Wg) (_L WH))))) (_B 21 (_B 17 (_B 15 (_L Wd) (_B 16 (_L We) (_L WD))) (_B 19 (_B 18 (_L (_p oH)) (_L WE)) (_B 20 (_L Wi) (_L (_p oA))))) (_B 24 (_B 22 (_L (_p pI)) (_B 23 (_L Wh) (_L (_p rX)))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x1140103010f0218) (_J 13 (_J 4 (_J 0 (_C 5 0 (_J 7 (_V 13 TP) (_V 12 _h3)) (_J 7 (_V 12 W0) (_C 11 0 (_V 4 0x1030107010f021a) (_C 1 0 (_V 13 W1) (_V 13 W2))))) (_J 0 (_V 3 0x40801040100) (_V 12 WK))) (_J 4 (_C 5 0 (_J 16 (_J 0 (_J 7 (_V 13 TP) (_V 12 _h3)) (_J 0 (_V 3 0x40801000110) (_V 12 0xcc5428b8d820a52fda028397980a212ef829233150a16c9f028a38d20a004bcc2900ca20a05ffec2990702))) (_C 0 0 (_V 12 0x36b028b0a110a502b482840dac0a14207828c081d0a406d6028e01ce0a04873429a25680a64dac02980102) (_V 12 0x4d028b02670a0c2b4828401340a14c78028a081e0a30207429018f10a380738281357b0a68c7882980102))) (_J 7 (_J 0 (_V 12 W0) (_J 0 (_V 11 (iY W0 213 0x1cd84cb8d1678c40019e310014155)) (_V 12 (iY WK 46 0x7b2c0005d5900001658000000000009e300150929005c180c00f0c9c00288adc013)))) (_C 11 0 (_V 4 0x1030107010f021a) (_C 1 0 (_J 0 (_V 13 W1) (_J 0 (_V 12 (kS W1 302 0x10200000009 229 0x155)) (_V 12 0x4d028b1b580a0c40f828802b50a104350287081d0a4804d028531e00a28207828001ce0a04b5782910102))) (_J 0 (_V 13 W2) (_J 0 (_V 12 (kS W2 256 0xf79cdf2b94c71cb7a2c0000009 183 0x547)) (_V 12 0xd72828bbf680a0dc6c828812f30a106c4028738cb0a494940286a7a80a28e3482800ca20a06206829b0702))))))) (_J 4 (_V 13 0x81e0a543bdc29706310a2c6d60283352f0a203bdc2840ad20a3423182861dec0a28621429601ce0a044a402910102) (_V 12 0x207829501340a2c6d602831c3e0a2063c42840ad20a3404d028531e00a28b1e429601ce0a0472282910102)))) (_J 4 (_V 12 (kS WK 196 0x39fd005d153800b171d003032a8009 60 0x12610000000000c3623)) (_J 4 (_J 16 (_V 12 (iY WK 60 0x39fd005d153800b1bb70014219c0160be6005c518800f0f2900182aac0103623)) (_V 12 (iY WK 60 0x39fd005d7bc000b1f7a003069100090be6005c518800f0f290018000c0103623))) (_J 4 (_V 13 0x81e0a5421e429704070a2c6d6028314b90a2021e42840ad20a4811c828626940a282e2429601ce0a045b902910102) (_V 12 0x207829501340a2c6d60283069a0a20387c2840ad20a4804d028531e00a285b5429601ce0a0472282910102)))))) 24 (_6 A (_2 B C) (_2 E F) (_2 G.1 G.2) H (_2 K.1 K.2) (_2 L M) (_2 N O) P.1 (_2 P.2 Q) (_2 S V) (_2 b f) j (_2 l o) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mpP(n:HR i v k r e w g a c x D h)(o:afZ i v k r e w g a c x D h)
 (q:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain⟨S,p,E,s,F,t,u,G,P,V,H,O,T⟩:=n
 obtain⟨U,f,M,Q,y,A,z,Ua,Ub,Uc,K,B,W,Ud,N⟩:=o
 have C:0<=h-128/\0<=128-h:=by omega
 have d:0<g:=by omega
 suffices b:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[sS.value,uvE,if_pos d]
  linarith only[b]
 by_contra! j
 have L:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=Q0 j
 exact Hc 26 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L Wt) (_B 2 (_L Wu) (_L Wv))) (_B 5 (_B 4 (_L Wj) (_L Wk)) (_B 6 (_L Wb) (_L Wc)))) (_B 11 (_B 9 (_B 8 (_L Wa) (_L (_p pR))) (_B 10 (_L WM) (_L WX))) (_B 13 (_B 12 (_L WD) (_L WN)) (_B 14 (_L Wf) (_L (_p rX)))))) (_B 22 (_B 18 (_B 16 (_L Wg) (_B 17 (_L (_p oH)) (_L Wd))) (_B 20 (_B 19 (_L We) (_L Wh)) (_B 21 (_L (_p pI)) (_L Ww)))) (_B 26 (_B 24 (_B 23 (_L Wi) (_L (_p lT))) (_B 25 (_L _0) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 0 (_V 13 0x1b590a3815a828752080a19c3e828315ef0a546d6428136ac0a14796c280185a0a3c81d828d056a0a209890290030a) (_J 0 (_V 13 0x185a0a506d6428e056a0a1de0b028618040a0c57bc2951b590a04422028520760a00989029606010a4c15a8288030a) (_J 0 (_C 2 357 (_V 9 0x30e01070e03030103050200061307170518) (_C 11 178 (_V 4 0x106011202190118) (_J 9 (_V 13 WO) (_J 9 (_V 12 0x40f0294103b0a380e702875a1f0a18327c295103b0a04569028909050a148dbc296039c0a201804298020a) (_J 9 (_V 13 (iY WO 108 0x6e9006823180091d69000530e00052dc300086c98008152a003054a800505ad007)) (_J 12 (_J 11 (_V 13 (kS WO 184 0x1c6700346c9800816b 19 0xf81800c163800289af003)) (_V 13 0x1340a1c099c28645ba0a10c78028c01340a24207828f081d0a2c63c42910ad20a340738288039b0a40c788299010a)) (_C 3 0 (_V 14 0x3d5428736fb0a1804c31838418570a30615c28102b50a14240828030b40a3db45429140ec0a342b502880108170e6f68a8299060a) (_C 5 334 (_V 9 0x2070d03010c0101010906050213051c0e1b) (_C 11 179 (_V 9 0x2060303010c0101010002130212041d011c) (_J 11 (_V 13 (iY WO 108 0x8c6002475a40014c380015665c00f0000000020f400c152a0014036000f1dcf001)) (_V 14 0x15a48284039c0a680e70282039c0a24cc4c285081e0a3c3d5428b039d0a587bd42910ad20a3407382883a4a0a40f7a829d010a))))))))))) (_V 13 0xfeb0a50508428e52080a187d082831ef50a545084281283c0a142b50280086f0a3c81d828d056a0a207bb0290030a)))) 24 (_6 A (_2 B.1 B.2) (_2 C.1 C.2) (_2 E F) (_2 G H) (_2 K L) (_2 M N) (_2 O P) Q (_2 S T.1) (_2 T.2 U) (_2 V W) (_2 f p) (_2 iX iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma hEZ(height:h=128):uvE.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mpM d b height
 ·exact mpN d b height
 ·exact mpO d b height
 ·exact mpP d b height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row13_72043
section ProofsTEdgeCost14x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private lemma mnZ(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (o:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain⟨S,m,P,p,H,f,n,T,q,E,K,V,N⟩:=j
 obtain⟨F,b,U,B,s,t,L,M,A,C⟩:=l
 have O:0<=h-256/\0<=256-h:=by omega
 have u:¬0<g:=by omega
 suffices d:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x by
  simp only[sS.value,uyI,if_neg u]
  linarith only[d]
 by_contra! y
 have G:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x):=Q0 y
 exact Hc 18 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 10 (_L x) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wo) (_B 2 (_L Wm) (_L Wp))) (_B 5 (_B 4 (_L (_p pI)) (_L (_p oD))) (_B 6 (_L (_p (_g oD))) (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 13 oW) (_m 83 oA)) (_m 96 qE)) (_m 57 oD)) (_m 13 oH)) (_m 132 lT)) (_m 38 rM)) (_m 23 (_n 0))) (_m 34 pI)) (_m 7 pR)))))))) (_B 10 (_B 8 (_L Wc) (_B 9 (_L (_p pR)) (_L Wy))) (_B 12 (_B 11 (_L Wn) (_L Wd)) (_B 13 (_L We) (_L Wl))))) (_B 21 (_B 17 (_B 15 (_L WI) (_B 16 (_L Wb) (_L (_p oH)))) (_B 19 (_B 18 (_L Wa) (_L Wr)) (_B 20 (_L Wf) (_L Wq)))) (_B 25 (_B 23 (_B 22 (_L (_p oA)) (_L (_p lT))) (_B 24 (_L Ws) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x1150107010c0218) (_J 0 (_J 18 (_V 12 0xaa033111017e0a5c0780287e10d019f0a00074028f01d00a480474285be1323080506) (_V 12 0x66030d1101200a1e1c37e400056028f01060a4aac15c84c542005602900306)) (_J 0 (_J 10 (_V 12 0x2203531560070d0d0d00260a840f0d143905070884100106) (_J 10 (_V 3 0x20d0100010a) (_J 10 (_V 13 0x22030d07010d0d0a840f0d143905530b261307088410a6180106) (_V 13 0x22030d07030d0d00070a840f0d143905530b26138410a6180106)))) (_J 2 (_C 5 0 (_J 1 (_J 9 (_V 10 0x1980c3444048028772020d0001060a240560281ab0515080306) (_J 9 (_V 11 0x1980c3445c808340068240560281ab0501200a2c542009002980306) (_J 9 (_V 11 0x22033011600726025319830f830939050708bf160106) (_V 12 0x1980c3445c8089c0068240560281ab0501200a2c5420686809002980306)))) (_V 4 0x100011b0101011a)) (_J 1 (_V 11 0x22030d07260284013905530b07080d100d1aa6180106) (_C 11 0 (_V 4 0x1070101010c021c) (_V 11 0x220326020d00840f0d1b3905600b07089110c01c0106)))) (_J 2 (_V 3 0x10d01020100) (_V 3 0x10d01020119)))))) 24 (_6 A (_2 B C) (_2 E F.1) (_2 F.2 G) H (_2 K L) (_2 M N.1) (_2 N.2 O.1) O.2 (_2 P S) (_2 T U) (_2 V b) (_2 f m) (_2 n iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mn0(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256/\0<=256-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[sS.value,uyI,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=Q0 R
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private lemma mn1(j:HR i v k r e w g a c x D h)(l:afS i v k r e w g a c x D h)
 (n:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain⟨T,m,K,o,C,S,p,E,f,U,F,q,V⟩:=j
 obtain⟨W,O,s,P,B,t,u,y,z,Ua,Ub,G,M,Q,N,Uc,Ud,A⟩:=l
 have L:0<=h-256/\0<=256-h:=by omega
 have d:0<g:=by omega
 suffices b:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[sS.value,uyI,if_pos d]
  linarith only[b]
 by_contra! I
 have H:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=Q0 I
 exact Hc 20 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L WA) (_B 2 (_L Wz) (_L Wc))) (_B 4 (_L Wa) (_B 5 (_L (_p pR)) (_L WB)))) (_B 9 (_B 7 (_L WC) (_B 8 (_L Waa) (_L Wb))) (_B 11 (_B 10 (_L Wl) (_L WI)) (_B 12 (_L WE) (_L WG))))) (_B 19 (_B 16 (_B 14 (_L Wi) (_B 15 (_L Wg) (_L WH))) (_B 17 (_L (_p oA)) (_B 18 (_L (_p oH)) (_L (_p pI))))) (_B 22 (_B 20 (_L Wd) (_B 21 (_L We) (_L Wh))) (_B 24 (_B 23 (_L (_p rX)) (_L (_p lT))) (_B 25 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x110010201140218) (_J 15 (_J 0 (_J 1 (_V 12 0x340e504007042828409720b0d0572082d01660ee60d15040307) (_J 1 (_V 3 0x40901000101) (_V 12 0xd03941001c10a0805a02892d00720b0d0572086601e60d15040307))) (_J 0 (_J 12 (_J 1 (_V 12 0xd039410db028409e60c720b0d0572082d01660e15040307) (_J 1 (_V 11 0xd032b10720001580a3034151405983b6c4c541006d82980307) (_V 12 0xd03c110db02010e0a24b400044c28c450b0d054508660115040307))) (_C 11 0 (_V 4 0x102010c01140219) (_J 1 (_V 12 0x340c07042828409940c720b0d0572082d01660ee60d15040307) (_J 1 (_V 12 0xd0372000d05012d0a2114059838ac3404182931504012d0a4408302990307) (_V 12 0x340f6c0804382892d00c10c450b0d0501580a2198045410044c2910307))))) (_J 0 (_V 13 0xaa1201060a59b40c05b428203a20a240418280be0f990601060a2006b4295230426170507) (_V 12 0x66120d03db0201280a240418280720f0d0501580a20074c295150452110307)))) (_J 0 (_V 12 _h9) (_J 0 (_V 12 (iY _h9 118 0x53000000550037)) (_J 0 (_V 13 0x2a84a50591c0c064c28201680a265002f82d34180548288260dc91523040507) (_V 12 0x19848340f6c0910265001c82c34140560288ef15150452110307)))))) 24 (_6 A (_2 B C) E (_2 F G.1) G.2 (_2 H K) (_2 L.1 L.2) (_2 M N) O (_2 P Q) S (_2 T U) V.1 (_2 V.2 W) (_2 f m) (_2 iX iX)) (by decide+kernel)
private lemma mn3(o:HR i v k r e w g a c x D h)(p:afZ i v k r e w g a c x D h)
 (s:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain⟨m,d,F,t,B,u,y,N,O,T,C,L,n⟩:=o
 obtain⟨U,q,P,Q,z,A,Ua,Ub,Uc,Ud,G,H,V,W,S⟩:=p
 have K:0<=h-256/\0<=256-h:=by omega
 have f:0<g:=by omega
 suffices b:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[sS.value,uyI,if_pos f]
  linarith only[b]
 by_contra! j
 have E:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=Q0 j
 exact Hc 22 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L Wt) (_B 2 (_L Wc) (_L (_p pR)))) (_B 5 (_B 4 (_L Waa) (_L Wb)) (_B 6 (_L WM) (_L Wu)))) (_B 11 (_B 9 (_B 8 (_L Wv) (_L Wl)) (_B 10 (_L WI) (_L Wf))) (_B 13 (_B 12 (_L Wa) (_L (_p rX))) (_B 14 (_L WD) (_L Wg))))) (_B 22 (_B 18 (_B 16 (_L WN) (_B 17 (_L (_p pI)) (_L Wh))) (_B 20 (_B 19 (_L Ww) (_L WF)) (_B 21 (_L (_p lT)) (_L (_p oH))))) (_B 26 (_B 24 (_B 23 (_L Wd) (_L We)) (_B 25 (_L Wi) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 0 (_V 13 0x1780a31042c0a8828106040a20704eac4805e028601780a10066828001540a3805f028a46020a03) (_J 0 (_V 13 0x55029001780a31042c0a8828101180a20704eac4805e028601780a1005f0280461146020a03) (_J 0 (_C 2 716 (_V 9 0x30c010b0e08030603040200061107140519) (_J 5 (_V 13 W4) (_J 5 (_V 12 0xaa029002640a32082c1628281151301790a48099028602f80a1409902848c02d2191403) (_J 5 (_V 13 (iY W4 78 0xef480b6a4e1e43d02fec55208930f402d00089cd110438225c748ac9f)) (_J 13 (_V 13 (iY W4 78 0x3570007196390747832c83)) (_C 5 664 (_V 12 0x42828b016d0a04042828502dd0a12a839cc36f8288c0811c429402dd0a680aa42990503) (_C 5 665 (_C 0 0 (_V 12 0x42828b016d0a040428285aa0e730dbe0a230201940a500b7429c02dd0a6c0aa42990503) (_V 11 0x1240404282898404220e170d260a0702911c0d1a53190103)) (_J 15 (_V 13 0x4410390c920101690a24042028f390639004c0a0e021a15531b34190203) (_C 11 358 (_V 9 0x2010308010f0106010002110217041d011b) (_V 14 0x4c42890d1c0d070d056004220e310d24186d16260a07026d15da1d0103)))))))))) (_V 13 0x47105c0cc50171080b134c125c065c0427001f0e720a15020303)))) 25 (_6 A (_2 B C) (_2 E F) (_2 G H.1) (_2 H.2 K.1) (_2 K.2 L) (_2 N O) (_2 P Q) S (_2 T U) (_2 V W) (_2 d m) (_2 n.1 n.2) (_2 q iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma ldR(height:h=256):uyI.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mnZ d b height
 ·exact mn0 d b height
 ·exact mn1 d b height
 ·exact mn3 d b height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxk:sS:=⟨142,929,-1071,-637,1376,-1296,425,2000,319,71⟩
private lemma mpQ(f:HR i v k r e w g a c x D h)(j:afY i v k r e w g a c x D h)
 (m:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain⟨L,n,P,o,E,U,l,V,p,F,N,Q,O⟩:=f
 obtain⟨G,W,T,A,q,s,t,C,B,M⟩:=j
 have H:0<=h-256/\0<=256-h:=by omega
 have d:¬0<g:=by omega
 suffices b:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x by
  simp only[sS.value,uxk,if_neg d]
  linarith only[b]
 by_contra! u
 have K:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x):=Q0 u
 exact Hc 22 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 10 (_L x) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wm) (_B 2 (_L Wo) (_L Wn))) (_B 4 (_L Wc) (_B 5 (_L (_p pI)) (_L (_p oD))))) (_B 9 (_B 7 (_L (_p (_g oD))) (_B 8 (_L Wl) (_L WI))) (_B 11 (_B 10 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 142 oW) (_m 929 oA)) (_m 1071 qE)) (_m 637 oD)) (_m 1376 oH)) (_m 1296 lT)) (_m 425 rM)) (_m 2000 (_n 0))) (_m 319 pI)) (_m 71 pR))))) (_L (_p oH))) (_B 12 (_L Wp) (_L (_p pR)))))) (_B 20 (_B 16 (_B 14 (_L Wd) (_B 15 (_L We) (_L Wb))) (_B 18 (_B 17 (_L Wf) (_L Wr)) (_B 19 (_L (_p oA)) (_L Wa)))) (_B 23 (_B 21 (_L Wq) (_B 22 (_L Ws) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x1120103010e0216) (_J 1 (_J 17 (_V 12 0x63b0a10190429308690a5453ac28309d80a1c48942814c0f18660a4431c4286084d0a40058c28c0509) (_V 12 0xef42848e130c8d0a0c17a02870ae30a0433e028f0b710a441ddc28604fb0a4354306db828a0309)) (_J 1 (_J 2 (_V 12 0x4fc28403a10a4810bc2838e078e0101a90a08144028f8e14027d0a191c30278828a0109) (_J 2 (_V 3 0x20701010102) (_J 2 (_J 0 (_V 13 _hb) (_V 12 0x4fc284042f0a0c041e3808144028f8e17042f0a0009f428601a90a411c3029c028a0109)) (_J 0 (_V 13 (iY _hb 78 0xd08483c48c948c690865049c26543240be8167)) (_V 12 0x4fc284042f0a0c041e38051c08144028f8e17042f0a0009f428601a90a4029c028a0109))))) (_J 11 (_C 5 0 (_V 12 0x4fc28401440a4ed84806a428b01440a0409f4286042f0a351c30065028a033e0a6021782960109) (_J 0 (_V 11 0x4fc2848e0301a90a2c1440280027d0a180e8428d470c05600a2a38601d082960109) (_C 11 0 (_V 4 0x1030100010e021a) (_V 11 0x4fc28401a90a2e3804144028f8e19027d0a1810bc28d470c0a700a28217829a0109)))) (_J 11 (_V 3 0x107010b0101) (_V 3 0x107010b0117)))))) 22 (_6 A (_2 B C) E (_2 F G.1) G.2 (_2 H.1 H.2) (_2 K L) (_2 M N) O.1 (_2 O.2 P) (_2 Q T) (_2 U V) W (_2 l iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mpR(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256/\0<=256-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[sS.value,uxk,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=Q0 R
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private lemma mpS(d:HR i v k r e w g a c x D h)(f:afS i v k r e w g a c x D h)
 (l:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain⟨K,j,P,W,Q,S,m,E,b,T,F,n,o⟩:=d
 obtain⟨U,L,p,O,B,q,s,t,u,y,z,G,M,N,Ua,Ub,Uc,A⟩:=f
 have C:0<=h-256/\0<=256-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[sS.value,uxk,if_pos J]
  linarith only[I]
 by_contra! R
 have H:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=Q0 R
 exact Hc 24 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L WA) (_L Wz)) (_B 3 (_L Wl) (_B 4 (_L WI) (_L Wa)))) (_B 8 (_B 6 (_L (_p pR)) (_B 7 (_L WB) (_L WC))) (_B 9 (_L Wab) (_B 10 (_L (_p oH)) (_L Wi))))) (_B 17 (_B 14 (_B 12 (_L WE) (_B 13 (_L WH) (_L Wg))) (_B 15 (_L Wb) (_B 16 (_L Wc) (_L (_p oA))))) (_B 20 (_B 18 (_L (_p pI)) (_B 19 (_L Wh) (_L (_p qE)))) (_B 21 (_L (_p rX)) (_B 22 (_L (_p lT)) (_L _0)))))) (_C 1 262 (_J 12 (_J 0 (_J 1 (_V 12 WL) (_J 1 (_V 3 0x40201000101) (_V 12 (iY WL 94 0x23818f9984e60855026800d1a8005ba002e2bf42dbcc870000003)))) (_J 0 (_J 1 (_V 12 WL) (_J 1 (_V 12 (kS WL 136 0x341c000000000007800000000b000002fb 30 0x70d)) (_V 12 (kS WL 94 0x23818fe9c4e60855026836e9a8005ba002e36f02dbcc870000003 30 0x3c7)))) (_J 0 (_V 13 0x63b0a442dc429404bd0a10a2942820b710a002f24293084d0a301ad0287065c0a284af829201630a1432a42890508) (_V 12 WP)))) (_J 0 (_V 12 (kS WP 168 0x8db90bcc321836cc0020d0700300000007 65 0x12bc0038f42803)) (_J 0 (_V 12 (kS WP 168 0x3bf32571c1836cc0020cc600301d04007 65 0x12bc0038f42803)) (_J 0 (_V 13 0x13f0291073a0a5005bc28416e20a081ce828006a40a2e981c3a1028a0b240a4804702850a8f0a2414942960408) (_V 12 (kS WP 168 0x38380000d0700000000007 77 0xf0b)))))) (_V 12 0x6b1101430a100d4028303a10a4c06a428b01f80a1c483b50351c1438540cec2960108)) 22 (_6 A B C.1 (_2 C.2 E) F (_2 G.1 G.2) H (_2 K L) M (_2 N O) P (_2 Q S) T (_2 U W) b (_2 j iX)) (by decide+kernel)
private lemma mpT(V:HR i v k r e w g a c x D h)(W:afZ i v k r e w g a c x D h)
 (f:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain⟨B,b,j,K,l,m,n,L,C,N,E,M,T⟩:=V
 obtain⟨U,d,o,O,p,A,q,s,t,u,y,F,P,Q,z⟩:=W
 have G:0<=h-256/\0<=256-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[sS.value,uxk,if_pos J]
  linarith only[I]
 by_contra! R
 have H:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=Q0 R
 exact Hc 24 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L Wt) (_L (_p oH))) (_B 3 (_L (_p rX)) (_B 4 (_L (_p pR)) (_L Wu)))) (_B 8 (_B 6 (_L Wv) (_B 7 (_L Wl) (_L WI))) (_B 9 (_L Wab) (_B 10 (_L (_p qE)) (_L Wa))))) (_B 16 (_B 13 (_B 12 (_L Wf) (_L (_p pI))) (_B 14 (_L Wg) (_B 15 (_L Ww) (_L WF)))) (_B 19 (_B 17 (_L Wd) (_B 18 (_L We) (_L Wh))) (_B 20 (_L (_p lT)) (_B 21 (_L Wi) (_L _0)))))) (_J 0 (_V 13 0x17b0a091c280edc28905bb0a182c3ff43805ec284018c0a0004fc28d01a90a2d1c0c0d5c2810108) (_J 0 (_V 13 0x4fc28c017b0a091c280edc28901340a182c3ff43805ec28401a90a0134491c0c0d5c2810108) (_J 0 (_C 11 358 (_V 14 0x18ec28c16540a08217828a32c10a1859502840df60a0080dc29212250a44213428b01630a0c20a029301c60a0491282950508) (_V 14 0x774282012d0a2822f4289175f0a1c0774284b00003bd0a3429f029408560a4013ec28bd5030c990a0442b02950308)) (_V 13 0x1d1028c0b1b0a088a2c2890e310a1bc43c2d9028e0b1b0a1013f828003f30a343bc428b027f0a0c811c2810908)))) 21 (_6 A B C (_2 E F.1) F.2 (_2 G.1 G.2) H (_2 K L) M N O (_2 P Q) T.1 (_2 T.2 U) b (_2 d iX)) (by decide+kernel)
lemma lij(height:h=256):uxk.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mpQ d b height
 ·exact mpR d b height
 ·exact mpS d b height
 ·exact mpT d b height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost14x70
section ProofsTEdgeCost15x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private lemma mn4(o:HR i v k r e w g a c x D h)(p:afY i v k r e w g a c x D h)
 (q:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain⟨G,s,Q,t,K,b,n,d,u,C,M,O,N⟩:=o
 obtain⟨E,S,P,B,y,z,H,A,T,L⟩:=p
 have U:0<=h-256:=by omega
 have j:¬0<g:=by omega
 suffices f:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[sS.value,uyJ,if_neg j]
  linarith only[f]
 by_contra! l
 have F:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=Q0 l
 exact Hc 19 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 10 (_L x) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wn) (_B 2 (_L Wm) (_L (_p pI)))) (_B 5 (_B 4 (_L (_p oD)) (_L (_p (_g oD)))) (_B 6 (_L WY) (_L (_p oH))))) (_B 10 (_B 8 (_L Wy) (_B 9 (_L Wc) (_L Wp))) (_B 12 (_B 11 (_L (_p pR)) (_L Wd)) (_B 13 (_L We) (_L Wf))))) (_B 21 (_B 17 (_B 15 (_L Wr) (_B 16 (_L Wb) (_L Wq))) (_B 19 (_B 18 (_L Wo) (_L Wl)) (_B 20 (_L (_p oA)) (_L Wa)))) (_B 24 (_B 22 (_L Ws) (_B 23 (_L _0) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 7 (-1) (_J 9 (_Z 22 9) (_J 9 (_J 14 (_V 12 0x23009d452485405f0288b412014a0a24803c06fc28ee104960d190a0505) (_V 12 0x54020a14e4086c12c60901040a3f403a1c1168343c2807f42860305)) (_C 11 (-1) (_V 4 0x1130108010c0217) (_J 1 (_J 0 (_V 12 0x1c0242134c080a120a091e0064010a102d04050a53060105) (_J 0 (_V 3 0x21201090100) (_J 0 (_J 7 (_V 11 WQ) (_J 7 (_V 12 0x1c020a000a0764010a102d044c0b1e0d050a530698170105) (_J 7 (_V 11 (kS WQ 89 0x23 25 0x21)) (_V 11 0x1c020a000a0764012d044c0b1e0d050a5d0698170105)))) (_J 7 (_V 11 (iY WQ 32 0x9470726066e11271433091b07)) (_J 7 (_V 12 0x1c020a0905000a0764010a102d044c0b1e0d530698170105) (_J 7 (_V 11 (iY WQ 25 0x4a38393033708b08a19848d83a1)) (_V 11 0x1c020a0905000a0764012d044c0b1e0d5d0698170105))))))) (_C 11 0 (_V 4 0x1080101010c0219) (_J 0 (_V 12 0x1c024c080a120a091e00640f42010a102d04050ab7060105) (_J 0 (_V 3 0x21201090100) (_J 0 (_V 11 0x1c020a00640f0a182d044c0b1e0d050ac10698190105) (_V 11 0x1c020a090500640f0a182d044c0b1e0dc10698190105))))))))) (_C 11 (-1) (_V 4 0x1130108010c0217) (_J 17 (_J 14 (_V 12 0x8c0275149215017c0a200528292014a0a44803c06fc28ee104190a96160505) (_V 12 0x54020a14e408c612c61101040a3f403a1c103c2807f42865a160305)) (_J 17 (_V 12 0x1c0242134c080a120a11640f0a102d04050ab7061e160105) (_C 5 0 (_V 12 0x1c0219140f1319112d044c0b050a1206411998171e160105) (_J 1 (_V 11 0x1c020a0864012d04420b050a5d060a1984171e160105) (_C 11 0 (_V 4 0x1080101010c021b) (_V 11 0x1c020a11640f0a1a2d044c0b050ac106981b1e160105)))))))) 22 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L) (_2 M N.1) (_2 N.2 O) P (_2 Q S) (_2 T U) (_2 b d) n (_2 iX iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mn5(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have J:0<g:=by omega
 suffices I:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[sS.value,uyJ,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=Q0 R
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private lemma mn6(j:HR i v k r e w g a c x D h)(l:afS i v k r e w g a c x D h)
 (n:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain⟨E,o,V,p,C,M,q,H,m,W,F,s,O⟩:=j
 obtain⟨b,P,t,Q,A,u,y,z,Ua,Ub,Uc,K,N,Ud,S,Ue,Uf,B⟩:=l
 have L:0<=h-256:=by omega
 have f:0<g:=by omega
 suffices d:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[sS.value,uyJ,if_pos f]
  linarith only[d]
 by_contra! I
 have G:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=Q0 I
 exact Hc 20 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L Wz) (_B 2 (_L WA) (_L Wc))) (_B 4 (_L (_p oH)) (_B 5 (_L (_p pR)) (_L WY)))) (_B 9 (_B 7 (_L Wa) (_B 8 (_L WB) (_L WC))) (_B 10 (_L Wl) (_B 11 (_L (_p oA)) (_L WE))))) (_B 18 (_B 15 (_B 13 (_L Wd) (_B 14 (_L We) (_L Wi))) (_B 16 (_L Wg) (_B 17 (_L WG) (_L Wb)))) (_B 21 (_B 19 (_L (_p pI)) (_B 20 (_L Wh) (_L (_p rX)))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_C 7 629 (_V 12 0x15048281b90080490289d00b0a0701040a45244c3c1004b428376150305) (_J 1 (_J 0 (_V 12 W5) (_J 0 (_V 3 0x40901010100) (_V 12 (iY W5 78 0xa065e13d9c00da82cc86807d0a500c2d07000f)))) (_J 1 (_C 11 (-1) (_V 4 0x10a0102010d0216) (_J 0 (_V 12 W5) (_J 0 (_C 5 0 (_V 12 0x19060f0a1e01190711001c0f4c0c05041203411798160105) (_J 16 (_V 11 0xa021e01641011001c0f420c05045d030a1784160105) (_C 11 0 (_V 4 0x1020110010d0218) (_V 12 0x281850096804281c04102913300540fd00c0f0401fd0a0c06802980305)))) (_V 12 0xa069d0ae402ea092701330b0a0701040a4550003c1007282830305)))) (_J 1 (_V 13 0x2304b4051581808602828c09d0017a089c0ebf131904cf0396150505) (_V 12 0x54120a0601e80a0a4804f82c281c041028edb130f0429031c150305))))) 21 (_6 A (_2 B C) E (_2 F G) H (_2 K.1 K.2) L (_2 M N) O.1 (_2 O.2 P) Q (_2 S V) W (_2 b m) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mn7(T:HR i v k r e w g a c x D h)(U:afZ i v k r e w g a c x D h)
 (W:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain⟨B,b,V,d,C,f,j,L,E,M,F,N,l⟩:=T
 obtain⟨Q,m,n,S,o,A,p,q,s,t,u,G,O,P,y⟩:=U
 have H:0<=h-256:=by omega
 have I:0<g:=by omega
 suffices z:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[sS.value,uyJ,if_pos I]
  linarith only[z]
 by_contra! J
 have K:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=Q0 J
 exact Hc 21 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L Wt) (_L (_p oH))) (_B 3 (_L Wc) (_L (_p rX)))) (_B 6 (_B 5 (_L (_p pR)) (_L Wu)) (_B 7 (_L Wv) (_L Wl)))) (_B 12 (_B 10 (_B 9 (_L WY) (_L Wa)) (_B 11 (_L (_p pI)) (_L Wf))) (_B 14 (_B 13 (_L Ww) (_L WF)) (_B 15 (_L Wh) (_B 16 (_L Wg) (_L Wb)))))) (_J 0 (_V 13 0x3980cb4240aa8282047a0a1c0436d033981404bc280fc0f010e0a2cb41008142810908) (_J 0 (_V 13 0x3f02b980cb4240aa8282cc07010db40ce605010e0a00cc38b41008142810908) (_J 0 (_V 13 0x8c0ad0035609017c0a08101f40167041e802fc3a582c641005ac2810508) (_V 13 0xb70abe0302960a0804202870b0de10cbe055a00450f010e0a2cb41008b42810908)))) 17 (_6 A B C E F G.1 G.2 H K L M N O P Q (_2 S V)) (by decide+kernel)
lemma ldS(height:256<=h):uyJ.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mn4 d b height
 ·exact mn5 d b height
 ·exact mn6 d b height
 ·exact mn7 d b height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxl:sS:=⟨32718,215216,-247934,-147038,32718,-300000,98026,0,73519,16359⟩
private lemma mpU(o:HR i v k r e w g a c x D h)(p:afY i v k r e w g a c x D h)
 (s:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain⟨U,q,P,t,C,d,n,S,u,E,H,V,N⟩:=o
 obtain⟨F,W,Q,A,y,z,T,B,K,L⟩:=p
 have M:0<=h-256:=by omega
 have f:¬0<g:=by omega
 suffices b:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[sS.value,uxl,if_neg f]
  linarith only[b]
 by_contra! j
 have G:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=Q0 j
 exact Hc 31 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 10 (_L x) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wm) (_B 2 (_L Wn) (_L Wc))) (_B 5 (_B 4 (_L (_p pI)) (_L (_p oD))) (_B 6 (_L (_p (_g oD))) (_L Wac)))) (_B 10 (_B 8 (_L (_p pR)) (_B 9 (_L Wo) (_L Wp))) (_B 12 (_B 11 (_L Wl) (_L Wd)) (_B 13 (_L We) (_L Wb))))) (_B 21 (_B 17 (_B 15 (_L Wr) (_B 16 (_L Wa) (_L Wy))) (_B 19 (_B 18 (_L (_p oH)) (_L Wf)) (_B 20 (_L Wq) (_L (_p oA))))) (_B 25 (_B 23 (_B 22 (_L Ws) (_L (_p lT))) (_B 24 (_L _0) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 7 (-1) (_J 9 (_Z 23 9) (_J 9 (_J 14 (_V 12 _hg) (_V 12 WR)) (_C 11 (-1) (_V 4 0x1140102010c0218) (_J 0 (_J 1 (_V 11 W6) (_J 1 (_V 3 0x20a01090101) (_J 1 (_V 12 W7) (_V 12 (iY W7 54 0x83b74ea0a13b0b81137df054421cf45af868849cee4224d0434115))))) (_C 11 0 (_V 4 0x1020100010c021a) (_J 1 (_V 12 (iY (sD W6 38 170 0x203380167c067427f6c710b8b0124042017b42800c07db5) 1 0xb2bc01c88083)) (_J 1 (_V 3 0x20a01090101) (_J 1 (_V 12 _hk) (_V 12 (iY _hk 92 0x83b74ea0a27b0b81147df0546a1cf659c0688c900e4224d0434115)))))))))) (_C 11 (-1) (_V 4 0x1140102010c0218) (_J 8 (_J 14 (_V 12 (iY (iY (iY _hg 259 0xc4dd7) 206 0x1) 20 0x64511005419144401)) (_V 12 (iY (iY (iY WR 289 0x140bb) 236 0x1) 17 0x7d33c0248eb4f822c052f24003))) (_J 8 (_V 12 (sD W6 38 1 0x82f6850018f6bbd484120c8022c7bb2a8240d603822c00f1d41cb8083)) (_C 5 0 (_J 0 (_J 16 (_V 10 (BH WR 84 2 0xad4f30b897002be4e2baa45d838f3d2d441ac794d1082fbeb70b60a5)) (_J 16 (_V 11 (BH WR 54 0 0x2952742f5cd70e180637b46b006dd779db00457d7d66f1a42089013790f1eeff5e0c6ec381)) (_J 16 (_V 11 0x11f2f0e0c0790fc38f03c87e0e080d22c0399052cef0e3414b3bc390023e5e0e14ff9c287082a0b0e5805fba83970106) (_V 12 0x47cbc3832a9a0a3dff3828855340a400fa5e0380023e5e0e140f21f838b3fe70a1d54d029a0790fc0e6005fba83970106)))) (_V 4 0x108011b0100011a)) (_J 0 (_V 11 (BH W7 16 1 0x424ccfe00506759bdc3419bbf02307bb2a827d66a17af88a162de097918c387f3d93e7814f)) (_C 11 0 (_V 4 0x1020100010c021c) (_V 12 0x47cbc3832a9a0a3d54d02822a9a0a200fa5e038d023e5e0e140dcd2838b3fe70a1c0fa5e039106e6940e7005fba83970106)))))))) 23 (_6 A (_2 B C) (_2 E F.1) (_2 F.2 G) H (_2 K L) (_2 M N.1) (_2 N.2 P) Q (_2 S T) (_2 U V) (_2 W d) (_2 n q) (_2 iX iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mpV(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have J:0<g:=by omega
 suffices I:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[sS.value,uxl,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=Q0 R
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private lemma mpW(q:HR i v k r e w g a c x D h)(s:afS i v k r e w g a c x D h)
 (t:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain⟨W,b,O,u,E,d,y,F,p,l,G,z,N⟩:=q
 obtain⟨m,o,S,P,A,Ua,Ub,Uc,Ud,Ue,Uf,H,f,Q,B,Ug,Uh,K⟩:=s
 have C:0<=h-256:=by omega
 have J:0<g:=by omega
 suffices I:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[sS.value,uxl,if_pos J]
  linarith only[I]
 by_contra! R
 have L:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=Q0 R
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 ·linarith only[U,N,E,d]
 ·obtain Q|Q:=Q
  ·obtain K|K|K|K:=K
   ·obtain A|A|A:=A
    ·obtain n|n:=lt_or_ge k 1
     ·obtain B|B:=B
      ·obtain M|M:=lt_or_ge e 1
       ·linarith only[L,M,G,P,A,H,Q,B,C,d,F]
       ·obtain T|T:=lt_or_ge i 1
        ·linarith only[U,n,M,T,b,N,H,F]
        ·obtain V|V:=lt_or_ge k 0
         ·linarith only[U,M,V,b,N,O,H,F]
         ·linarith only[L,U,T,V,G,N,P,A,Q,B,C,E]
      ·linarith only[L,n,G,P,A,O,H,Q,B,C,E,F]
     ·obtain B|B:=B
      ·linarith only[L,U,n,W,G,N,P,A,Q,B,C,E]
      ·obtain M|M:=lt_or_ge ((r-e)/2) 1
       ·linarith only[M,N,B,E]
       ·linarith only[L,M,W,G,N,P,A,O,H,Q,C,E,F]
    ·linarith only[A,K,C]
    ·linarith only[L,W,G,A,O,H,f,K,C,E,d,F]
   ·obtain j|j:=lt_or_ge k 1
    ·obtain S|S:=S
     ·obtain A|A|A:=A
      ·obtain M|M:=lt_or_ge e 1
       ·linarith only[L,M,G,o,P,A,H,Q,C,d,F]
       ·obtain T|T:=lt_or_ge i 1
        ·linarith only[U,j,M,T,b,N,H,F]
        ·obtain V|V:=lt_or_ge k 0
         ·linarith only[U,M,V,b,N,O,H,F]
         ·linarith only[L,U,T,V,G,N,P,A,O,Q,C,E]
      ·linarith only[S,A,C]
      ·linarith only[L,j,G,S,A,O,H,f,C,E,d,F]
     ·obtain B|B:=B
      ·obtain M|M:=lt_or_ge e 1
       ·linarith only[L,M,G,S,P,H,B,K,C,d,F]
       ·obtain T|T:=lt_or_ge i 1
        ·linarith only[U,j,M,T,b,N,H,F]
        ·obtain V|V:=lt_or_ge k 0
         ·linarith only[U,M,V,b,N,O,H,F]
         ·linarith only[L,U,T,V,G,N,S,P,B,K,C,E]
      ·linarith only[L,j,G,S,P,O,H,B,K,C,E,F]
    ·obtain S|S:=S
     ·obtain A|A|A:=A
      ·obtain B|B:=B
       ·linarith only[L,U,j,W,G,N,P,A,Q,B,C,E]
       ·obtain T|T:=lt_or_ge ((r-e)/2) 1
        ·linarith only[T,N,B,E]
        ·linarith only[L,T,W,G,N,P,A,O,H,Q,C,E,F]
      ·linarith only[S,A,C]
      ·linarith only[L,W,G,S,A,O,H,f,C,E,d,F]
     ·obtain B|B:=B
      ·linarith only[L,U,j,W,G,N,S,P,B,K,C,E]
      ·obtain M|M:=lt_or_ge ((r-e)/2) 1
       ·linarith only[M,N,B,E]
       ·linarith only[L,M,W,G,N,S,P,O,H,K,C,E,F]
   ·clear*-b G m O H Q K C E F p l L;omega
   ·linarith only[L,W,G,m,O,H,Q,K,C,E,F,l]
  ·obtain K|K|K|K:=K
   ·linarith only[L,G,o,P,O,H,f,Q,K,C,E,F]
   ·linarith only[L,G,o,P,O,H,f,Q,K,C,E,F]
   ·linarith only[L,b,G,m,O,H,f,K,C,E,F,p,l]
   ·linarith only[L,W,G,m,O,H,f,K,C,E,F,l]
private lemma mpX(W:HR i v k r e w g a c x D h)(b:afZ i v k r e w g a c x D h)
 (d:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain⟨f,O,B,j,F,l,m,G,C,L,H,P,n⟩:=W
 obtain⟨M,o,p,V,q,A,s,t,u,y,z,E,Q,S,Ua⟩:=b
 have N:0<=h-256:=by omega
 have J:0<g:=by omega
 suffices I:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[sS.value,uxl,if_pos J]
  linarith only[I]
 by_contra! R
 have K:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=Q0 R
 exact Hc 31 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L Wt) (_L Wb)) (_B 3 (_L (_p rX)) (_L Wu))) (_B 6 (_B 5 (_L Wv) (_L Wc)) (_B 7 (_L Wa) (_B 8 (_L (_p pR)) (_L Wac))))) (_B 14 (_B 11 (_B 10 (_L (_p pI)) (_L Wh)) (_B 12 (_L Wl) (_B 13 (_L (_p lT)) (_L Wf)))) (_B 16 (_B 15 (_L Ww) (_L WF)) (_B 17 (_L Wg) (_B 18 (_L _0) (_L _0)))))) (_J 0 (_V 13 0x4d1dc0e0afed42860a501c0e143ea21838b84af0a3c05eaf038e04d1dc0e0c13477038104336f0e000d7634390047cbe0e36fed42870308) (_J 0 (_V 13 0x35d8d0e24134770382bfb50a182940703850357880e2e12bc28f017abc0e3813477038304d1dc0e0411f2f8380d5e20a2afed42870308) (_J 0 (_C 2 716 (_V 9 0x30201060e0b030303010200060a070c0511) (_C 7 (-257) (_V 13 0x59beb0e2429677838204484c0e184ba9d83850a59de0e0c2967783810611920e0025ef9838a0797be0e3404fe0c3870497ae0e3074b02920508) (_V 13 0x7da490e2430dac4382053c710e1869edc83850c36b10e0c30dac438106fa400e0022e34038a01bf510e1c04755438c0a78660e480f2f7c3910708))) (_V 13 0xb05130e24506b703823290f00e1456ecd038b0317390e3c308f4438e141adc0e0c506b70381077d120e00173ab8390166fb60e340efa243870f08)))) 17 (_6 A B C E.1 E.2 F G (_2 H K) L M N (_2 O P) Q S V (_2 iX iX)) (by decide+kernel)
lemma lik(height:256<=h):uxl.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mpU d b height
 ·exact mpV d b height
 ·exact mpW d b height
 ·exact mpX d b height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost15x70
section ProofsTEdgeCost12x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private lemma mnR(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (n:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain⟨K,o,W,p,M,d,m,f,q,C,O,N,L⟩:=j
 obtain⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have S:0<=h-128/\0<=128-h:=by omega
 have y:¬0<g:=by omega
 suffices u:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x by
  simp only[sS.value,uyG,if_neg y]
  linarith only[u]
 by_contra! z
 have H:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x):=Q0 z
 exact Hc 18 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 10 (_L x) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wm) (_B 2 (_L Wn) (_L (_p pI)))) (_B 5 (_B 4 (_L (_p oD)) (_L (_p (_g oD)))) (_B 6 (_L Wy) (_L Wo)))) (_B 10 (_B 8 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 16 oW) (_m 105 oA)) (_m 121 qE)) (_m 72 oD)) (_m 147 oH)) (_m 165 lT)) (_m 48 rM)) (_m 172 (_n 0))) (_m 36 pI)) (_m 8 pR))))) (_B 9 (_L (_p oH)) (_L Wd))) (_B 12 (_B 11 (_L We) (_L Wc)) (_B 13 (_L Wf) (_L (_p pR)))))) (_B 21 (_B 17 (_B 15 (_L Wj) (_B 16 (_L Wk) (_L Wp))) (_B 19 (_B 18 (_L Wq) (_L Wb)) (_B 20 (_L Wr) (_L (_p oA))))) (_B 24 (_B 22 (_L Wa) (_B 23 (_L Ws) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114010b010a0217) (_J 6 (_J 19 (_V 12 0x2d00afc577c58097428b011d0a3808342863d1202cc0a4c05a0284f00c280d0507) (_V 12 0x1b008405405ac28bab0e013b0a1806bc292014b0a4f6012403060340ce02880307)) (_J 6 (_J 1 (_V 12 0x9009a451e42c40384018c006944840452010203404a02880107) (_J 1 (_V 3 0x20e01060101) (_J 1 (_C 5 384 (_J 0 (_J 5 (_V 11 WS) (_J 5 (_V 12 0x240210011005a500101148047909300c080d8308f2170107) (_J 5 (_V 11 (kS WS 88 0x69 24 0x99)) (_V 11 0x240210011005a50048047909300c080d9308f2170107)))) (_V 5 0x30e0101011901000118)) (_J 0 (_V 12 0x2402100b300fa50048046909300c080d93081018d2170107) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 0x90084006944840652011e424c030203404e0288f21a0107)))) (_C 5 128 (_J 0 (_J 5 (_V 11 (iY WS 32 0x76104cc05b511581578083801)) (_J 5 (_V 12 0x2402100608011005a500101148047909300c8308f2170107) (_J 5 (_V 11 (iY WS 24 0x76104cc05b51131157808380199)) (_V 11 0x2402100608011005a50048047909300c9308f2170107)))) (_V 5 0x10e0106011901000118)) (_J 0 (_V 12 0x2402100b100f0801a50048046909300c93081018d2170107) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 0x900840182006944840652011e424c03004e0288f21a0107))))))) (_J 16 (_C 5 0 (_V 12 0x9002a5156514c010a50601200a100790289200d5d0801af0a640f202970407) (_J 0 (_V 11 0x2402100b3010a50048046909080d93081019d2170107) (_C 11 0 (_V 4 0x10b0100010a021b) (_V 11 0x9008c040401a944840692011e424203404e0288f21b0107)))) (_J 16 (_V 3 0x10e01100106) (_V 3 0x10e01100118)))))) 23 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O) S.1 (_2 S.2 U) (_2 V W) (_2 b d) f (_2 m iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mnS(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128/\0<=128-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[sS.value,uyG,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=Q0 R
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private lemma mnT(l:HR i v k r e w g a c x D h)(m:afS i v k r e w g a c x D h)
 (o:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain⟨K,p,M,n,f,Q,q,C,j,S,E,s,b⟩:=l
 obtain⟨U,F,t,P,B,u,y,z,Ua,Ub,Uc,G,N,O,T,Ud,Ue,A⟩:=m
 have L:0<=h-128/\0<=128-h:=by omega
 have I:0<g:=by omega
 suffices d:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[sS.value,uyG,if_pos I]
  linarith only[d]
 by_contra! J
 have H:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=Q0 J
 exact Hc 20 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L WA) (_B 2 (_L Wz) (_L Wa))) (_B 4 (_L (_p pR)) (_B 5 (_L Wi) (_L WB)))) (_B 9 (_B 7 (_L WC) (_B 8 (_L Wad) (_L (_p oH)))) (_B 11 (_B 10 (_L Wj) (_L Wk)) (_B 12 (_L Wb) (_L WE))))) (_B 20 (_B 16 (_B 14 (_L WH) (_B 15 (_L Wg) (_L (_p oA)))) (_B 18 (_B 17 (_L (_p pI)) (_L WG)) (_B 19 (_L Wh) (_L Wd)))) (_B 23 (_B 21 (_L We) (_B 22 (_L Wc) (_L (_p rX)))) (_B 25 (_B 24 (_L (_p qE)) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 2 198 (_C 1 131 (_J 13 (_J 0 (_J 1 (_J 17 (_V 11 0x400aec3c0458291900c100524016c0e99041803f9080307) (_V 11 0x4008052c291900d100501160a2c9005b03a6410600c0a7c2880307)) (_J 1 (_V 3 0x40901000101) (_V 12 0x400aec3c04802892400900c100501160a2db0066410600c083c2880307))) (_J 0 (_C 11 (-1) (_V 4 0x10f01150114021a) (_J 1 (_V 12 _hm) (_J 1 (_V 12 (kS _hm 179 0xdc054a1800009 60 0xdd)) (_V 12 0x1002df0fd80924006c0c100501160a2db0066410600c08cc2880307)))) (_J 0 (_V 13 0x2d040052c296890204970a24052c280f00dc206160bff04021e0a48a00c05682880507) (_V 12 0x1b0404008045829501760a24052c280900d100501af0a10093829218033e080307)))) (_J 0 (_V 12 0x10022b092400bb0d900c100501160a2db03a6410600c05502880307) (_J 0 (_V 12 0x100207092400df0d6c0c100501160a2db03a6410600c05502880307) (_J 0 (_V 6 0x11605090100021201190118) (_V 12 0x1b04040080bf8289020f0a0240304014045828b990403d60a48600c05502980307))))) (_V 12 0x18104902c00a5517600c7206150b300e11041003bb190207)) (_V 12 0x90404008048028a900c100501160a2d203a6410600c083c288bb180307)) 24 (_6 A (_2 B C) E (_2 F G.1) G.2 (_2 H K) (_2 L.1 L.2) (_2 M N) O (_2 P Q) (_2 S T) (_2 U b.1) b.2 (_2 f j) (_2 n iX) (_2 iX iX)) (by decide+kernel)
private lemma mnU(j:HR i v k r e w g a c x D h)(l:afZ i v k r e w g a c x D h)
 (n:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain⟨K,f,S,T,o,p,q,E,F,U,G,L,s⟩:=j
 obtain⟨Q,M,O,P,t,A,u,y,z,Ua,Ub,B,V,m,N⟩:=l
 have C:0<=h-128/\0<=128-h:=by omega
 have d:0<g:=by omega
 suffices b:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[sS.value,uyG,if_pos d]
  linarith only[b]
 by_contra! I
 have H:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=Q0 I
 exact Hc 20 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wt) (_B 2 (_L Wu) (_L Wv))) (_B 4 (_L Wj) (_B 5 (_L Wk) (_L Wa)))) (_B 9 (_B 7 (_L (_p rX)) (_B 8 (_L (_p pR)) (_L Wad))) (_B 11 (_B 10 (_L (_p oH)) (_L Wf)) (_B 12 (_L Wi) (_L WN))))) (_B 19 (_B 16 (_B 14 (_L WD) (_B 15 (_L Wg) (_L Wh))) (_B 17 (_L Wb) (_B 18 (_L (_p qE)) (_L (_p pI))))) (_B 22 (_B 20 (_L Ww) (_B 21 (_L (_p lT)) (_L WF))) (_B 24 (_B 23 (_L _0) (_L _0)) (_B 25 (_L _0) (_L _0)))))) (_J 0 (_V 13 0x790618058e1101f00a0d844de4061801b0382c2e4028601c04402890308) (_J 0 (_V 13 0x1b049e41860163845a00d844de40640002c2c683c601c04402890308) (_J 0 (_C 2 357 (_V 9 0x30601050e03030103100200060f07140516) (_C 0 0 (_C 2 358 (_V 9 0x30601050e0303010200060f041405180317) (_J 12 (_J 13 (_V 13 0x52c286890507860a0c5830052c281c200b40e01e20a37fc2fc028a01c05102890508) (_V 13 0x201820140440284520c0801240e140d330b300a08077b0961180108)) (_V 13 0xb41289050204014b0a30052c2811610c200ff0b012e0a3fc028a01c05682890508))) (_V 13 0x3606220502a40a10d80738405001b03a642e4028601c0884297f1160308))) (_V 13 0xd2029204960a181e5829106600a0cd454173429304960a04090028001c80a381b0028a01200a1c37582892408)))) 22 (_6 A (_2 B.1 B.2) C.1 (_2 C.2 E) F (_2 G H) (_2 K L) (_2 M N) O (_2 P Q) S (_2 T U) V (_2 f m) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma ldP(height:h=128):uyG.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mnR d b height
 ·exact mnS d b height
 ·exact mnT d b height
 ·exact mnU d b height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvD:sS:=⟨10934,71711,-82645,-49074,10934,-100000,32716,10934,24537,5467⟩
private lemma mpE(l:HR i v k r e w g a c x D h)(m:afY i v k r e w g a c x D h)
 (p:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain⟨U,n,P,q,C,j,o,Q,s,E,L,V,H⟩:=l
 obtain⟨F,d,W,A,t,u,O,M,B,K⟩:=m
 have N:0<=h-128/\0<=128-h:=by omega
 have f:¬0<g:=by omega
 suffices b:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x by
  simp only[sS.value,uvD,if_neg f]
  linarith only[b]
 by_contra! y
 have G:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x):=Q0 y
 exact Hc 27 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 10 (_L x) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wm) (_B 2 (_L Wo) (_L Wc))) (_B 5 (_B 4 (_L (_p pI)) (_L (_p oD))) (_B 6 (_L (_p (_g oD))) (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10934 oW) (_m 71711 oA)) (_m 82645 qE)) (_m 49074 oD)) (_m 10934 oH)) (_m 100000 lT)) (_m 32716 rM)) (_m 10934 (_n 0))) (_m 24537 pI)) (_m 5467 pR)))))))) (_B 10 (_B 8 (_L Wd) (_B 9 (_L We) (_L Wp))) (_B 12 (_B 11 (_L (_p pR)) (_L Wn)) (_B 13 (_L Wj) (_L Wk))))) (_B 21 (_B 17 (_B 15 (_L Wy) (_B 16 (_L Wb) (_L Wa))) (_B 19 (_B 18 (_L (_p oH)) (_L Wf)) (_B 20 (_L Wr) (_L Wq)))) (_B 25 (_B 23 (_B 22 (_L (_p oA)) (_L (_p lT))) (_B 24 (_L Ws) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010201080218) (_J 1 (_J 19 (_V 12 0x77cf43836e810a4015c49c397064e290e080be67c38c05789b0e04179c7038f05e71c0e4c0ef9e8385027efc0e49ab1c28a0506) (_V 12 0x47e2c3832ab60a400f21fc38201c8f90e300d217438103e9080e3c0dcc4c393023f160e1405fd9039240110a280fa4203910306)) (_J 1 (_J 11 (_V 12 0x17f6428301181f0e54050b543822ab60a30aad82817fcc0a2c061a8038f2ab60a52fec8285155b0a28061a803910106) (_J 11 (_V 3 0x20c0101010b) (_J 11 (_J 0 (_V 12 _hn) (_C 11 0 (_V 4 0x10201000108021a) (_V 12 _ho))) (_J 0 (_V 12 (iY _hn 57 0x1429bb54440d60b02292a08008df550a8d0ccfa608ab54b803)) (_C 11 0 (_V 4 0x10201000108021a) (_V 12 (iY _ho 95 0x1429bb54447560b022d2a0800e5f786f8d0c7a3208ab54b803))))))) (_J 9 (_C 5 0 (_J 0 (_J 14 (_V 10 0x47e2c3832ab60a400f21fc382017f640e24aad82810373130e380fa420380023f160e15004428a0306) (_J 14 (_V 11 0x11f8b0e0caad8290017f640e24aad8281556c0a380fa420380023f160e140f21fc38740110a281e43f83980306) (_J 14 (_V 11 0xbfb20a0c050b543900285aa0e0bfe6028902303e0e640dcc4c38f0373130e3805fd903852ab60a2815c49c3960206) (_V 12 0x47e2c3832ab60a4005fd9038980220a0555b028e03e9080e0008fc5838503c87f0e1d004428a556c0a681e43f83980306)))) (_V 4 0x101011b0100011a)) (_J 0 (_V 11 0x5fd90a0caad82827fcc0a24061a80380bfb20a1404607c387155b0a28aad82912ab60a6808c0f83980106) (_C 11 0 (_V 4 0x10201000108021c) (_V 12 0x47e2c3832ab60a4155b0282017f640e24aad828103e9080e3c08fc583850373130e1d004428a03e9080e441b989839c0306)))) (_J 9 (_V 3 0x10c01090101) (_V 3 0x10c01090119)))))) 24 (_6 A (_2 B C) (_2 E F.1) (_2 F.2 G) H.1 (_2 H.2 K) (_2 L M) (_2 N.1 N.2) O (_2 P Q) (_2 U V) (_2 W d) (_2 j n) (_2 o iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mpF(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128/\0<=128-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[sS.value,uvD,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=Q0 R
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private lemma mpG(m:HR i v k r e w g a c x D h)(n:afS i v k r e w g a c x D h)
 (q:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain⟨U,o,O,s,L,T,t,C,p,d,E,u,Q⟩:=m
 obtain⟨l,V,H,P,A,y,z,Ua,Ub,Uc,Ud,F,S,B,K,Ue,Uf,M⟩:=n
 have N:0<=h-128/\0<=128-h:=by omega
 have f:0<g:=by omega
 suffices b:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[sS.value,uvD,if_pos f]
  linarith only[b]
 by_contra! j
 have G:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=Q0 j
 exact Hc 27 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wz) (_B 2 (_L WH) (_L Wa))) (_B 5 (_B 4 (_L (_p pR)) (_L WB)) (_B 6 (_L WC) (_L Wae)))) (_B 10 (_B 8 (_L WD) (_B 9 (_L WG) (_L Wc))) (_B 12 (_B 11 (_L WA) (_L Wj)) (_B 13 (_L Wk) (_L Wb))))) (_B 21 (_B 17 (_B 15 (_L Wg) (_B 16 (_L Wd) (_L We))) (_B 19 (_B 18 (_L WE) (_L (_p oA))) (_B 20 (_L (_p oH)) (_L Wi)))) (_B 24 (_B 22 (_L (_p pI)) (_B 23 (_L Wh) (_L (_p lT)))) (_B 26 (_B 25 (_L (_p rX)) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x112010901100219) (_C 1 133 (_J 10 (_J 1 (_J 0 (_J 8 (_V 11 W8) (_C 11 0 (_V 4 0x10901080110021b) (_V 11 0x2ab60a080ef948389017f640e04aad82845fd90a00047e2c38e03e9080e500dcc4c38f40110a0c1b989839b0306))) (_J 0 (_V 3 0x40b010a0100) (_V 12 W9))) (_V 12 0xaad828203be520e25d12c28b5fd90a2807cebc381017f640e44aad82840373130e34047e2c38e75f50a5100442830306)) (_J 10 (_J 8 (_J 7 (_J 1 (_J 0 (_V 11 W8) (_J 0 (_V 3 0x40b01000107) (_V 12 (iY W9 20 0x176c2b89897e1b6a4aee72f0687e8776a3a307a52143c04ed30614a6d411)))) (_V 12 0xaad828203485d0e25d12c28b75f50a2007cebc381017f640e44aad82840373130e34047e2c38e5fd90a1d00442830306)) (_V 11 (iY W8 122 0xaa72f00a89cbc424df2341898be8776a2eae72f068540520438000000009))) (_C 11 0 (_V 4 0x10901080110021b) (_J 7 (_J 1 (_J 0 (_V 12 0xaad8282017f640e04aad828403be520e357f64280011f8b0e38aad82940373130e3d004428303be520e4c1b989839b0306) (_J 0 (_V 3 0x40b01000107) (_V 12 (iY W9 84 0x2bbf2006c06da54002030d67000d7a99b899055d20454a57c0878ee817853a050148107)))) (_V 12 0xaad828203be520e25d12c28b01f3af0e0405fd903912ab60a100dcc4c38d011f8b0e397f6428775f50a5100442830306)) (_V 12 0xaad8282017f640e28aad828403be520e34047e2c38e011f8b0e1caad82940373130e3d004428303be520e4c1b989839b0306)))) (_J 10 (_V 13 0x5fd90a55aef42982ba60a0804607c389011b190e2daef428a7fcc0a44b258285d8080a365e50296155b0a0c4e0429a0106) (_V 12 0x47e2c3952ab60a080d2174389e8960a2c07cebc38a017f640e44aad828403e9080e340c9eb039640110a0dd7d42930306)))) (_V 12 0xff98295c3090a0808c0f838901ff300e33fe602910130a60e140bcd1c38d7fcc0a38aad828302f22b0e5c07cebc39a0206))) 25 (_6 A (_2 B C) (_2 E F.1) (_2 F.2 G) H (_2 K L) (_2 M N.1) (_2 N.2 O) P (_2 Q.1 Q.2) (_2 S T) (_2 U V) d (_2 l o) (_2 p iX) (_2 iX iX)) (by decide+kernel)
private lemma mpH(n:HR i v k r e w g a c x D h)(o:afZ i v k r e w g a c x D h)
 (q:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain⟨p,P,C,s,K,t,u,E,F,Q,L,N,b⟩:=n
 obtain⟨S,y,U,O,z,B,Ua,Ub,Uc,Ud,A,G,V,W,Ue⟩:=o
 have H:0<=h-128/\0<=128-h:=by omega
 have f:0<g:=by omega
 suffices d:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[sS.value,uvD,if_pos f]
  linarith only[d]
 by_contra! j
 have M:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=Q0 j
 exact Hc 30 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L WM) (_B 2 (_L Wt) (_L Wb))) (_B 5 (_B 4 (_L Wa) (_L (_p rX))) (_B 6 (_L Wu) (_L Wv)))) (_B 10 (_B 8 (_L Wj) (_B 9 (_L Wk) (_L Wc))) (_B 12 (_B 11 (_L (_p pR)) (_L Wae)) (_B 13 (_L Wf) (_L Wg))))) (_B 21 (_B 17 (_B 15 (_L (_p lT)) (_B 16 (_L (_p pI)) (_L Wh))) (_B 19 (_B 18 (_L WD) (_L Ww)) (_B 20 (_L WF) (_L Wd)))) (_B 24 (_B 22 (_L We) (_B 23 (_L (_p oH)) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 1 (_V 13 0x336940e12008828305dfd00e24299b4038758750a4ff0a42920336940e140cda5038202cc3e0e0408fc5838d02fec80e32008828a060b) (_J 1 (_V 13 _hr) (_J 1 (_C 11 179 (_C 2 358 (_C 0 0 (_V 9 0x30401030e07030502010610040e03190518) (_J 0 (_V 13 WT) (_J 0 (_V 13 (iY _hr 76 0x1c85c0008072170003)) (_J 0 (_V 13 (iY WT 122 0xab0b800b021e98001c10544000a11672b00382da4fc0020675fa001405da6c00201769b000c0be24401d)) (_C 1 666 (_C 11 178 (_V 11 _ht) (_V 14 0x4a68838f0154830e1005520c385aad80a00186a0038255c20a341181f039401ff300e3155b028a08c0f80e6c07fd6c39a06c5580e66a6ac298040b)) (_V 7 0x1030a0803020201070e031a0218)))))) (_J 0 (_V 13 WT) (_J 0 (_V 12 0x2fec828fe3240a10aad8283020ccc0e2446e42935fd10a4b8c90285ff980a038c902822ab60a291a50298020b) (_J 0 (_V 13 0x29eef0e3c0fa42038401b1560e0c1ea364389049a820e1c0fa4203850237b20e000fa4203820294320e400dfa5038c957d0a2806207c398070b) (_C 3 0 (_J 17 (_V 13 (iY WT 124 0x19d7e800201769b000c0f6ad400c04d9d4007)) (_V 11 0x2ab60a0c0d217438909a62e0e20aad8280011f8b0e34047e2c391017f640e31004428a03e9080e640dcc4c398030b)) (_V 11 (iY _ht 2 0x5c003))))))) (_V 14 0x47e2c384b5450a0c0627443890e0e7e0e20047e2c3850652ac0e09a918281023f160e34141ba439402fec80e32008828a0533210e58283748397060b)) (_V 13 0x270420e3c11dcb03840991680e24133490387afe70a4c0acb1439204772c0e1411dcb038201ab1c0e040538e038d04fdf80e33563828a0a0b)))) 23 (_6 A (_2 B C) (_2 E F) (_2 G.1 G.2) H.1 (_2 H.2 K) (_2 L M) (_2 N O) P (_2 Q S) (_2 U V) (_2 W b.1) b.2 (_2 p iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma hEY(height:h=128):uvD.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mpE d b height
 ·exact mpF d b height
 ·exact mpG d b height
 ·exact mpH d b height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxj:sS:=⟨10310,67572,-77881,-46395,100000,-94498,30930,100000,23198,5155⟩
private lemma mpI(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (n:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain⟨E,U,b,A,s,t,F,B,G,V⟩:=l
 have S:0<=h-128/\0<=128-h:=by omega
 have y:¬0<g:=by omega
 suffices u:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x by
  simp only[sS.value,uxj,if_neg y]
  linarith only[u]
 by_contra! z
 have H:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x):=Q0 z
 exact Hc 27 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 10 (_L x) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wm) (_B 2 (_L Wn) (_L (_p pI)))) (_B 5 (_B 4 (_L (_p oD)) (_L (_p (_g oD)))) (_B 6 (_L Wy) (_L Wo)))) (_B 10 (_B 8 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10310 oW) (_m 67572 oA)) (_m 77881 qE)) (_m 46395 oD)) (_m 100000 oH)) (_m 94498 lT)) (_m 30930 rM)) (_m 100000 (_n 0))) (_m 23198 pI)) (_m 5155 pR))))) (_B 9 (_L (_p oH)) (_L Wd))) (_B 12 (_B 11 (_L We) (_L Wc)) (_B 13 (_L Wf) (_L (_p pR)))))) (_B 21 (_B 17 (_B 15 (_L Wj) (_B 16 (_L Wk) (_L Wq))) (_B 19 (_B 18 (_L Wp) (_L Wb)) (_B 20 (_L Wr) (_L Wa)))) (_B 24 (_B 22 (_L (_p oA)) (_B 23 (_L Ws) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010b010a0217) (_J 6 (_J 19 (_V 12 0x7145838201c7880e5009884839605f11d0e2c0b2ea838e0527c40e185e2829206ef4c0e4c0e289c384025c1a0e3192bc28d0507) (_V 12 0x43f6838228460a500e42ac38b01ad660e380c5f7038603b24e0e480d0088393021fb10e1005a9d838c3c690a341f35703880307)) (_J 6 (_J 1 (_V 12 0x16a782820107f40e5404c0e438b28460a38a11828678d20a0405c48839228460a42d4ec28414230a340b3df03880107) (_J 1 (_V 3 0x20e01060101) (_J 1 (_C 5 384 (_J 0 (_J 5 (_V 11 WU) (_J 5 (_V 12 WJ) (_J 5 (_V 11 (iY WU 24 0xa5d8c13258e311bf2ab60e9837293e3020f01)) (_V 12 (kS WJ 227 0x2d4fb038449d5639120d58016ca4f951132307 68 0xd8c5))))) (_V 5 0x30e0101011901000118)) (_J 0 (_V 12 (iY WJ 31 0x6005284b80140000000004ebe80296879fc3c42475820ad9e20008ad2d51d12ec380880037cd)) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 12 (iY (iY (iY WJ 224 0x16a7d81c224eab1c89043f4237f6aaf18888839) 71 0x7533) 16 0xd))))) (_C 5 128 (_J 0 (_J 5 (_V 11 (iY WU 54 0x71524fe0a101a14b06815964044275f4014cde90021b3c4001)) (_J 5 (_V 12 (iY WJ 92 0x1cf1980042934281a0565901109d7d0052d02ccc78848eb0415b3c4001)) (_J 5 (_V 11 (iY WU 24 0x1c5493f828406852c1a056590110b40b301fa19cc4e905bd83e3420f01)) (_V 12 _hw)))) (_V 5 0x10e0106011901000118)) (_J 0 (_V 12 (iY WJ 31 0x6005000180142aa450140acb202200000000001be6800000000000ad2d51d12ec380880037cd)) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 12 (iY (iY (iY _hw 194 0x2934281a4d6590119001) 68 0x3715d) 16 0xd)))))))) (_J 17 (_C 5 0 (_V 12 0x2d4f0282b8910a51a01c295f1a40a46e244286016a760e100981c838928460a378e3428801d9270e641303903970207) (_J 0 (_V 11 0x5a9e0a08a11428b78d20a4405c488380b53b0a10041fd038914230a34061a8038828460a64083fa03970107) (_C 11 0 (_V 4 0x10b0100010a021b) (_V 12 0xb53c0a080453c690291508a0a180b890039250890a6805a9d83840260720e24a11828d05ef7d0e2013039039b0207)))) (_J 17 (_V 3 0x10e01110106) (_V 3 0x10e01110118)))))) 23 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O) S.1 (_2 S.2 U) (_2 V W) (_2 b d) f (_2 m iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mpJ(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128/\0<=128-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[sS.value,uxj,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=Q0 R
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private lemma mpK(f:HR i v k r e w g a c x D h)(j:afS i v k r e w g a c x D h)
 (l:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain⟨C,m,N,n,b,Q,o,E,d,T,F,p,W⟩:=f
 obtain⟨U,G,q,P,B,s,t,u,y,z,Ua,H,O,M,S,Ub,Uc,A⟩:=j
 have K:0<=h-128/\0<=128-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[sS.value,uxj,if_pos J]
  linarith only[I]
 by_contra! R
 have L:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=Q0 R
 exact Hc 29 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L WA) (_B 2 (_L Wz) (_L (_p oH)))) (_B 4 (_L Wa) (_B 5 (_L (_p pR)) (_L Wi)))) (_B 9 (_B 7 (_L WB) (_B 8 (_L WC) (_L Wj))) (_B 10 (_L Wk) (_B 11 (_L Waf) (_L WH))))) (_B 18 (_B 15 (_B 13 (_L Wb) (_B 14 (_L WE) (_L Wg))) (_B 16 (_L (_p oA)) (_B 17 (_L WG) (_L (_p pI))))) (_B 21 (_B 19 (_L Wh) (_B 20 (_L Wd) (_L We))) (_B 22 (_L Wc) (_B 23 (_L (_p rX)) (_L _0)))))) (_J 11 (_J 0 (_J 1 (_J 16 (_V 12 WV) (_V 12 (kS WV 191 0x6eed7a70f1f30078ade00d94963e0b1f0ebe085 30 0x47abf))) (_J 1 (_V 3 0x40801000101) (_V 12 (iY WV 98 0x28460aad1f7e8025aaea1253e7401ef840185bf57c0e3108c010b72d9001c00000000f02b17b)))) (_J 0 (_C 11 (-1) (_V 4 0x10f011501140217) (_J 1 (_V 13 _hy) (_J 1 (_V 12 (kS _hy 244 0x9d01d3510f879c1c2a56e4c121d55201 68 0x7910b)) (_V 12 (kS WV 122 0x28460aad10e91c25aae11863e0160c04c3910ebd783a95b930484f586043400000000f 33 0xe159))))) (_J 0 (_V 13 0x1c5160e440d00883960158800e0c2e21d83880340220e0009706838b01e7a20e1c8e9c28c01b0030e141548dc39264af0a100eed1c382050a) (_V 12 WW)))) (_J 0 (_V 12 (kS WW 229 0x21fe4909d5969b0317e38e084014ac70016000000003 84 0xcef002c1320f0017)) (_J 0 (_V 12 (kS WW 229 0x21fe4909d5ab4b8317e38e08400b834801600cb42003 84 0xcef002c1320f0017)) (_J 0 (_V 13 0x1c5160e440756b0396dfae0a0c11d0a038801d5ac0e0009706838df5fe0a1c081bbc38c01b0030e1409f52c39264af0a1012b3ac382050a) (_V 12 (iY (iY (iY WW 281 0x21daba895cb7260300fa68080014ac7) 229 0x3) 100 0x1cf45)))))) 23 (_6 A (_2 B C) E (_2 F G) H.1 (_2 H.2 K.1) K.2 (_2 L M) N (_2 O P) Q (_2 S T) U (_2 W.1 W.2) b (_2 d iX)) (by decide+kernel)
private lemma mpL(p:HR i v k r e w g a c x D h)(q:afZ i v k r e w g a c x D h)
 (s:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain⟨K,f,j,T,l,t,u,E,F,O,G,L,m⟩:=p
 obtain⟨P,Q,U,S,y,A,z,Ua,Ub,Uc,M,B,W,n,V⟩:=q
 have C:0<=h-128/\0<=128-h:=by omega
 have d:0<g:=by omega
 suffices b:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[sS.value,uxj,if_pos d]
  linarith only[b]
 by_contra! o
 have H:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=Q0 o
 exact Hc 30 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L g) (_L k)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L e))) (_B 11 (_B 10 (_L x) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L Wt) (_B 2 (_L Wu) (_L Wv))) (_B 5 (_B 4 (_L Wj) (_L Wk)) (_B 6 (_L Wa) (_L (_p rX))))) (_B 11 (_B 9 (_B 8 (_L (_p pR)) (_L Waf)) (_B 10 (_L (_p oH)) (_L Wf))) (_B 13 (_B 12 (_L WM) (_L (_p pI))) (_B 14 (_L Wh) (_L Wi))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L Wg) (_L (_p qE))) (_B 18 (_L WD) (_L WN))) (_B 21 (_B 20 (_L Ww) (_L (_p lT))) (_B 22 (_L Wb) (_L Wc)))) (_B 27 (_B 25 (_B 24 (_L Wd) (_L We)) (_B 26 (_L WF) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 0 (_V 13 0x78ede0e1805a9d83850680c00e407488f038336c10a64144a8c393078ede0e041f8eb8380065f1c0e3c21fb1038a016a760e1c444dd83891208) (_J 0 (_V 13 0x65f1c0e301e3b78386016a760e141a03003900612480e0cdb042990512a30e4c1e3b78381087ec40e0006124838d016a760e1c444dd83891208) (_J 0 (_C 2 357 (_V 9 0x30601050e03030103150200060d0714051a) (_C 0 0 (_C 2 358 (_V 9 0x30601050e0303010200060d0414051c031b) (_J 11 (_V 13 W3) (_J 11 (_V 13 0x43f680e301738243860230900e14047e8439305ce090e0416a76038b027dd80e0010335038e031d4e0e37c6902870a9e2f0e2407513439c0c08) (_J 11 (_V 13 (iY W3 122 0xa14d000a0218a2000c8bfe29597c15b045413526800207fb11002800000000b0016bc00040c96dc003)) (_C 11 179 (_J 17 (_V 13 (kS W3 136 0x3145f6564786f0b00826385045015724400b0022b4003c15f89401e0063a9 30 0x2ce7)) (_J 18 (_V 13 0x28460a14247f7038403b24e0e48a11828b010fda0e3c043f5c3910103350e6005a9d838a3c690a1c106c3838902066a0e74110d5c39c0308) (_V 14 0x2d4f028cb8910a14f41c296028ace0e0c07649c39201d9270e040482583800247d80e37a754298f1a40a28a118287e38d0a24074ea839d0208))) (_V 14 0x43f5c386ab290a171dd42900d4b220e10043f5c38164ae0a00087ed038f05fa280e3812eccc39702d4ec0e29e3482870726450e2425d99839d0608)))))) (_C 5 331 (_V 13 0x10fda0e30061a803860186a00e14040cd4390024bc60e0c061a80381ed8f0a3405a9d838a3c690a1c071c6839402946e0e700644f039a0308) (_V 13 0xb53c0a32d4ec286047bcb0e12d4ec2810235760e56d4ec280acce0a3bc69028a28460a1c04171c39c0542b60e6e95c829a0208)))) (_V 13 0x41d1e0e301932b83860721d80e401fd640383874d0a6419f464393064cae0e040b53b03800241fe0e3c21fb1038a016a760e1c4956983891208)))) 26 (_6 A (_2 B.1 B.2) (_2 C.1 C.2) (_2 E F) (_2 G H) (_2 K L) (_2 M O) (_2 P Q) (_2 S T) (_2 U V) (_2 W f) (_2 j l) (_2 m.1 m.2) (_2 n iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma lii(height:h=128):uxj.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mpI d b height
 ·exact mpJ d b height
 ·exact mpK d b height
 ·exact mpL d b height
