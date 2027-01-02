import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
namespace fL9
def WO:=0x1ad00a08103c29023c40a24103c281081b0a397f3028035a30a19607428306180a2ac0e82980307
def We:=0x103c28450020a4430084f6428123c40a20103c28608f10a006b4028d4bf30a2818602850309
def Wq:=0x50020a2c85bc2867e950a3c070cf438350020a25cd3c28050020a1cba4c2822cb00a34ee702880a280a046c1828e0505
def WJ:=0x290b1104f6060c0c29093e05180019100f0e1e080a0127030502
def Wf:=0x1c10282031e0a040c782851be70a000c782910e070a105c2c289095a0a30063c28d16eb0a20b8582970107
def WP:=0x7040a085c2c28b031e0a18063c28113ed0a146f9c280031e0a44381c284095a0a305bac2880107
def Wn:=0x10a0a042e74291040603d20a2c2568290010a0a10095c28307040a344fb428a018f0a0836442890108
def Wr:=0x10a0a0453dc291095a0a000f4828b010a0a101c1028d07030a304fb428a018f0a085bac2890108
def WK:=0x1c10292010a0a045ce828614f70a00256828e010a0a100f4828f13ed0a289504293018f0a0817182890108
def Wp:=0x3ee50a2068a428740c20a2c058c683893ee50a0d6aec28024bc0a048c5029022df0a38bb0828c07cb0a08cec82860505
def WQ:=0x7040a342ba428804ad0a1c2ae828b0ae90a0c2568280063c0a0424cc28e07cb0a3c063c2820c020a180b202990105
end fL9
open fL9
open ProximityPrize.SubmissionBinaryLower.ar2
namespace fMa
abbrev Wa:_F:=(_p (_s oH (_n 16)))
abbrev Wb:_F:=(_p (_s (_n 16) oH))
abbrev Wc:_F:=(_p (_s (_s (_n 1) oI) lT))
abbrev Wd:_F:=(_p (_a (_s (_s (_m 2 oW) oJ) (_m 4 lT)) (_m 3 oI)))
abbrev Wg:_F:=(_p (_s (_s oA oD) (_m 2 sZ)))
abbrev Wh:_F:=(_p (_s (_a (_m 2 sZ) oD) oA))
abbrev Wi:_F:=(_p (_s (_n 1) oD))
abbrev Wk:_F:=(_p (_a qE oH))
abbrev Wl:_F:=(_p (_s oD lT))
abbrev Wm:_F:=(_p (_a (_s pI pR) (_m 4 oH)))
abbrev Wj:_F:=(_p (_s pR (_m 4 oH)))
abbrev Wo:_F:=(jQ (_p (_s pR (_m 8 oH))) (_p (_s (_m 4 oH) pR)))
abbrev Ws:_F:=(jQ (_p (_g lT)) (Bp (_p (_s oA (_n 2))) (_p (_g oJ))))
abbrev Wt:_F:=(jQ (_p (_s (_s (_s oA oJ) oW) oH)) (jQ (_p (_s (_a (_s oW oA) oJ) oH)) (Bp (_p (_a (_s oW oA) oJ)) (_p (_s (_s oA oJ) oW)))))
abbrev Wu:_F:=(jQ (_p qE) (jQ (_p (_s (_s (_s oA oJ) oW) oH)) (_p (_s (_a (_s oW oA) oJ) oH))))
abbrev Wv:_F:=(jQ (_p qE) (jQ (_p (_s (_s (_s oA oJ) oW) oH)) (jQ (_p (_s (_a (_s oW oA) oJ) (_m 3 oH))) (_p (_s rM (_m 4 oH))))))
abbrev Ww:_F:=(jQ (_p (_s oA (_n 2))) (jQ (_p (_g oA)) (jQ (_p (_s oJ (_n 2))) (_p (_g oJ)))))
abbrev Wx:_F:=(jQ (_p oJ) (_p (_a oW oJ)))
abbrev Wy:_F:=(jQ (_p (_s pR (_m 12 oH))) (jQ (_p (_s (_m 4 oH) pR)) (_p (_s pI pR))))
abbrev Wz:_F:=(jQ (_p (_s qE pR)) (_p (_s (_a oA oI) oH)))
abbrev WA:_F:=(jQ (_p (_s pR (_m 8 oH))) (jQ (_p (_s qE (_m 6 oH))) (jQ (_p (_a (_a (_s (_s (_m 3 oH) rX) (_m 2 pR)) oJ) oA)) (_p (_a (_a (_s (_m 6 oH) (_m 2 pR)) oA) oI)))))
abbrev WB:_F:=(_p (_a (_a (_s qE pR) oA) oI))
abbrev WC:_F:=(jQ (_p (_s pR (_m 8 oH))) (jQ (_p qE) (jQ (_p (_s (_a (_s oH oW) oA) oJ)) (_p (_s (_a (_s oW oA) oJ) (_m 5 oH))))))
abbrev WD:_F:=(jQ (_p (_s pR (_m 8 oH))) (jQ (_p qE) (jQ (_p (_s (_a (_s (_m 5 oH) oW) oA) oJ)) (_p (_s (_a (_s oW oA) oJ) (_m 9 oH))))))
abbrev WE:_F:=(_p (_a (_s (_s oJ (_m 2 pR)) rX) oA))
abbrev WF:_F:=(_p (_s (_s (_a (_m 2 pR) rX) oA) oJ))
abbrev WG:_F:=(jQ (_p (_g lT)) (Bp (_p (_s rX (_n 1))) (_p (_s (_n 1) rX))))
abbrev WH:_F:=(_p (_s (_s (_a (_m 2 oA) oI) (_m 4 lT)) oJ))
abbrev WI:_F:=(_p (_s (_a (_a (_s (_a (_m 4 pR) (_m 4 oA)) (_m 2 oD)) (_m 5 oI)) (_n 2)) (_m 5 oJ)))
abbrev WL:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 1039 oW) (_m 6481 oA)) (_m 7519 oD)) (_m 4577 pR)) (_m 1039 oI)) (_m 9560 lT)) (_m 3052 qE)) (_m 14000 oD)) (_m 2288 pI)) (_m 520 rM))))
abbrev WM:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 2 oW) (_m 13 oA)) (_m 15 oD)) (_m 9 pR)) (_m 18 oI)) (_m 19 lT)) (_m 6 qE)) (_m 18 oD)) (_m 5 pI)) (_m 2 rM))))
abbrev WN:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 798 oW) (_m 5101 oA)) (_m 5899 oD)) (_m 3591 pR)) (_m 6665 oI)) (_m 7143 lT)) (_m 2394 qE)) (_m 11000 oD)) (_m 1796 pI)) (_m 399 rM))))
end fMa
open fMa
section ProofsMoreEdge72row5_72345
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur2:sS:=⟨1039,6481,-7519,-4577,1039,-9560,3052,14000,2288,520⟩
private lemma mqr(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (p:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain⟨U,m,Q,q,H,n,o,S,s,C,L,V,E⟩:=j
 obtain⟨F,d,W,A,t,u,O,M,B,K⟩:=l
 have N:0<=h-16/\0<=16-h:=by omega
 have f:¬0<g:=by omega
 suffices b:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x by
  simp only[sS.value,ur2,if_neg f]
  linarith only[b]
 by_contra! y
 have G:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x):=by clear*-y;omega
 exact Hc 22 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 10 (_L g) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Ws) (_B 2 (_L Wt) (_L (_p pI)))) (_B 5 (_B 4 (_L Wg) (_L Wh)) (_B 6 (_L (_p pR)) (_L (_p (_g pR)))))) (_B 10 (_B 8 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 1039 oW) (_m 6481 oA)) (_m 7519 oD)) (_m 4577 pR)) (_m 1039 oI)) (_m 9560 lT)) (_m 3052 qE)) (_m 14000 (_n 0))) (_m 2288 pI)) (_m 520 rM))))) (_B 9 (_L Wi) (_L Wu))) (_B 12 (_B 11 (_L (_p rM)) (_L Wv)) (_B 13 (_L Wa) (_L Wb))))) (_B 21 (_B 17 (_B 15 (_L Ww) (_B 16 (_L Wc) (_L Wd))) (_B 19 (_B 18 (_L (_p oI)) (_L Wk)) (_B 20 (_L Wx) (_L (_p (_s (_a oA oI) oJ)))))) (_B 25 (_B 23 (_B 22 (_L (_p lT)) (_L (_p oA))) (_B 24 (_L (_p (_a oW oI))) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x116010801040218) (_J 1 (_J 19 (_V 12 0xb2c02820c070a41eb4829792db0a210be428c7e950a062a7028f8a9c0a4d65942863b9c0a4828a028a0507) (_V 12 0x6b40282040f0a416074288282f0a312fcc2815fcc0a3d400829335a30a188f1029206180a297f302910307)) (_J 1 (_J 11 (_V 13 0x8f00a081038288040f0a30103c2810bec0a2c956028f040f0a50478428619510a0c082028a25580a44ca882980107) (_J 11 (_V 3 0x20c0101010b) (_J 11 (_J 0 (_V 12 0x8f00a081038288410c040f0a2c9560280040f0a50478428619510a0c2fb029202080a28ca882980107) (_C 11 0 (_V 4 0x10801000104021a) (_V 13 0x8f00a090430103c28b25580a3c103c299010011e10a18757c2830bec0a48082028a29670a44eaf829a0107))) (_J 0 (_V 12 0x8f00a081038288430c040f0a04082028b25580a00103c29411e10a1865442830bec0a48ca882980107) (_C 11 0 (_V 4 0x10801000104021a) (_V 13 0x8f00a090c30103c28102080a2c956028f040f0a64040047842861d5f0a0c2fb029229670a44eaf829a0107)))))) (_J 9 (_C 5 0 (_J 0 (_J 14 (_V 10 0x6b40282040f0a41607428823c40a24103c28150020a397f3028035a30a18186028a0307) (_J 14 (_V 11 WO) (_J 14 (_V 11 0x8f00a083ac02901d5f0a202fb028919510a64a00428f28010a38478428602080a28f5a42950107) (_V 12 (iY (sD WO 30 240 0x825) 0 0xb821000accf42980307))))) (_V 4 0x101011b0100011a)) (_J 0 (_V 11 0x8f00a0810382880bec0a24956028011e10a18654428302080a28103c291040f0a68ca882980107) (_C 11 0 (_V 4 0x10801000104021c) (_V 12 0x11e00a0804405f60289081c0a052ab028f081b0a6c8f082863abe0a0c104028a52c70a45d5f029c0207)))) (_J 9 (_V 3 0x10c01090101) (_V 3 0x10c01090119)))))) 24 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F.1 F.2) G (_2 H K) (_2 L M) (_2 N.1 N.2) O (_2 Q S) (_2 U V) (_2 W d) (_2 m n) (_2 o iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mqs(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[sS.value,ur2,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear*-R;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private lemma mqt(b:HR i v k r e w g a c x D h)(d:afS i v k r e w g a c x D h)
 (m:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain⟨U,f,N,Q,j,T,n,E,l,V,F,o,p⟩:=b
 obtain⟨W,L,P,O,A,q,s,t,u,y,z,G,S,H,B,Ua,Ub,M⟩:=d
 have C:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[sS.value,ur2,if_pos J]
  linarith only[I]
 by_contra! R
 have K:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear*-R;omega
 exact Hc 22 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L Wy) (_B 2 (_L (jQ (_p (_g lT)) (_p (_s oA (_n 2))))) (_L Wa))) (_B 4 (_L Wb) (_B 5 (_L Wd) (_L (_p rM))))) (_B 9 (_B 7 (_L (_p (_a (_s oW oA) oJ))) (_B 8 (_L (_p (_s (_s oA oJ) oW))) (_L Wz))) (_B 10 (_L WL) (_B 11 (_L Wl) (_L WA))))) (_B 18 (_B 15 (_B 13 (_L Wc) (_B 14 (_L Wm) (_L Wo))) (_B 16 (_L (_p oD)) (_B 17 (_L WB) (_L (_p oA))))) (_B 21 (_B 19 (_L (_p oI)) (_B 20 (_L (_p pI)) (_L Wj))) (_B 22 (_L (_p lT)) (_B 23 (_L Wi) (_L (_p rX))))))) (_J 11 (_J 0 (_J 8 (_J 1 (_V 11 We) (_V 11 (kS We 210 0x10f6c007000043db 60 0x143f))) (_V 12 (kS We 137 0x81e14216250d1a6c70946933d1d14603a00893e5801ca81a005 60 0x4439))) (_J 0 (_V 3 0x402010b0100) (_V 12 (iY We 60 0x103c2842c3e1a79366528002b53a2470c800e0000006000000002b350030000000d77fb)))) (_J 11 (_J 14 (_J 0 (_J 8 (_J 1 (_V 11 We) (_V 12 (iY (sD We 30 167 0x2e002d231d06603a00493e5801c2fac005) 0 0x43402920309))) (_V 12 (kS We 137 0x81e14216250d1a6c70946933d1d14603a00893e5801ca81a005 60 0x4439))) (_J 0 (_V 3 0x4020100010e) (_V 12 (iY We 60 0x103c2842c3e1a79366528005af3a34c07401127cb00389f2c00a12210000488400377fb)))) (_J 1 (_V 11 (iY We 76 0xc07400a301d0024000000012210034000c003)) (_V 12 0x40f0a1030088f1028b50020a04103c28613d90a306b4028d1ad30a392fcc28a06180a144f642920309))) (_J 11 (_V 13 0x2cb00a4cb0f829715830a1198482822c3e0a2dfa5428f3b9c0a405aec28767da0a30eacc2940a280a140cb82950509) (_V 12 0x6b40293040f0a1044002822c3e0a2cf0a428f23c40a40103c28650020a303f2828a469d0a5018602850309)))) 24 (_6 A (_2 B C.1) C.2 (_2 E F) G.1 (_2 G.2 H) K (_2 L M) N (_2 O P) Q (_2 S T) U (_2 V W) f (_2 j l)) (by decide+kernel)
private lemma mqu(p:HR i v k r e w g a c x D h)(q:afZ i v k r e w g a c x D h)
 (u:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain⟨s,S,H,T,t,y,z,G,M,U,B,K,d⟩:=p
 obtain⟨W,l,N,O,Ua,C,Ub,Uc,Ud,Ue,A,L,f,o,b⟩:=q
 have E:0<=h-16/\0<=16-h:=by omega
 have m:0<g:=by omega
 suffices j:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[sS.value,ur2,if_pos m]
  linarith only[j]
 by_contra! n
 have F:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear*-n;omega
 exact Hc 24 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L WC) (_B 2 (_L (_p rM)) (_L WD))) (_B 5 (_B 4 (_L Wa) (_L Wb)) (_B 6 (_L WL) (_L Wd)))) (_B 11 (_B 9 (_B 8 (_L Wc) (_L Wk)) (_B 10 (_L WE) (_L WF))) (_B 13 (_B 12 (_L (_p rX)) (_L Wo)) (_B 14 (_L Wm) (_L (_p lT)))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_p oD)) (_L (_p pI))) (_B 18 (_L Wj) (_L WG))) (_B 21 (_B 20 (_L Wg) (_L Wh)) (_B 22 (_L WH) (_L Wl)))) (_B 27 (_B 25 (_B 24 (_L WI) (_L (_p oI))) (_B 26 (_L Wi) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 2 (_V 13 0x48b00a2c30b4286a5d60a3f832028306f80a5c66ac29548b00a2522c02873fda0a08d68028d47880a2030c02810605) (_J 2 (_V 13 0x35a00a40eb0028b0c2d0a1a5f9828f28e80a0cba4c2953ac00a24eb0028747880a0828e82910c300a0516c028e0605) (_J 2 (_C 2 44 (_V 9 0x30b01060e030309030702020611070e051a) (_C 4 0 (_C 11 22 (_V 4 0x114021c011b011a) (_J 0 (_V 13 Wq) (_J 0 (_V 13 0x35a00a40d68c28b19ff0a1955d428f8a340a10d68c28947880a00d68c2871ba40a0909c42960c300a051a7c29a0605) (_J 0 (_V 13 0x3e900a417f3028b29670a1ac4dc28f7feb0a0d7f3028936650a017f3028742710a454dd02880e380a046c1829a0705) (_J 12 (_V 13 (iY Wq 106 0x234d001dfa440050223003d7ffc001)) (_V 12 0x103c2863c290a3f9814284040f0a006b4028d1ad30a317f3029650020a4c8f1028806180a06801029c0305)))))) (_J 0 (_V 13 (iY Wq 16 0x7f5637320a4cfc10a234d00248d340077e910014088c00f172c0014c6d0009112e003d964c015)) (_J 0 (_V 13 0x8f000a423c2028b2f2d0a1a4c4828442710a563c20289bec00a023c202871d6a0a0882002810195100e6d8ef029a1005) (_J 0 (_V 13 0x3e900a417f3028b29670a19ffac2835fcc0a24d9942805fcc0a1d09c429153740a2038e0281b1370a6c6c1829a0705) (_J 12 (_V 13 (iY Wq 16 0x7f5637320a4cfc10a0000003977700027cb20029777000e172c0014c6d0009112e003d964c015)) (_C 5 41 (_C 6 0 (_V 12 0x42c028610b00a0023c028d08f10a302fb028802080a0475a028e2e010a74b80429c19510a6ca80429a0105) (_C 5 40 (_V 12 0x42c028610b00a00b80428708f00a3423c428c0bec0a2008202814b690a38b80429e19510a6ca80429a0105) (_V 11 0x53700a10956028708f00a3423c428c0bec0a200820281040f0a78a59c29d19510a6c654429a0105))) (_J 18 (_V 13 0x11e00a40478428b713d0a112ac029211e10a24478428217d80a201040281081e0a6067fc29c32a20a6c3b8029a0205) (_C 11 22 (_V 9 0x219030301120109010202110214041e011c) (_V 12 0x103c286e6050a10103c2801ad00a346b4c28c5fcc0a59400829323c40a201860281a0040a78f0a429b0305)))))))))) (_V 13 0x1a270a40c70028b8ce70a3cc38c28307290a5c88f829531c00a24c700287144b0a084a2428d3b9c0a2028a02810505)))) 26 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) (_2 H K) (_2 L.1 L.2) (_2 M N) (_2 O S) (_2 T U) (_2 W b) (_2 d.1 d.2) (_2 f l) (_2 o s) (_2 t iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma edb(height:h=16):ur2.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mqr d b height
 ·exact mqs d b height
 ·exact mqt d b height
 ·exact mqu d b height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row5_72345
section ProofsTEdgeCost4x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private lemma mnp(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (n:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain⟨H,o,V,p,M,f,m,d,q,C,K,N,L⟩:=j
 obtain⟨E,W,b,A,s,t,O,B,F,P⟩:=l
 have Q:0<=h-16/\0<=16-h:=by omega
 have y:¬0<g:=by omega
 suffices u:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x by
  simp only[sS.value,uyM,if_neg y]
  linarith only[u]
 by_contra! z
 have G:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x):=by clear*-z;omega
 exact Hc 13 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 10 (_L g) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Ws) (_B 2 (_L Wv) (_L (_p pI)))) (_B 5 (_B 4 (_L (_p pR)) (_L (_p (_g pR)))) (_B 6 (_L Wt) (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 2 oW) (_m 13 oA)) (_m 15 oD)) (_m 9 pR)) (_m 18 oI)) (_m 19 lT)) (_m 6 qE)) (_m 18 (_n 0))) (_m 5 pI)) (_m 2 rM)))))))) (_B 10 (_B 8 (_L (_p oI)) (_B 9 (_L (_p rM)) (_L Wg))) (_B 12 (_B 11 (_L Wh) (_L Wi)) (_B 13 (_L Wk) (_L Ww))))) (_B 21 (_B 17 (_B 15 (_L Wu) (_B 16 (_L Wa) (_L Wb))) (_B 19 (_B 18 (_L Wc) (_L (_p (_s (_a oA oI) oJ)))) (_B 20 (_L Wx) (_L Wd)))) (_B 24 (_B 22 (_L (_p oA)) (_B 23 (_L (_p (_a oW oI))) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010b010a0217) (_J 5 (_J 19 (_V 12 0x190216141f164b0b230f4105071157132d041e0c0a080506) (_V 12 0xf0202142d0b150f2705311129131b04120c060861070306)) (_J 5 (_J 1 (_V 13 0x502020b020f020506011311021209040d09020823071a170106) (_J 1 (_V 3 0x20f01050101) (_J 1 (_C 5 48 (_J 0 (_J 13 (_V 11 0x5020f0b02010d0d130002120904060c020810070106) (_J 13 (_V 12 0x5020201020d1300021209040f09060c020810071e170106) (_J 13 (_V 11 0x5020f0b02010d0d13000f120904060c020803070106) (_V 11 0x5020201020d130009040f09060c020812071e170106)))) (_V 5 0x30f0101011901000118)) (_J 0 (_V 12 0x502020b0610130009040d09060c0208120702181a170106) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 0x50202011311021909040f09060c020825071e1a0106)))) (_V 13 0x502020b040f020502011311021209040d09060c23071a170106)))) (_J 14 (_C 5 0 (_V 12 0x140213140b15180e130524043c0908080f07311978170406) (_J 0 (_V 11 0x502020b060e130009040d090208120702191a170106) (_C 11 0 (_V 4 0x10b0100010a021b) (_V 11 0x502060e02051311021a09040f09020825071e1b0106)))) (_J 14 (_V 3 0x10f010e0105) (_V 3 0x10f010e0118)))))) 23 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O) P (_2 Q.1 Q.2) (_2 V W) (_2 b d) f (_2 m iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mnq(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[sS.value,uyM,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear*-R;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private lemma mnr(b:HR i v k r e w g a c x D h)(d:afS i v k r e w g a c x D h)
 (j:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[sS.value,uyM,if_pos J]
  linarith only[I]
 by_contra! R
 have L:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear*-R;omega
 exact Hc 14 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L WA) (_L Wy)) (_B 3 (_L (_p oI)) (_B 4 (_L Wd) (_L (_p rM))))) (_B 8 (_B 6 (_L Wl) (_B 7 (_L (_p (_a (_s oW oA) oJ))) (_L (_p (_s (_s oA oJ) oW))))) (_B 9 (_L Wa) (_B 10 (_L Wb) (_L WM))))) (_B 17 (_B 14 (_B 12 (_L Wc) (_B 13 (_L WB) (_L Wz))) (_B 15 (_L (_p oA)) (_B 16 (_L Wm) (_L (_p pI))))) (_B 20 (_B 18 (_L Wj) (_B 19 (_L Wg) (_L Wh))) (_B 21 (_L (_p rX)) (_B 22 (_L Wi) (_L _0)))))) (_J 13 (_J 0 (_J 1 (_V 12 0x203170e0c08120c0206280b06010f0f090506044602030a) (_J 1 (_V 3 0x40801000101) (_V 12 0x203170e30080600120c0206280b0f01090506044602030a))) (_J 0 (_C 11 (-1) (_V 4 0x10e011501130216) (_J 1 (_V 13 0x2030c08120c0206110b06010f0f2005171206042f022e16030a) (_J 1 (_V 12 0x203010e120002060c010f0f31052812060430025016030a) (_V 12 0x2031d0e240806000c0c0206280b0f01090506044c02030a)))) (_J 0 (_V 13 0x191029141103910829001e0d18070c0b0f0543110a043302050a) (_V 12 0xf1002032e082900120d0206280b0905491106042f02030a)))) (_J 0 (_V 12 0x2030b080600170d120c0206280b0f0f090506042f02030a) (_J 0 (_V 12 0x203050806001d0d0c0c0206280b0f0f090506042f02030a) (_J 0 (_V 13 0x191017140b03370817001e0c0c07240b0f051f110a043f02050a) (_V 12 0xf1002030a081700120c0206280b0905251106042f02030a))))) 22 (_6 A B C (_2 E F) G (_2 H.1 H.2) K.1 (_2 K.2 L) M (_2 N O) P (_2 Q S) T (_2 V.1 V.2) W (_2 f iX)) (by decide+kernel)
private lemma mns(j:HR i v k r e w g a c x D h)(l:afZ i v k r e w g a c x D h)
 (o:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain⟨E,m,n,T,p,q,s,F,M,O,B,K,f⟩:=j
 obtain⟨U,P,Q,S,t,A,u,y,z,Ua,G,L,V,b,N⟩:=l
 have H:0<=h-16/\0<=16-h:=by omega
 have I:0<g:=by omega
 suffices d:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[sS.value,uyM,if_pos I]
  linarith only[d]
 by_contra! J
 have C:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear*-J;omega
 exact Hc 15 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L WD) (_B 2 (_L (_p rM)) (_L WM))) (_B 4 (_L (_p oI)) (_B 5 (_L Wd) (_L WC)))) (_B 9 (_B 7 (_L Wa) (_B 8 (_L Wb) (_L Wk))) (_B 11 (_B 10 (_L WE) (_L WF)) (_B 12 (_L (_p rX)) (_L WG))))) (_B 20 (_B 16 (_B 14 (_L (_p pI)) (_B 15 (_L Wl) (_L Wo))) (_B 18 (_B 17 (_L Wm) (_L (_p oD))) (_B 19 (_L Wj) (_L WH)))) (_B 23 (_B 21 (_L WI) (_B 22 (_L Wg) (_L Wh))) (_B 25 (_B 24 (_L (_p lT)) (_L Wc)) (_B 26 (_L _0) (_L _0)))))) (_J 0 (_V 13 0xf82c30109844042028601142d133e0948003c104808180182030c02) (_J 0 (_V 13 0x3c0d3e0b0c042611300601142d133e0948000c12180182030c02) (_J 0 (_J 12 (_C 2 44 (_V 13 0x50d100b06040311240610090a0017120608020105170d190102) (_J 5 (_V 13 WJ) (_J 5 (_V 13 0xf0d100b05040713100912050400090e05120601200305190302) (_J 5 (_V 13 (iY WJ 66 0xc018e03f9c09482894145c3000145878a87)) (_J 15 (_V 13 (iY WJ 80 0x26050110271f)) (_C 11 22 (_V 13 0x2047407310c02050f100c0f0916120806013003121a32190302) (_V 13 0x2040111740702050f100c0f310e2915120806013003521a0302))))))) (_V 13 0x190d11040207290c29090c1818000f0e25121e080a0133030502)) (_V 13 0x1e036682e084700182c52ac4e68252000f0436021200406982832402)))) 25 (_6 A (_2 B C) E (_2 F G) H.1 (_2 H.2 K) (_2 L.1 L.2) (_2 M N) O (_2 P Q) (_2 S T) (_2 U V) b (_2 f.1 f.2) (_2 m n) (_2 iX iX)) (by decide+kernel)
lemma ldW(height:h=16):uyM.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mnp d b height
 ·exact mnq d b height
 ·exact mnr d b height
 ·exact mns d b height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur1:sS:=⟨798,5101,-5899,-3591,6665,-7143,2394,11000,1796,399⟩
private lemma mqn(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (n:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0<=h-16/\0<=16-h:=by omega
 have y:¬0<g:=by omega
 suffices u:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x by
  simp only[sS.value,ur1,if_neg y]
  linarith only[u]
 by_contra! z
 have H:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x):=by clear*-z;omega
 exact Hc 21 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 10 (_L g) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Ws) (_B 2 (_L Wv) (_L (_p pI)))) (_B 5 (_B 4 (_L (_p pR)) (_L (_p (_g pR)))) (_B 6 (_L Ww) (_L Wt)))) (_B 10 (_B 8 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 798 oW) (_m 5101 oA)) (_m 5899 oD)) (_m 3591 pR)) (_m 6665 oI)) (_m 7143 lT)) (_m 2394 qE)) (_m 11000 (_n 0))) (_m 1796 pI)) (_m 399 rM))))) (_B 9 (_L (_p oI)) (_L Wg))) (_B 12 (_B 11 (_L Wh) (_L Wi)) (_B 13 (_L Wk) (_L (_p rM)))))) (_B 21 (_B 17 (_B 15 (_L Wa) (_B 16 (_L Wb) (_L Wu))) (_B 19 (_B 18 (_L (_p (_s (_a oA oI) oJ))) (_L Wc)) (_B 20 (_L Wx) (_L Wd)))) (_B 24 (_B 22 (_L (_p oA)) (_B 23 (_L (_p (_a oW oI))) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010b010a0217) (_J 6 (_J 19 (_V 12 0x8c502821ee50a50d5b429673370a2cd37c28e63a10a183fbc29282860a4d188c2842ec20a301f2c28d0507) (_V 12 0x1c10282010a0a505c2c28b0a930a384fb428617bf0a4853dc2930e070a10256828c018f0a34baa82880107)) (_J 6 (_J 1 (_V 13 0x7040a080c7828b031e0a380c78286095a0a046f9c292031e0a44381c28413ed0a24063c28d32d20a209f682970107) (_J 1 (_V 3 0x20e01060101) (_J 1 (_C 5 48 (_J 0 (_J 5 (_V 11 0x7040a085c2c28b031e0a044fb42851be70a000c782910e070a10256828c018f0a345bac2880107) (_J 5 (_V 12 Wf) (_J 5 (_V 11 0x7040a085c2c28b031e0a044fb42851be70a005c2c2910e070a10256828c018f0a340bf82880107) (_V 11 (kS Wf 196 0x1c10282041a000c000000418f9001463e4011 61 0x671))))) (_V 5 0x30e0101011901000118)) (_J 0 (_V 12 (iY Wf 32 0x28291000a0000000034640151dea0034794400508d500046e1800515f50040273)) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 (kS Wf 199 0x382050408340018000000800000090000001 16 0x231b0000000000d))))) (_C 5 16 (_J 0 (_J 5 (_V 11 WP) (_J 5 (_V 12 (iY Wf 76 0x1c0a4400418f9001463e40110d190054643000d1e5100142354001)) (_J 5 (_V 11 (kS WP 120 0x1415 30 0x1415)) (_V 11 (iY (BH Wf 30 166 0x1c0a4400418f9001463e4011) 0 0x1b860014e3f401f2f11))))) (_V 5 0x10e0106011901000118)) (_J 0 (_V 12 (iY Wf 32 0x28000000a1a68000463e4011000000001398000000000006e1800515f50040273)) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 (iY (BH Wf 30 169 0x38148800800000090000001) 0 0x347f0014e3f40122f11)))))))) (_J 16 (_C 5 0 (_V 12 0x70402821be70a503dbc29525680a406f9c286381c0a1170b0289063c0a3451bc288473d0a66e1602970407) (_J 0 (_V 11 0x7040a080c7828b095a0a406f9c2800e070a104fb4289018f0a346824288031e0a649f682970107) (_C 11 0 (_V 4 0x10b0100010a021b) (_V 11 0x7040a082568290031e0a186f9c292031e0a68381c284170b0a24063c28d35f00a20b85829b0107)))) (_J 16 (_V 3 0x10e01100106) (_V 3 0x10e01100118)))))) 23 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O) T.1 (_2 T.2 U) (_2 V W) (_2 b d) f (_2 m iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma mqo(A:HR i v k r e w g a c x D h)(B:agv i v k r e w g a c x D h)
 (Q:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[sS.value,ur1,if_pos J]
  linarith only[I]
 by_contra! R
 have P:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear*-R;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private lemma mqp(j:HR i v k r e w g a c x D h)(l:afS i v k r e w g a c x D h)
 (n:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain⟨K,m,Q,b,d,T,o,B,f,U,C,p,q⟩:=j
 obtain⟨V,L,N,O,E,s,t,u,y,z,Ua,F,S,P,M,Ub,Uc,A⟩:=l
 have G:0<=h-16/\0<=16-h:=by omega
 have J:0<g:=by omega
 suffices I:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[sS.value,ur1,if_pos J]
  linarith only[I]
 by_contra! R
 have H:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear*-R;omega
 exact Hc 23 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L WA) (_B 2 (_L Wd) (_L (_p rM)))) (_B 4 (_L Wy) (_B 5 (_L (_p (_a (_s oW oA) oJ))) (_L (_p (_s (_s oA oJ) oW)))))) (_B 9 (_B 7 (_L Wa) (_B 8 (_L Wb) (_L WN))) (_B 10 (_L (_p oI)) (_B 11 (_L Wl) (_L (jQ (_p (_g lT)) (_p (_s oA (_n 2))))))))) (_B 18 (_B 15 (_B 13 (_L Wo) (_B 14 (_L Wm) (_L Wz))) (_B 16 (_L Wc) (_B 17 (_L WB) (_L (_p oA))))) (_B 21 (_B 19 (_L (_p pI)) (_B 20 (_L Wj) (_L (_p oD)))) (_B 23 (_B 22 (_L Wi) (_L (_p rX))) (_B 24 (_L (_p lT)) (_L _0)))))) (_C 1 17 (_J 14 (_J 0 (_J 3 (_J 11 (_V 12 Wn) (_V 12 (kS Wn 166 0xf9b1eb31a342a20005085000500b6000b 32 0x5cb))) (_J 3 (_V 3 0x40601000103) (_V 12 (iY Wn 91 0x850716033248604cb0d2622d40068586802010a000a01ae800e00000070229)))) (_J 0 (_J 12 (_J 3 (_J 11 (_V 12 Wn) (_V 12 (kS Wn 166 0xf9b1eb31a342a20005085000500b6000b 32 0x5cb))) (_J 3 (_V 3 0x4060103010c) (_V 12 (kS Wn 106 0x10a0e2c066490c18fc1a002a2001b085000500b6000b05530000154c001 31 0xe79)))) (_J 11 (_V 11 Wr) (_V 11 (kS Wr 166 0x1dad004476b400b02d8003c0b6000b 31 0x62b)))) (_J 0 (_V 13 0x23140a48fb942961a290a0773d42863ee50a0103082942ec20a3892f028522df0a2999a429307cb0a08cec82890508) (_V 12 WK)))) (_J 0 (_V 12 (kS WK 197 0xc1c00981a7800e2ada0030fb5001c000000f 76 0x14e9001cdab0019)) (_J 0 (_J 12 (_V 12 (kS Wr 122 0x10a0a040d3c0071f6a007c000001002d8003c0b6000b00000000155 30 0x132d)) (_V 12 (kS Wr 196 0x42828102d800500000017000000005c94005 30 0x45200000000000171f))) (_J 0 (_V 13 0xe080a484da029603fd0a04ee8028613680a004ad029001be0a149f6828a1d760a4c0c7828215670a2436b42980208) (_V 12 (kS WK 197 0x27780000fb50000000000f 92 0xdf3)))))) (_V 12 0x12b82920db10a0495a028727da0a504ad029015260a141ed428f095a0a340c7828206ab0a5c8b5c2980208)) 24 (_6 A (_2 B C) E (_2 F.1 F.2) G.1 (_2 G.2 H) K (_2 L M) N (_2 O P) Q (_2 S T) U (_2 V b) (_2 d f) (_2 m iX)) (by decide+kernel)
private lemma mqq(m:HR i v k r e w g a c x D h)(n:afZ i v k r e w g a c x D h)
 (p:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain⟨G,l,o,M,q,s,t,H,K,O,C,N,b⟩:=m
 obtain⟨Q,P,U,S,u,B,y,z,Ua,Ub,A,E,f,j,V⟩:=n
 have L:0<=h-16/\0<=16-h:=by omega
 have I:0<g:=by omega
 suffices d:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[sS.value,ur1,if_pos I]
  linarith only[d]
 by_contra! J
 have F:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear*-J;omega
 exact Hc 25 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L WC) (_B 2 (_L WD) (_L (_p rM)))) (_B 5 (_B 4 (_L WE) (_L WF)) (_B 6 (_L WN) (_L (_p oI))))) (_B 10 (_B 8 (_L Wd) (_B 9 (_L (_p rX)) (_L Wa))) (_B 12 (_B 11 (_L Wb) (_L (_p oD))) (_B 13 (_L Wk) (_L (_p pI)))))) (_B 21 (_B 17 (_B 15 (_L Wl) (_B 16 (_L Wj) (_L Wm))) (_B 19 (_B 18 (_L Wo) (_L WG)) (_B 20 (_L Wg) (_L Wh)))) (_B 25 (_B 23 (_B 22 (_L WH) (_L WI)) (_B 24 (_L (_p lT)) (_L Wc))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 1 (_V 13 0x125720e20e07028702de420e2c1087e038908770a5b0c0c2950125720e0c04b270381fc900a400542a038c381c0a08084e683862405) (_J 1 (_V 13 0xfc900a340495c8388381c0a1c0b790838bc0300a2421dc296c3030a540495c83830150a80e04c03028f381c0a08084e683862405) (_J 1 (_C 2 44 (_V 9 0x30801070e09030303180201060f07170519) (_C 11 22 (_J 0 (_V 13 Wp) (_J 0 (_V 13 WQ) (_J 0 (_V 13 (iY Wp 106 0xfb1878a9717ef1723608c98623d8040ad7ec00a645e000c000000101cb007855e0001)) (_C 5 41 (_V 14 0x542428834120a1d153c28a15090a0c7c242802a180a41de38294381c0a30256828228de0a5dd1e429bef1c0a6be4702990605) (_J 18 (_V 14 0x382028d0e070a21635c28a37ce0a48381c2830e070a049f6829412b40a300c7828234120a18510c29b4fb40a68ce982990205) (_V 14 0xe08028d37ce0a1c04f50c389bb4f0a4aed3c28383810a0404199838f9f680a512b4028c0c780a08a3782862cd50a6c04fb4039a0805)))))) (_J 0 (_V 13 Wp) (_J 0 (_V 13 WQ) (_J 0 (_V 13 (iY Wp 106 0xfb1878a9717ef1723608c98623d8040ad7ec00a645e000c000000101cb007855e0001)) (_J 17 (_V 13 (iY Wp 136 0x1f81c00107a80045e6bc001)) (_V 13 0x10a0a1c449428b3c440a28042828007040a401c0c29117bf0a3853dc293095a0a30063c28216eb0a18a7b829a0105))))))) (_V 13 0x96fc0a37ce4828802f7320e2c042c0038914ef0a5bec7c295f3920a0dc0e028165940a400542a038c381c0a080915e83862405)))) 25 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O) P (_2 Q S) (_2 U V) (_2 b.1 b.2) (_2 f j) (_2 l o) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma eda(height:h=16):ur1.Tt h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D f
 rcases f with ⟨d,b|b|b|b⟩
 ·exact mqn d b height
 ·exact mqo d b height
 ·exact mqp d b height
 ·exact mqq d b height
