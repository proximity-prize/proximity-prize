import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" h:max g:max => (by clear * - h g;omega)
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
namespace m4F
def WB:=0xd4169032bc10602c600118075420904da40c302404a4287030e0106
def WN:=0xc08ea030406460b1200350fa50c6a090c040e02d41703070105
def WC:=0x278828401b00a285be828321d80a23443c173428e09e20a1824c028007740a40276028c01b00a1407b82826c012409
def Wj:=0xe0729142d0a080308001201370b0c121b06030c430901100108
def WO:=0xe07040a020308000301370b0c121b06290e12114309521801100108
def Wl:=0xe071202370d1b062d0e030c370901135a180108
def WD:=0x40c1b0b040412071d0905000e0e0a0303021708010a0106
def Wm:=0x140905180c02e5136c0e14071b004e0f6c0a0c048d06d81a0305
def Wn:=0x5025b030300b744db040501f94346c01383c301007782860305
def WE:=0x1409e00cd8021b016c0e14074e00e512710a0c048d06e21a0305
def WP:=0x502405b428c017e0a0805c82906c0e1407e50d1b004e0f01010a2c3010080829b0305
def WF:=0x10c02020101010d0211010b0119021b
def Wk:=0x50243009b038501f80346c01383c1449c428301005b4286e21b0305
def WG:=0x14095b031b0105106c0e14074e0f6c0a0c048806e51ed81b0305
def WQ:=0x1380a3805d828a780901960a23c0083452f44805d828501b00a04f034c01009b828c0c07
def WH:=0x37429ac26d0201288282dd0501330a015c41c806083ed02c5010046428c0507
end m4F
open m4F
open ProximityPrize.SubmissionBinaryLower.ar2
namespace m4G
abbrev Wa:_F:=(_p (_s (_s (_n 1) oI) qE))
abbrev Wb:_F:=(_p (_a (_s (_s (_m 2 oJ) lT) (_m 4 qE)) (_m 3 oI)))
abbrev Wc:_F:=(_p (_s (_n 1) oW))
abbrev Wd:_F:=(_p (_s (_s oA oW) (_m 2 sZ)))
abbrev We:_F:=(_p (_s (_a (_m 2 sZ) oW) oA))
abbrev Wf:_F:=(jJ (_s (_s (_s (_m 8 oJ) (_m 4 lT)) (_n 34)) (_m 31 oI)) rX)
abbrev Wg:_F:=(_p (_a oD oH))
abbrev Wh:_F:=(_p (_a (_s pI pR) (_m 4 oH)))
abbrev Wi:_F:=(_p (_s pR (_m 4 oH)))
abbrev WA:_F:=(jQ (_p oD) (jQ (_p (_s (_s (_s oA lT) oJ) oH)) (_p (_s (_a (_s oJ oA) lT) oH))))
abbrev Wo:_F:=(jQ (_p oD) (jQ (_p (_s (_s (_s oA lT) oJ) oH)) (jQ (_p (_s (_a (_s oJ oA) lT) (_m 3 oH))) (_p (_s rM (_m 4 oH))))))
abbrev Wp:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 176 oA) (_m 175 oW)) (_m 105 pR)) (_m 213 oI)) (_m 213 qE)) (_m 70 oD)) (_m 53 pI)) (_m 12 rM)) (_m 3 rX))))
abbrev Wq:_F:=(jQ (_p (_g qE)) (Bp (_p (_s oA (_n 2))) (_p (_g lT))))
abbrev Wr:_F:=(jQ (_p lT) (_p (_a oJ lT)))
abbrev Ws:_F:=(jQ (_p (_s pR (_m 12 oH))) (jQ (_p (_s (_m 4 oH) pR)) (_p (_s pI pR))))
abbrev Wt:_F:=(jQ (_p (_s pR (_m 8 oH))) (jQ (_p (_s oD (_m 6 oH))) (jQ (_p (_a (_a (_s (_s (_m 3 oH) tR) (_m 2 pR)) lT) oA)) (_p (_a (_a (_s (_m 6 oH) (_m 2 pR)) oA) oI)))))
abbrev Wu:_F:=(_p (_a (_a (_s oD pR) oA) oI))
abbrev Wv:_F:=(jQ (_p (_s pR (_m 8 oH))) (jQ (_p oD) (jQ (_p (_s (_a (_s (_m 5 oH) oJ) oA) lT)) (_p (_s (_a (_s oJ oA) lT) (_m 9 oH))))))
abbrev Ww:_F:=(_p (_a (_s (_s lT (_m 2 pR)) tR) oA))
abbrev Wx:_F:=(_p (_s (_s (_a (_m 2 pR) tR) oA) lT))
abbrev Wy:_F:=(_p (_s (_s (_a (_m 2 oA) oI) (_m 4 qE)) lT))
abbrev Wz:_F:=(_p (_s (_a (_a (_s (_a (_m 4 pR) (_m 4 oA)) (_m 2 oW)) (_m 5 oI)) (_n 2)) (_m 5 lT)))
abbrev WI:_F:=(jQ (_p (_s (_s (_s oA lT) oJ) oH)) (jQ (_p (_s (_a (_s oJ oA) lT) oH)) (Bp (_p (_a (_s oJ oA) lT)) (_p (_s (_s oA lT) oJ)))))
abbrev WJ:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 oA) (_m 45 oW)) (_m 27 pR)) (_m 55 oI)) (_m 55 qE)) (_m 18 oD)) (_m 55 oW)) (_m 14 pI)) (_m 3 rM)) (_m 1 rX))))
abbrev WK:_F:=(jQ (_p (_g qE)) (Bp (_p (_s tR (_n 1))) (_p (_s (_n 1) tR))))
abbrev WL:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 20 oJ) (_m 67 oA)) (_m 87 oW)) (_m 53 pR)) (_m 103 oI)) (_m 103 qE)) (_m 36 oD)) (_m 51 oW)) (_m 26 pI)) (_m 4 rM))))
abbrev WM:_F:=(jQ (_p (_s pR (_m 8 oH))) (_p (_s (_m 4 oH) pR)))
end m4G
open m4G
section
section ProofsEdge73row15_93
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyA:sS:=⟨0,176,-175,-105,213,-213,70,0,53,12⟩
variable {i v k r e w g a c x D h fund:ℤ}
private lemma lcT(l:HR i v k r e w g a c x D h)(m:afY i v k r e w g a c x D h)
 (f:256<=h)(V:0<=fund)(Q:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain⟨H,o,K,p,E,O,n,j,q,F,L,S,T⟩:=l
 obtain⟨C,W,P,M,s,t,u,B,y,A⟩:=m
 have N:0<=h-256:=Q0 f
 have d:¬0<g:=Q1 C f
 suffices b:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[sS.value,uyA,if_neg d]
  linarith only[b]
 by_contra! z
 have G:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=Q0 z
 exact Hc 17 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 4 (_L w) (_B 5 (_L D) (_L e)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L v))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L WA) (_B 2 (_L Wo) (_L (_p pR)))) (_B 4 (_L (_p (_g pR))) (_B 5 (_L Wc) (_L (_p pI))))) (_B 9 (_B 7 (_L Wp) (_B 8 (_L (_p oI)) (_L Wa))) (_B 11 (_B 10 (_L (_p rM)) (_L Wq)) (_B 12 (_L (_p (_s oH (_n 256)))) (_L (_p oA)))))) (_B 19 (_B 16 (_B 14 (_L Wr) (_B 15 (_L Wf) (_L Wg))) (_B 17 (_L Wd) (_B 18 (_L We) (_L (_p rX))))) (_B 22 (_B 20 (_L (_p (_s (_a oA oI) lT))) (_B 21 (_L Wb) (_L (_p (_a oJ oI))))) (_B 24 (_B 23 (_L _0) (_L _0)) (_B 25 (_L _0) (_L _0)))))) (_C 4 (-1) (_J 0 (_Z 22 0) (_J 0 (_J 13 (_V 13 0x350532144c15af046a0bb0000d08e20d6903460f0c0903120106) (_V 13 0x35050c14af046a0bb000a508b00d6903460f0c09f907030e0106)) (_J 1 (_V 13 WB) (_J 1 (_V 3 0x20b01000101) (_J 1 (_V 13 (iY WB 80 0x680000064c27c46d3440bc3)) (_V 13 (kS WB 135 0xd00000025 63 0x2503))))))) (_C 11 (-1) (_V 4 0x10c010401110217) (_J 10 (_V 11 0xd41404335429a40ebc403027541c0c48057829746160106) (_C 11 0 (_V 4 0x104010a01110219) (_V 11 0x3505d508010a6903af100c0901aa0a1c0c48057829946160106))))) 22 (_6 A (_2 B C.1) C.2 (_2 E F) G (_2 H K) (_2 L M) (_2 N O) P (_2 Q S) T.1 (_2 T.2 V) W (_2 j n) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma lcU(C:HR i v k r e w g a c x D h)(E:agv i v k r e w g a c x D h)
 (A:256<=h)(T:0<=fund)(F:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-256:=Q0 A
 have J:0<g:=Q1 B A
 suffices I:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[sS.value,uyA,if_pos J]
  linarith only[I]
 by_contra! R
 have S:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=Q0 R
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private lemma lcV(j:HR i v k r e w g a c x D h)(l:afS i v k r e w g a c x D h)
 (b:256<=h)(d:0<=fund)(K:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain⟨C,o,U,p,E,S,q,L,m,f,F,s,M⟩:=j
 obtain⟨V,O,t,T,A,u,y,z,Ua,Ub,Uc,n,N,Ud,P,Ue,Uf,B⟩:=l
 have H:0<=h-256:=Q0 b
 have J:0<g:=Q1 V b
 suffices I:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[sS.value,uyA,if_pos J]
  linarith only[I]
 by_contra! Q
 have G:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=Q0 Q
 exact Hc 20 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L Ws) (_B 2 (_L Wt) (_L (_p oI)))) (_B 4 (_L Wc) (_B 5 (_L (_p rM)) (_L Wp)))) (_B 9 (_B 7 (_L (_p (_s oH (_n 256)))) (_B 8 (_L Wf) (_L Wb))) (_B 10 (_L Wd) (_B 11 (_L We) (_L Wu))))) (_B 18 (_B 15 (_B 13 (_L (_p (_s oW qE))) (_B 14 (_L (jQ (_p (_g qE)) (_p (_s oA (_n 2))))) (_L (_p oA)))) (_B 16 (_L Wh) (_B 17 (_L Wa) (_L Wi)))) (_B 21 (_B 19 (_L (_p rX)) (_B 20 (_L (_p pI)) (_L (_p tR)))) (_B 23 (_B 22 (_L (_p (_a (_s oJ oA) lT))) (_L (_p (_s (_s oA lT) oJ)))) (_B 24 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x10e0103010a0217) (_J 1 (_J 0 (_V 13 WN) (_J 0 (_V 3 0x40601010100) (_V 12 0x3021a838055028390061201460b3500a50c0c040e0203070105))) (_J 1 (_J 0 (_V 13 WN) (_J 0 (_J 13 (_V 11 0x43918075434d000d43ebc24301354080c4805782970105) (_C 11 0 (_V 4 0x103010d010a0218) (_V 11 0x4601d4103400350f010cb0090c0401a90a080c4805802980105))) (_V 12 0x3021f03805502836c061201340b3500a50c0c04200203070105))) (_J 1 (_V 14 0x1090a4c04f8294a608036b0a0c0de8286013e0a04057828bd41601910a4007342913c0499020f070505) (_V 12 0x35130c08af0348066a01460ba510b1110c04490203070105))))) 23 (_6 A (_2 B C) E (_2 F G) H (_2 K L) M.1 (_2 M.2 N) O (_2 P S) T (_2 U V) d (_2 f m) (_2 n.1 n.2) (_2 iX iX)) (by decide+kernel)
private lemma lcW(V:HR i v k r e w g a c x D h)(W:afZ i v k r e w g a c x D h)
 (T:256<=h)(d:0<=fund)(B:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain⟨C,f,b,j,E,l,m,M,F,N,G,O,n⟩:=V
 obtain⟨P,o,p,U,q,A,s,t,u,y,z,H,Q,S,Ua⟩:=W
 have K:0<=h-256:=Q0 T
 have J:0<g:=Q1 P T
 suffices I:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[sS.value,uyA,if_pos J]
  linarith only[I]
 by_contra! R
 have L:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=Q0 R
 exact Hc 24 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L (0:ℤ))) (_B 13 (_L fund) (_L a))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L Wv) (_L Wf)) (_B 3 (_L (_p oI)) (_L Wc))) (_B 6 (_B 5 (_L (_p tR)) (_L (_p rM))) (_B 7 (_L Ww) (_B 8 (_L Wx) (_L (_p (_s oH (_n 256)))))))) (_B 13 (_B 11 (_B 10 (_L Wp) (_L Wb)) (_B 12 (_L (_p pI)) (_L Wg))) (_B 15 (_B 14 (_L Wi) (_L Wy)) (_B 16 (_L Wz) (_B 17 (_L Wh) (_L Wa)))))) (_J 0 (_V 14 WC) (_J 0 (_V 14 (iY WC 92 0x3a5800f085200385d280093722002f5ffc3fb93810c2f002003480060eac00402190001)) (_J 0 (_V 14 0x42428b02100a13b0280dac2830e0802100a19e444058028002130a34057828c3c050d020f010509) (_V 14 (kS WC 140 0x4b02da409c83341c1251e40dd23500b124e000ac000001800000294000005b 53 0x5))))) 18 (_6 A B C E F G H.1 (_2 H.2 K) L M N O P Q S (_2 U b)) (by decide+kernel)
lemma lcS(height:256<=h):uyA.afT 3 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D l m j b
 rcases l with ⟨f,d|d|d|d⟩
 ·exact lcT f d height j b
 ·exact lcU f d height j b
 ·exact lcV f d height j b
 ·exact lcW f d height j b
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row15_93
section ProofsEdge73row12_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux9:sS:=⟨0,45,-45,-27,55,-55,18,55,14,3⟩
variable {i v k r e w g a c x D h fund:ℤ}
private lemma lcO(l:HR i v k r e w g a c x D h)(m:afY i v k r e w g a c x D h)
 (f:h=128)(W:0<=fund)(Q:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain⟨K,o,M,p,L,b,n,j,q,G,N,T,P⟩:=l
 obtain⟨F,U,d,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-128/\0<=128-h:=Q0 f
 have z:¬0<g:=Q1 F f
 suffices y:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund by
  simp only[sS.value,ux9,if_neg z]
  linarith only[y]
 by_contra! I
 have H:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund):=Q0 I
 exact Hc 14 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 4 (_L w) (_B 5 (_L D) (_L e)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L v))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L WI) (_B 2 (_L Wo) (_L WA))) (_B 5 (_B 4 (_L (_p (_s oH (_n 128)))) (_L (_p (_s (_n 128) oH)))) (_B 6 (_L (_p pR)) (_L (_p (_g pR)))))) (_B 10 (_B 8 (_L (_p pI)) (_B 9 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 oA) (_m 45 oW)) (_m 27 pR)) (_m 55 oI)) (_m 55 qE)) (_m 18 oD)) (_m 55 (_n 0))) (_m 14 pI)) (_m 3 rM)) (_m 1 rX))))) (_L (_p oI)))) (_B 12 (_B 11 (_L Wc) (_L Wa)) (_B 13 (_L (_p rM)) (_L Wq))))) (_B 21 (_B 17 (_B 15 (_L Wd) (_B 16 (_L We) (_L Wf))) (_B 19 (_B 18 (_L Wg) (_L (_p (_s (_a oA oI) lT)))) (_B 20 (_L (_p rX)) (_L (_p oA))))) (_B 24 (_B 22 (_L Wr) (_B 23 (_L Wb) (_L (_p (_a oJ oI))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114010a010f0218) (_J 21 (_J 0 (_V 13 0xe070d1613172d0a1b032d00030b3a151b061211030c01130108) (_J 0 (_J 1 (_V 13 Wj) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 13 (iY Wj 64 0xe000001250a3b1917140917)) (_V 14 WO)))) (_J 2 (_J 13 (_V 10 Wl) (_C 11 0 (_V 4 0x10a010d010f021b) (_V 10 (kS Wl 113 0x3 16 0x590000000003)))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))) (_J 0 (_V 13 (iY Wj 44 0x2d02000013002500350a1a1e1714091700007)) (_J 0 (_J 1 (_V 13 Wj) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 13 (iY Wj 64 0xe000001250a3b1917140917)) (_V 14 WO)))) (_J 2 (_J 13 (_V 10 Wl) (_C 11 0 (_V 4 0x10a010d010f021b) (_V 10 (kS Wl 113 0x3 16 0x590000000003)))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))))) 24 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F.1 F.2) G (_2 H K) (_2 L M) (_2 N O) P.1 (_2 P.2 Q) (_2 T U) (_2 W b) d (_2 j n) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma lcP(C:HR i v k r e w g a c x D h)(E:agv i v k r e w g a c x D h)
 (A:h=128)(T:0<=fund)(F:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain⟨G,U,H,V,W,b,d,K,f,L,M,N,j⟩:=C
 obtain⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-128/\0<=128-h:=Q0 A
 have J:0<g:=Q1 B A
 suffices I:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[sS.value,ux9,if_pos J]
  linarith only[I]
 by_contra! R
 have S:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=Q0 R
 linarith only[S,F,G,M,N,B,O,H,P,Q,K,L]
private lemma lcQ(d:HR i v k r e w g a c x D h)(f:afS i v k r e w g a c x D h)
 (W:h=128)(P:0<=fund)(M:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain⟨K,n,L,o,j,N,p,O,l,T,C,q,b⟩:=d
 obtain⟨U,E,s,Q,A,t,u,y,z,Ua,Ub,m,H,Uc,Ud,Ue,Uf,B⟩:=f
 have F:0<=h-128/\0<=128-h:=Q0 W
 have J:0<g:=Q1 U W
 suffices I:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[sS.value,ux9,if_pos J]
  linarith only[I]
 by_contra! R
 have G:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=Q0 R
 exact Hc 23 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L Ws) (_B 2 (_L Wt) (_L (_p rM)))) (_B 4 (_L (_p (_s oW qE))) (_B 5 (_L (_p (_s oH (_n 128)))) (_L (_p (_s (_n 128) oH)))))) (_B 9 (_B 7 (_L WJ) (_B 8 (_L Wu) (_L (_p oI)))) (_B 10 (_L Wa) (_B 11 (_L Wf) (_L (_p oA)))))) (_B 18 (_B 15 (_B 13 (_L Wb) (_B 14 (_L (_p rX)) (_L Wh))) (_B 16 (_L (_p pI)) (_B 17 (_L Wi) (_L Wd)))) (_B 21 (_B 19 (_L We) (_B 20 (_L Wc) (_L (_p tR)))) (_B 23 (_B 22 (_L (_p (_a (_s oJ oA) lT))) (_L (_p (_s (_s oA lT) oJ)))) (_B 24 (_L _0) (_L _0)))))) (_C 2 172 (_J 1 (_J 0 (_V 12 WD) (_J 0 (_V 3 0x40401010100) (_V 12 (iY WD 81 0x16000b8307870c048007)))) (_J 1 (_C 11 (-1) (_V 4 0x10b011301120218) (_J 0 (_V 12 WD) (_J 0 (_V 10 0x12010d000e0e37032d1103023708010d5a180106) (_V 12 0x40c200b1e0405010d071d090e000a0303021c08010a0106)))) (_J 1 (_V 14 0x1b2028f0fbd0a5015cc28c3d410a103ef428108b80a1c29f829604d80a0c6c7829001740a09bc34349c2970d0a7c06) (_V 11 0xe0f8004520112072d090a039b100302010d37170106)))) (_V 11 0x50f240512072d09090e0a0303025208010d1b170106)) 23 (_6 A (_2 B C) E (_2 F.1 F.2) G (_2 H K) L (_2 M N) O (_2 P Q) T (_2 U b.1) b.2 (_2 j l) (_2 m.1 m.2) (_2 iX iX)) (by decide+kernel)
private lemma lcR(f:HR i v k r e w g a c x D h)(j:afZ i v k r e w g a c x D h)
 (U:h=128)(G:0<=fund)(O:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain⟨V,l,W,P,m,n,o,H,K,L,B,M,p⟩:=f
 obtain⟨N,b,q,d,s,A,t,u,y,z,Ua,C,Q,S,E⟩:=j
 have T:0<=h-128/\0<=128-h:=Q0 U
 have J:0<g:=Q1 N U
 suffices I:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[sS.value,ux9,if_pos J]
  linarith only[I]
 by_contra! R
 have F:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=Q0 R
 exact Hc 25 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L (0:ℤ))) (_B 13 (_L fund) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L Wv) (_L (_p rM))) (_B 3 (_L Ww) (_B 4 (_L Wx) (_L WK)))) (_B 8 (_B 6 (_L WJ) (_B 7 (_L (_p rX)) (_L Wb))) (_B 9 (_L (_p tR)) (_B 10 (_L (_p pI)) (_L Wg))))) (_B 17 (_B 14 (_B 12 (_L Wi) (_B 13 (_L Wf) (_L (_p oW)))) (_B 15 (_L Wy) (_B 16 (_L Wz) (_L (_p (_s oH (_n 128))))))) (_B 20 (_B 18 (_L (_p (_s (_n 128) oH))) (_B 19 (_L (_p oI)) (_L Wa))) (_B 21 (_L (_p (_s oW qE))) (_B 22 (_L Wh) (_L _0)))))) (_J 0 (_V 14 0x9b2828807580a1c705828d84b80a400d5c28f16170a389b2828224640a0077e029526880a2819b02814e0601d60a300890285) (_J 0 (_V 14 0x77e028926ca0a201d602871c160a3466c029003570a3c585c28e26ca0a089a20280066c0a2c19b02814e0601d60a300890285) (_J 0 (_J 4 (_V 13 0xe091b08090709041b0212000a141b0b120a03011c1201060105) (_V 13 0xe0909071b041b02091312000a141b0b120a0301251201060105)) (_V 14 0x5f09e908ee0d015e0a40b03f043ba408d44de001cc54043828a2d010f0c0f05)))) 22 (_6 A B C.1 (_2 C.2 E) F (_2 G H) K (_2 L M) N (_2 O P) Q (_2 S T.1) T.2 (_2 V W) b (_2 d iX)) (by decide+kernel)
lemma lcN(height:h=128):ux9.afT 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D l m j b
 rcases l with ⟨f,d|d|d|d⟩
 ·exact lcO f d height j b
 ·exact lcP f d height j b
 ·exact lcQ f d height j b
 ·exact lcR f d height j b
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row12_94
end
section
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux7:sS:=⟨20,67,-87,-53,103,-103,36,51,26,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private lemma lbD(n:HR i v k r e w g a c x D h)(o:afY i v k r e w g a c x D h)
 (l:h=4)(q:0<=fund)(s:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain⟨H,t,P,u,K,m,p,b,y,F,M,N,O⟩:=n
 obtain⟨E,d,W,A,V,z,Q,B,C,S⟩:=o
 have L:0<=h-4/\0<=4-h:=Q0 l
 have j:¬0<g:=Q1 E l
 suffices f:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x by
  simp only[sS.value,ux7,if_neg j]
  linarith only[f]
 by_contra! I
 have G:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x):=Q0 I
 exact Hc 15 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 4 (_L w) (_B 5 (_L D) (_L e)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L v))) (_B 10 (_L g) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wq) (_B 2 (_L Wo) (_L WI))) (_B 5 (_B 4 (_L (_p pR)) (_L (_p (_g pR)))) (_B 6 (_L (_p pI)) (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 20 oJ) (_m 67 oA)) (_m 87 oW)) (_m 53 pR)) (_m 103 oI)) (_m 103 qE)) (_m 36 oD)) (_m 51 (_n 0))) (_m 26 pI)) (_m 4 rM)))))))) (_B 10 (_B 8 (_L (_p oI)) (_B 9 (_L Wc) (_L (_p (_s oH (_n 4)))))) (_B 12 (_B 11 (_L (_p (_s (_n 4) oH))) (_L (_p rM))) (_B 13 (_L Wg) (_L Wd))))) (_B 21 (_B 17 (_B 15 (_L We) (_B 16 (_L Wa) (_L (jQ (_p (_s oA (_n 2))) (jQ (_p (_g oA)) (jQ (_p (_s lT (_n 2))) (_p (_g lT)))))))) (_B 19 (_B 18 (_L WA) (_L (jQ (_p (_g qE)) (jQ (_p lT) (_p (_s (_a oJ lT) (_n 1))))))) (_B 20 (_L Wr) (_L Wb)))) (_B 25 (_B 23 (_B 22 (_L (_p (_s (_a oA oI) lT))) (_L (_p oA))) (_B 24 (_L (_p (_a oJ oI))) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x1160108010e0218) (_J 2 (_J 19 (_V 12 0x82057714c51701b30a226c24053c282270f01c60a4c0424284b40c140b0506) (_J 18 (_V 12 0x13814505004142885d09c902e512dd139f046c0c0c0bf9070306) (_J 18 (_V 12 0x68056714015c0a21f0240430282e5128e13d404900c100b67070406) (_V 12 0x4e05141401050a217427240b943f744a7c11b030302c07782870306)))) (_J 2 (_C 1 8 (_J 1 (_J 0 (_V 13 0x1a051408140914022401670014153504430d040b530786180106) (_V 12 0x1a055708140914022401670f141a57003504040bce070106)) (_J 1 (_V 3 0x20901020101) (_J 1 (_V 13 0x681450200918289ce01670fce153504430d240c040bba1986180106) (_J 0 (_J 16 (_V 11 0x1a055708140204014310670014153504240c53070106) (_J 16 (_V 12 0x1a05140204011410670014153504570d240c5307ae180106) (_J 16 (_V 11 0x1a055708140204014310670057153504240c10070106) (_V 11 0x1a0514020401141067003504570d240c6707ae180106)))) (_C 11 0 (_V 4 0x1080100010e021b) (_V 11 0x1a0514020401670f141a3504570d240cce07ae1b0106)))))) (_J 0 (_V 12 0x1a051408240a67003504430d240c040b6707141986180106) (_J 1 (_V 10 0x1a0557082401670f43003504040bce0714190106) (_J 1 (_V 3 0x20901020101) (_J 1 (_V 12 0x1a05570818091401670f141a57003504240c040bce070106) (_V 11 0x1a055708140a0401670f43003504240cce0714190106)))))) (_J 17 (_C 1 0 (_V 12 0x68056714171690116702d404015c0a34402d9c1f94680ae02980406) (_J 0 (_V 11 0x1a051408241167003504430d040b6707141a86180106) (_C 11 0 (_V 4 0x1080100010e021c) (_V 11 0x1a0524111402670f141b3504570d040bce07ae1c0106)))) (_J 17 (_V 3 0x10901110102) (_V 3 0x10901110119)))))) 24 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O.1) O.2 (_2 P Q) (_2 S V) (_2 W b) (_2 d m) (_2 p iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma lbE(N:HR i v k r e w g a c x D h)(O:agv i v k r e w g a c x D h)
 (C:h=4)(V:0<=fund)(W:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain⟨E,b,P,d,F,f,Q,S,j,G,H,K,l⟩:=N
 obtain⟨B,T,m,n,o,p,q,s,t,u,y,U,A,z,Ua,Ub⟩:=O
 have L:0<=h-4/\0<=4-h:=Q0 C
 have J:0<g:=Q1 B C
 suffices I:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[sS.value,ux7,if_pos J]
  linarith only[I]
 by_contra! R
 have M:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=Q0 R
 obtain A|A:=A
 ·linarith only[M,E,H,K,B,T,U,A,L,F,S,G]
 ·linarith only[M,E,H,K,B,P,A,L,F,Q,G]
private lemma lbF(u:HR i v k r e w g a c x D h)(y:afS i v k r e w g a c x D h)
 (s:h=4)(z:0<=fund)(p:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain⟨G,t,N,Ub,M,o,Uc,K,n,b,E,Ud,L⟩:=u
 obtain⟨U,V,d,P,A,Ue,Uf,Ug,Uh,Ui,Uj,H,O,S,W,Uk,f,B⟩:=y
 have C:0<=h-4/\0<=4-h:=Q0 s
 have l:0<g:=Q1 U s
 suffices j:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[sS.value,ux7,if_pos l]
  linarith only[j]
 by_contra! m
 have F:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=Q0 m
 exact Hc 16 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L Ws) (_L Wt)) (_B 3 (_L (_p (_s oH (_n 4)))) (_L (_p (_s (_n 4) oH))))) (_B 6 (_B 5 (_L (_p rM)) (_L WL)) (_B 7 (_L (_p oI)) (_L (_p (_a (_s oJ oA) lT)))))) (_B 12 (_B 10 (_B 9 (_L (_p (_s (_s oA lT) oJ))) (_L Wb)) (_B 11 (_L Wd) (_L We))) (_B 14 (_B 13 (_L Wc) (_L Wa)) (_B 15 (_L Wu) (_L Wh))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (jQ (_p (_s oD pR)) (_p (_s (_a oA oI) oH)))) (_L Wi)) (_B 19 (_L (_p (_s oW qE))) (_L (jQ (_p (_g qE)) (_p (_s oA (_n 2))))))) (_B 22 (_B 21 (_L (_p pI)) (_L WM)) (_B 23 (_L (jQ (_p (_s pR (_m 8 oH))) (_p (_s oD (_m 2 oH))))) (_L (_p tR))))) (_B 28 (_B 26 (_B 25 (_L (_p oA)) (_L (_p qE))) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_C 11 (-1) (_V 4 0x118010c010b021a) (_J 16 (_J 1 (_J 0 (_J 19 (_V 13 Wm) (_V 12 Wn)) (_J 0 (_V 3 0x40201010100) (_V 13 WE))) (_J 1 (_J 19 (_J 0 (_V 13 Wm) (_J 0 (_V 13 (kS Wm 105 0x3a0000004489448e800025 42 0x1d)) (_V 13 (iY Wm 40 0x2500ae00fe12891d45090f07000f0000000025)))) (_J 0 (_V 12 Wn) (_J 0 (_V 12 (iY Wn 87 0x588958818000000025)) (_V 12 (iY Wn 62 0xae00c612b1034517f10afe0d000f))))) (_J 1 (_V 13 0x20853745dac26d0300bf4282dd01b4107208570d01650a44501004642860505) (_V 12 0x4e1414096c0cee02dd016c101407e50d01870a44301004042860305)))) (_C 11 1 (_J 1 (_J 0 (_V 13 WP) (_J 0 (_V 3 0x40201010100) (_V 12 0x14096c0c01490a086c05c441b038501f94353800301004042860305))) (_J 1 (_J 0 (_V 13 WP) (_J 0 (_V 12 0x5024054428ce9026c01dd10140751004e0fe5120c041c060305) (_V 12 0x14096c0c012e0a086c0630414438501f94353800301004042860305))) (_J 1 (_V 14 0x2d85005c8297aa09025d0a30157828201720a07f03b2020a43409b429101610a2c70100b0829b0705) (_V 8 WF)))) (_C 3 5 (_J 22 (_J 0 (_V 13 Wk) (_J 0 (_V 3 0x40201160100) (_V 13 (iY Wk 110 0xd40077187809f40afb0d000f)))) (_C 1 4 (_C 8 0 (_J 1 (_V 13 WG) (_J 1 (_J 21 (_V 13 (iY WG 97 0xf08b48f3c04ad042a8d)) (_V 13 (iY WG 97 0x1300bb803a003c04ad040f8d))) (_J 1 (_V 13 0x20853745dac26d0300654282dd01b4167208b1111404c206571e0505) (_V 12 0x1a14240c22023301240e1407551104041006671e141c0105)))) (_C 10 7 (_C 11 3 (_J 1 (_V 4 0x4020101010f011f) (_J 1 (_V 13 0x14090c026c011407740d9f0f7112dd0a0c04016d0a19447c06e829b0305) (_J 1 (_V 13 0xd01401730a5f3824048028c02df0a0805cc28101200a5a942004f82912004ce06571d0805) (_V 8 (iY WF 0 0x7003b))))) (_V 8 0x1090107030d0112010a081e031d0220)) (_J 0 (_V 13 (kS WE 96 0xd400770f78090f07000f 16 0x1)) (_J 0 (_V 13 (kS Wk 190 0xc001 32 0xa0012c75d061f43835a42dd0c99)) (_V 13 (kS Wk 203 0x3 94 0x55004b1d1e03)))))) (_C 8 0 (_J 1 (_V 12 0x50c20030901240e1a0f1f0a04044306671e141d3e1b0105) (_J 1 (_V 12 0x2e03090104101b0e1a0f240a04044806671e141d481b0105) (_J 1 (_V 13 0x20853745dac26d0300654282dd01b4167208b1111404c206571e0505) (_V 11 0x1a14240c06031f01240e2d1104042406671e141d0105)))) (_C 11 3 (_J 1 (_J 0 (_V 12 0x50c0402240e670d09001a0f1f0a0404aa06141d3e1b0105) (_J 0 (_V 3 0x40201010100) (_V 13 (iY Wk 110 0xd400770f7809f40afb0d000f)))) (_J 1 (_J 0 (_V 12 0x50c0402240e670d09001a0f1f0a0404aa06141d3e1b0105) (_J 0 (_V 12 0x4022401480d1b001a0f1f12430a0404af06141d861b0105) (_V 13 0x1409a2021b01510e1407c50d4e0020128c0a0c04016d0a18046029b0305))) (_J 1 (_V 14 0x1a053945d9c279c300924282e50190167e08f611570b10046706ae1f0405) (_V 8 (iY WF 0 0x3060305))))) (_J 21 (_V 13 (kS WE 96 0xb801770f78095a085515 16 0x5)) (_V 12 0x8c032416480d1a0f1b151f12430a0404af06861f141d0105)))))) (_V 12 0x12143309480c8803480e3e08130d220f08041119711c0205))))) 26 (_6 (_2 A B) (_2 C.1 C.2) (_2 E F) (_2 G H.1) (_2 H.2 K) (_2 L.1 L.2) (_2 M N) (_2 O P) (_2 S U) (_2 V W) (_2 b d) (_2 f n) (_2 o t) (_2 iX iX) (_2 iX iX) (_q iX iX iX)) (by decide+kernel)
private lemma lbG(n:HR i v k r e w g a c x D h)(o:afZ i v k r e w g a c x D h)
 (l:h=4)(q:0<=fund)(s:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain⟨N,m,U,t,H,u,y,K,L,S,E,M,j⟩:=n
 obtain⟨O,p,V,T,z,B,Ua,Ub,Uc,Ud,A,F,b,f,d⟩:=o
 have C:0<=h-4/\0<=4-h:=Q0 l
 have J:0<g:=Q1 O l
 suffices I:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[sS.value,ux7,if_pos J]
  linarith only[I]
 by_contra! P
 have G:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=Q0 P
 exact Hc 18 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (jQ (_p (_s pR (_m 8 oH))) (jQ (_p oD) (jQ (_p (_s (_a (_s oH oJ) oA) lT)) (_p (_s (_a (_s oJ oA) lT) (_m 5 oH))))))) (_B 2 (_L Wv) (_L (_p (_s oH (_n 4)))))) (_B 5 (_B 4 (_L (_p (_s (_n 4) oH))) (_L (_p rM))) (_B 6 (_L Ww) (_L Wx)))) (_B 10 (_B 8 (_L WL) (_B 9 (_L Wc) (_L Wb))) (_B 12 (_B 11 (_L (_p tR)) (_L Wg)) (_B 13 (_L (_p oI)) (_L Wi))))) (_B 21 (_B 17 (_B 15 (_L (_p pI)) (_B 16 (_L Wh) (_L Wa))) (_B 19 (_B 18 (_L WM) (_L Wy)) (_B 20 (_L WK) (_L Wz)))) (_B 24 (_B 22 (_L Wd) (_B 23 (_L We) (_L (_p qE)))) (_B 26 (_B 25 (_L (_p (_s oW qE))) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 1 (_V 13 0x1760a29e024065828805100a083452f44805d828501740a0404e028f01b00a2cc01009b828c0c07) (_J 1 (_V 13 WQ) (_J 1 (_C 2 11 (_C 6 0 (_V 9 0x30a01090e0203050201060d0417031a0519) (_J 0 (_V 13 0xe50a67099008064a0a0b941405782807e01680f900b1004671a57190407) (_J 0 (_V 13 (kS WQ 78 0x1 17 0xb)) (_J 0 (_V 13 0x1a03b94299c2640200b28282e5057e00f60d900b1004671a57190407) (_C 3 21 (_V 13 0x68395c2890200890282570514006710790d240b04046b1bce1a0107) (_V 7 0x1090a03031002010717031b0219)))))) (_J 0 (_V 13 WH) (_J 0 (_V 13 0x680e6f0a2c0990083b126f05900008010a0d1004dd0c1f190407) (_J 0 (_V 13 (iY WH 79 0x6e8431996010d4426d15b9361670fc2928812889981)) (_J 17 (_V 13 (iY WH 79 0xac46f001bc9d926a04f)) (_C 11 5 (_V 4 0x1080116021a0119) (_J 19 (_V 13 0x50240a10283e51314004e0f51116c156c0b0c04f90cd81a71190307) (_V 14 0x4d0283141b1406140020101a0f431147186b15240b0404870cd61a0107)))))))) (_V 13 0x270380c8828a04220a2020402827714039f0a480c8828502d00a040c3028f05100a2e4010222828c2407)))) 25 (_6 A (_2 B C.1) (_2 C.2 E) (_2 F.1 F.2) G (_2 H K) (_2 L M) (_2 N O) S (_2 T U) (_2 V b) (_2 d f) j.1 (_2 j.2 m) (_2 p iX) (_2 iX iX)) (by decide+kernel)
lemma lbC(height:h=4):ux7.afT 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D l m j b
 rcases l with ⟨f,d|d|d|d⟩
 ·exact lbD f d height j b
 ·exact lbE f d height j b
 ·exact lbF f d height j b
 ·exact lbG f d height j b
