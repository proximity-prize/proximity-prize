import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
namespace m3O
def WC:=0x24e0a1e202c044028301100a080c4828109600a400660292049b0a181ca828c860e09af0a283950298220f0109
def Wn:=0x24e0a1e202c780c044028109600a000660292049b0a181ca828c03120a4618393c283950298220f0109
def Wk:=0x93828707b20a2c780c044028109600a40066029908c20a00126c28603120a4618382d1c28a220f0109
def Wo:=0x93828703120a202580280049b0a181ec828c860e06050a28884c3d902980109
def Wg:=0x40209600a200c48281c500024e0a381ec828c860406050a4888243d9029a0105
def Wp:=0x1ecc0a400718183860111cc0e08044380381b5260a4406b7c038b2d670a021fe828e1ee20a108c241ecc28f3b05
def Wt:=0x2204012802940c2f0a1818a0282c50a03120a440b0c28b024e0a0011f42938604220f0105
def Wh:=0x268208c35200d201f380809d82936c1101340a18078c28e241003690a2c0f18299090a0109
def Wa:=0x9a0802060a34280d2008078c28102760a01b04404d0286ce0c2410f30b090a0109
def Wb:=0x9a080a034802230102760a01b04404d028602060a3b38309043cc2c1030299090a0109
def WD:=0x4d02880116019c0a48086813a0280031402680a18103028e481004e90a2c485420602990209
end m3O
open m3O
open ProximityPrize.SubmissionBinaryLower.ar2
namespace m3P
abbrev Wc:_F:=(_p (_s (_n 1) oH))
abbrev Wd:_F:=(jJ (_s (_s (_s (_m 8 oW) (_m 4 oA)) (_n 34)) (_m 31 pI)) oI)
abbrev We:_F:=(_p (_s (_s (_n 1) pI) lT))
abbrev Wf:_F:=(_p (_a (_s (_s (_m 2 oW) oA) (_m 4 lT)) (_m 3 pI)))
abbrev Wi:_F:=(_p (_s (_s oJ oH) (_m 2 rX)))
abbrev Wj:_F:=(_p (_s (_a (_m 2 rX) oH) oJ))
abbrev Wl:_F:=(_p (_a (_s pR sZ) (_m 4 oD)))
abbrev Wm:_F:=(_p (_s sZ (_m 4 oD)))
abbrev Wr:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 1970 oJ) (_m 1970 oH)) (_m 1179 sZ)) (_m 1541 pI)) (_m 2400 lT)) (_m 786 qE)) (_m 590 pR)) (_m 134 rM)) (_m 34 oI))))
abbrev Ws:_F:=(jQ (_p (_s sZ (_m 8 oD))) (_p (_s (_m 4 oD) sZ)))
abbrev Wq:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 519 oJ) (_m 518 oH)) (_m 308 sZ)) (_m 630 pI)) (_m 630 lT)) (_m 206 qE)) (_m 154 pR)) (_m 36 rM)) (_m 9 oI))))
abbrev Wu:_F:=(jQ (_p (_g lT)) (Bp (_p (_s oJ (_n 2))) (_p (_g oA))))
abbrev Wv:_F:=(jQ (_p qE) (jQ (_p (_s (_s (_s oJ oA) oW) oD)) (jQ (_p (_s (_a (_s oW oJ) oA) (_m 3 oD))) (_p (_s rM (_m 4 oD))))))
abbrev Ww:_F:=(jQ (_p (_s (_s (_s oJ oA) oW) oD)) (jQ (_p (_s (_a (_s oW oJ) oA) oD)) (Bp (_p (_a (_s oW oJ) oA)) (_p (_s (_s oJ oA) oW)))))
abbrev Wx:_F:=(jQ (_p qE) (jQ (_p (_s (_s (_s oJ oA) oW) oD)) (_p (_s (_a (_s oW oJ) oA) oD))))
abbrev Wy:_F:=(jQ (_p (_s sZ (_m 12 oD))) (jQ (_p (_s (_m 4 oD) sZ)) (_p (_s pR sZ))))
abbrev Wz:_F:=(jQ (_p (_s sZ (_m 8 oD))) (jQ (_p (_s qE (_m 6 oD))) (jQ (_p (_a (_a (_s (_s (_m 3 oD) tR) (_m 2 sZ)) oA) oJ)) (_p (_a (_a (_s (_m 6 oD) (_m 2 sZ)) oJ) pI)))))
abbrev WA:_F:=(jQ (_p (_s sZ (_m 8 oD))) (jQ (_p qE) (jQ (_p (_s (_a (_s (_m 5 oD) oW) oJ) oA)) (_p (_s (_a (_s oW oJ) oA) (_m 9 oD))))))
abbrev WB:_F:=(_p (_s (_a (_a (_s (_a (_m 4 sZ) (_m 4 oJ)) (_m 2 oH)) (_m 5 pI)) (_n 2)) (_m 5 oA)))
end m3P
open m3P
section ProofsEdge73row11_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvm:sS:=⟨0,1970,-1970,-1179,1541,-2400,786,0,590,134⟩
variable {i v k r e w g a c x D h fund:ℤ}
private lemma lcJ(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (d:h=64)(W:0<=fund)(P:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain⟨L,o,Q,p,M,m,n,f,q,G,O,S,N⟩:=j
 obtain⟨F,V,b,A,s,t,u,B,C,H⟩:=l
 have E:0<=h-64/\0<=64-h:=by clear*-d;omega
 have z:¬0<g:=by clear*-F d;omega
 suffices y:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[sS.value,uvm,if_neg z]
  linarith only[y]
 by_contra! I
 have K:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear*-I;omega
 exact Hc 21 (_B 6 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 4 (_L v) (_B 5 (_L h) (_L k)))) (_B 9 (_B 7 (_L fund) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L c) (_L i)) (_B 12 (_L g) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wu) (_B 2 (_L Wv) (_L Ww))) (_B 5 (_B 4 (_L (_p (_s oD (_n 64)))) (_L (_p (_s (_n 64) oD)))) (_B 6 (_L (_p sZ)) (_L (_p (_g sZ)))))) (_B 10 (_B 8 (_L (_p pR)) (_B 9 (_L Wx) (_L Wr))) (_B 12 (_B 11 (_L (_p pI)) (_L Wc)) (_B 13 (_L Wi) (_L Wj))))) (_B 21 (_B 17 (_B 15 (_L (_p rM)) (_B 16 (_L Wd) (_L We))) (_B 19 (_B 18 (_L (_p (_a qE oD))) (_L (_p (_s (_a oJ pI) oA)))) (_B 20 (_L (_p oI)) (_L (jQ (_p oA) (_p (_a oW oA))))))) (_B 24 (_B 22 (_L Wf) (_B 23 (_L (_p oJ)) (_L (_p (_a oW pI))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 12 (-1) (_V 4 0x116010b010d0218) (_J 20 (_J 2 (_V 13 0x2e1828707b30a545c50297267a0a2c5c80283267a0a0840502902e2d0a505c1c2860f5a0a440a7828eaa130509) (_J 2 (_J 1 (_V 14 WC) (_J 1 (_V 3 0x20301020101) (_J 1 (_J 0 (_V 14 Wn) (_V 13 Wk)) (_J 0 (_V 14 (iY Wn 78 0x8000000000e3d840d803180bd018243a0c5ac0d1a0678255049f)) (_V 13 (iY Wk 62 0x8000000000e3d840c803080bfc296c0b0861b0e830650255049f)))))) (_J 8 (_J 0 (_V 10 Wo) (_C 12 0 (_V 4 0x10b0100010d021b) (_V 10 (iY (iY (iY Wo 172 0x1) 81 0x4b) 16 0x3)))) (_J 8 (_V 3 0x10301080102) (_V 3 0x10301080119))))) (_J 2 (_V 13 (kS Wk 140 0x8fa70d9e722016c00020ed200481b600090f70005 49 0x199)) (_J 2 (_J 1 (_V 14 WC) (_J 1 (_V 3 0x20301020101) (_J 1 (_J 0 (_V 14 Wn) (_V 13 Wk)) (_J 0 (_V 14 (iY Wn 78 0x8000000000e3d840d803180bd018243a0c5ac0d1a0678255049f)) (_V 13 (iY Wk 62 0x8000000000e3d840c803080bfc296c0b0861b0e830650255049f)))))) (_J 8 (_J 0 (_V 10 Wo) (_C 12 0 (_V 4 0x10b0100010d021b) (_V 10 (iY (iY (iY Wo 172 0x1) 81 0x4b) 16 0x3)))) (_J 8 (_V 3 0x10301080102) (_V 3 0x10301080119))))))) 24 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F.1 F.2) G (_2 H K) (_2 L M) (_2 N.1 N.2) O (_2 P Q) (_2 S V) (_2 W b) f (_2 m n) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma lcK(C:HR i v k r e w g a c x D h)(E:agv i v k r e w g a c x D h)
 (A:h=64)(T:0<=fund)(F:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-64/\0<=64-h:=by clear*-A;omega
 have J:0<g:=by clear*-B A;omega
 suffices I:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[sS.value,uvm,if_pos J]
  linarith only[I]
 by_contra! R
 have S:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear*-R;omega
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private lemma lcL(n:HR i v k r e w g a c x D h)(o:afS i v k r e w g a c x D h)
 (l:h=64)(L:0<=fund)(Q:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain⟨U,s,N,t,G,d,u,S,p,m,E,y,O⟩:=n
 obtain⟨f,W,H,P,A,z,Ua,Ub,Uc,Ud,Ue,q,T,B,K,Uf,Ug,M⟩:=o
 have C:0<=h-64/\0<=64-h:=by clear*-l;omega
 have j:0<g:=by clear*-f l;omega
 suffices b:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[sS.value,uvm,if_pos j]
  linarith only[b]
 by_contra! I
 have F:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear*-I;omega
 exact Hc 28 (_B 7 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L v) (_L h)) (_B 6 (_L k) (_L fund)))) (_B 10 (_B 8 (_L x) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L i) (_L g)) (_B 13 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wy) (_B 2 (_L (jQ (_p (_s qE sZ)) (_p (_s (_a oJ pI) oD)))) (_L (_p (_s oD (_n 64)))))) (_B 5 (_B 4 (_L (_p (_s (_n 64) oD))) (_L (_p rM))) (_B 6 (_L Wr) (_L Wc)))) (_B 10 (_B 8 (_L Ws) (_B 9 (_L (jQ (_p (_g lT)) (_p (_s oJ (_n 2))))) (_L (_p oI)))) (_B 12 (_B 11 (_L Wz) (_L We)) (_B 13 (_L Wi) (_L Wj))))) (_B 21 (_B 17 (_B 15 (_L Wl) (_B 16 (_L Wd) (_L Wf))) (_B 19 (_B 18 (_L (_p (_a (_a (_s qE sZ) oJ) pI))) (_L (_p pI))) (_B 20 (_L (_p (_s oH lT))) (_L (_p oJ))))) (_B 24 (_B 22 (_L Wm) (_B 23 (_L (_p pR)) (_L (_p tR)))) (_B 26 (_B 25 (_L (_p (_a (_s oW oJ) oA))) (_L (_p (_s (_s oJ oA) oW)))) (_B 27 (_L _0) (_L _0)))))) (_C 12 (-1) (_V 4 0x1140106010d021a) (_J 10 (_J 0 (_J 1 (_J 8 (_V 11 Wg) (_C 12 0 (_V 4 0x1060108010d021b) (_V 11 (iY (iY (iY Wg 185 0x539001214e4005) 81 0x4b) 16 0x1)))) (_V 12 Wp)) (_J 0 (_V 3 0x402010a0100) (_V 12 Wt))) (_J 10 (_J 8 (_J 7 (_J 0 (_J 1 (_V 11 Wg) (_V 12 Wp)) (_J 0 (_V 3 0x40201000107) (_V 12 (iY Wt 50 0x2e740000000000305dc24c81830887012021880ce0e7e1e5)))) (_V 10 (iY Wg 138 0x131a2fa80d0019a08491e38000c009))) (_C 12 0 (_V 4 0x1060108010d021b) (_J 7 (_J 1 (_J 0 (_V 12 (kS Wg 138 0x9600a18000029c8009c61208491e382cb801d 16 0x1)) (_J 0 (_V 3 0x40201000107) (_V 12 (iY Wt 78 0x88f0048281c0040288002b1860255805208ef03142134787)))) (_V 12 (kS Wp 266 0x7b4b19291c7c008161d37f01 92 0xaa9d003aaa74009))) (_V 11 (kS Wg 138 0x2580286131a2fa821b819c084a1e1c2cb801d 16 0x1))))) (_J 10 (_V 14 0x2a7e20e580cca803970185dc0e4023787838608e9a40e080cca8038a0389be0e4408870039904b6300e2c1281843959a6a0a1027bc2891d3f0a3c049c285) (_V 12 (iY Wp 92 0x993600187c2831387c717c214d5d46ba0291552820909e9ed0226dd692605035c11b)))))) 26 (_6 A (_2 B C.1) (_2 C.2 E) (_2 F G) H (_2 K L) (_2 M N) (_2 O.1 O.2) P (_2 Q S) (_2 T U) (_2 W d) f (_2 m p) (_2 q.1 q.2) (_2 iX iX)) (by decide+kernel)
private lemma lcM(m:HR i v k r e w g a c x D h)(n:afZ i v k r e w g a c x D h)
 (f:h=64)(K:0<=fund)(S:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain⟨o,j,T,q,B,s,t,N,E,U,F,L,l⟩:=m
 obtain⟨O,p,P,Q,u,A,y,z,Ua,Ub,Uc,G,V,W,Ud⟩:=n
 have C:0<=h-64/\0<=64-h:=by clear*-f;omega
 have d:0<g:=by clear*-O f;omega
 suffices b:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[sS.value,uvm,if_pos d]
  linarith only[b]
 by_contra! I
 have H:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear*-I;omega
 exact Hc 29 (_B 7 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L v) (_L h)) (_B 6 (_L k) (_L fund)))) (_B 10 (_B 8 (_L x) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L i) (_L g)) (_B 13 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L WA) (_B 2 (_L Wc) (_L (_p (_s oD (_n 64)))))) (_B 5 (_B 4 (_L (_p (_s (_n 64) oD))) (_L (_p tR))) (_B 6 (_L (_p rM)) (_L (_p (_a (_s (_s oA (_m 2 sZ)) tR) oJ)))))) (_B 10 (_B 8 (_L (_p (_s (_s (_a (_m 2 sZ) tR) oJ) oA))) (_B 9 (_L Wr) (_L (_p oI)))) (_B 12 (_B 11 (_L (_p (_a qE oD))) (_L Wf)) (_B 13 (_L Wm) (_L Ws))))) (_B 21 (_B 17 (_B 15 (_L Wl) (_B 16 (_L Wd) (_L We))) (_B 19 (_B 18 (_L (_p pR)) (_L (_p (_s (_s (_a (_m 2 oJ) pI) (_m 4 lT)) oA)))) (_B 20 (_L WB) (_L (_p lT))))) (_B 24 (_B 22 (_L Wi) (_B 23 (_L Wj) (_L (_p pI)))) (_B 26 (_B 25 (_L (_p (_s oH lT))) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 0 (_V 14 0x4aa460e11dc3028b0bcec20e0442716838246020a4c0d30f039204aa460e18122b9438003b33a0e3813b79838ad7220a14634c2891dc30a3c066c288) (_J 0 (_V 14 0x3b33a0e4412a918384770c0a2c2f3b08381035eac0e091808293034c3c0e4812a91838604ede60e035eac28cd7220a14634c2891dc30a3c066c288) (_J 0 (_C 5 166 (_C 10 0 (_V 14 0x93829107b20a101ec828b07b20a04a04828207b20a182b2428c03120a2a181455a0294220911110a683d902990108) (_C 2 333 (_V 13 0x24e0a441ec828407b20a04a04828207b20a1825802900ac90a300c4828a8605220907b20a6c3d9429a0108) (_V 14 0x49a0a10345c28b1ec80a06d038283049a0a183cc42901a2e0a0024e028e0c480a2808602851e0d0a5220248aac29b0408))) (_J 13 (_V 14 0x441a83846d4a0a2c07181838106678e0e080441a838673f80a42d67028087fa0a3806645438db5260a287b8828503370a24127c28f3b08) (_C 12 89 (_V 9 0x1040201030201060100020c0216041a0119) (_V 12 0x2580281157e0a0c093828e024d0a34258029807b20a540c4828a860506050a5c88243d9029a0108)))) (_V 14 0xa9882915b8e0a130c0828157bc0a0847b429331bd0a496e38286524c0a407f802801ac20a39707028a0fb40a140ff028f1e08)))) 25 (_6 A (_2 B C.1) (_2 C.2 E) (_2 F G.1) G.2 (_2 H K) (_2 L N) (_2 O P) Q (_2 S T) (_2 U V) (_2 W j) l.1 (_2 l.2 o) (_2 p iX) (_2 iX iX)) (by decide+kernel)
lemma hJt(height:h=64):uvm.afT 34 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D l m j b
 rcases l with ⟨f,d|d|d|d⟩
 ·exact lcJ f d height j b
 ·exact lcK f d height j b
 ·exact lcL f d height j b
 ·exact lcM f d height j b
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row11_94
section ProofsEdge73row9_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvo:sS:=⟨0,519,-518,-308,630,-630,206,0,154,36⟩
variable {i v k r e w g a c x D h fund:ℤ}
private lemma lda(m:HR i v k r e w g a c x D h)(n:afY i v k r e w g a c x D h)
 (j:h=32)(d:0<=fund)(L:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain⟨M,p,V,q,O,l,o,f,s,H,Q,N,P⟩:=m
 obtain⟨F,S,W,A,t,u,B,C,G,U⟩:=n
 have E:0<=h-32/\0<=32-h:=by clear*-j;omega
 have y:¬0<g:=by clear*-F j;omega
 suffices b:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[sS.value,uvo,if_neg y]
  linarith only[b]
 by_contra! z
 have K:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear*-z;omega
 exact Hc 19 (_B 6 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 4 (_L v) (_B 5 (_L h) (_L k)))) (_B 9 (_B 7 (_L fund) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L c) (_L i)) (_B 12 (_L g) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wu) (_B 2 (_L (jQ (_p (_s oJ (_n 2))) (jQ (_p (_g oJ)) (jQ (_p (_s oA (_n 2))) (_p (_g oA)))))) (_L Wv))) (_B 5 (_B 4 (_L (_p (_s oD (_n 32)))) (_L (_p (_s (_n 32) oD)))) (_B 6 (_L (_p sZ)) (_L (_p (_g sZ)))))) (_B 10 (_B 8 (_L Ww) (_B 9 (_L (_p pR)) (_L Wq))) (_B 12 (_B 11 (_L Wd) (_L (_p pI))) (_B 13 (_L (_p (_a qE oD))) (_L Wc))))) (_B 21 (_B 17 (_B 15 (_L Wi) (_B 16 (_L Wj) (_L (_p rM)))) (_B 19 (_B 18 (_L (_p (_s (_a oJ pI) oA))) (_L Wx)) (_B 20 (_L We) (_L (jQ (_p oA) (_p (_a oW oA))))))) (_B 25 (_B 23 (_B 22 (_L (_p oI)) (_L Wf)) (_B 24 (_L (_p oJ)) (_L (_p (_a oW pI))))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 12 (-1) (_V 4 0x117010d010f0219) (_J 20 (_J 7 (_V 13 0xc0828802e50a5811642980a1e0a3418742830a230a1ee84c342029406040a18101828cb4102d150509) (_J 7 (_J 2 (_V 14 Wh) (_J 2 (_V 3 0x20301070102) (_J 2 (_J 0 (_J 1 (_V 13 Wa) (_J 1 (_V 14 Wb) (_J 1 (_V 14 (iY Wh 47 0x110da11bb0057704e73901cacc2208904610299912bc85676b334d8113)) (_V 14 (iY (sD Wb 14 192 0x25) 0 0xf21d0e201a540db89484109))))) (_V 13 (iY (sD Wa 14 124 0x3950049b9b0213ae91) 0 0x3c3780c989484109))) (_J 0 (_J 1 (_V 13 (iY Wa 50 0x525e10be703dc21dee916d250b2f322ba87)) (_J 1 (_V 14 (iY Wb 80 0x5070321770877ba45b4942cb0080083d320ba87)) (_J 1 (_V 14 (iY Wh 47 0x110da11bb005770f493ee324dcce16681ec85d387745c1786a46438113)) (_V 14 (iY Wb 69 0x13414c446c01408155e0a175c440fcaa82f2113c143c45afb1e48aae3))))) (_V 13 (sD Wa 14 0 0x525e108720395986ec82c3b40b2f322ba873c3780c989484109)))))) (_J 18 (_J 0 (_V 13 WD) (_C 12 0 (_V 4 0x10d0100010f021c) (_V 13 (iY (iY (iY WD 184 0x13) 79 0x1a7) 16 0x5)))) (_J 18 (_V 3 0x10301120107) (_V 3 0x1030112011a))))) (_J 7 (_V 13 0x268209058081828d01390a0c081c28701e60a4c081c29401340a1b383090400b6428b090a0109) (_J 7 (_J 2 (_V 14 Wh) (_J 2 (_V 3 0x20301070102) (_J 2 (_J 1 (_J 0 (_V 13 Wa) (_V 13 (iY (sD Wa 14 124 0x395004800e4001000b) 0 0x3c3780c989484109))) (_J 1 (_J 0 (_V 14 Wb) (_Z 0 1)) (_J 1 (_J 0 (_V 14 (iY Wh 47 0x110da11bb0057704e73901cacc2208904610299912bc85676b334d8113)) (_Z 26 1)) (_J 0 (_V 14 (iY (sD Wb 14 192 0x25) 0 0xf21d0e201a540db89484109)) (_V 13 (iY (sD Wa 14 124 0x3950049b9b0213ae91) 0 0x3c3780c989484109)))))) (_J 1 (_J 0 (_V 13 (iY Wa 50 0x525e10be703dc21dee916d250b2f322ba87)) (_V 13 (sD Wa 14 0 0x525e108720394213ae906d2e0b2f322ba873c3780c989484109))) (_J 1 (_J 0 (_V 14 (iY Wb 80 0x5070321770877ba45b4942cb0080083d320ba87)) (_Z 0 1)) (_J 1 (_J 0 (_V 14 (iY Wh 47 0x110da11bb005770f493ee324dcce16681ec85d387745c1786a46438113)) (_Z 26 1)) (_J 0 (_V 14 (iY Wb 69 0x13414c446c01408155e0a175c440fcaa82f2113c143c45afb1e48aae3)) (_V 13 (sD Wa 14 0 0x525e108720395986ec82c3b40b2f322ba873c3780c989484109))))))))) (_J 18 (_J 0 (_V 11 0x26820045f384809d828001340a18081828e241002760a2c245410302990109) (_C 12 0 (_V 4 0x10d0100010f021c) (_V 11 0x26823384809d8293010001340a18081828e241004ec0a2c2454103029c0109))) (_J 18 (_V 3 0x10301120107) (_V 3 0x1030112011a))))))) 25 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F.1 F.2) G (_2 H K) (_2 L M) (_2 N O) P.1 (_2 P.2 Q) (_2 S U) (_2 V W) (_2 d f) (_2 l o) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma ldb(C:HR i v k r e w g a c x D h)(E:agv i v k r e w g a c x D h)
 (A:h=32)(T:0<=fund)(F:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-32/\0<=32-h:=by clear*-A;omega
 have J:0<g:=by clear*-B A;omega
 suffices I:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[sS.value,uvo,if_pos J]
  linarith only[I]
 by_contra! R
 have S:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear*-R;omega
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private lemma ldc(l:HR i v k r e w g a c x D h)(m:afS i v k r e w g a c x D h)
 (f:h=32)(T:0<=fund)(O:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain⟨L,p,P,q,G,W,s,Q,n,j,E,t,b⟩:=l
 obtain⟨d,U,S,N,A,u,y,z,Ua,Ub,Uc,o,M,K,C,Ud,Ue,H⟩:=m
 have B:0<=h-32/\0<=32-h:=by clear*-f;omega
 have J:0<g:=by clear*-d f;omega
 suffices I:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[sS.value,uvo,if_pos J]
  linarith only[I]
 by_contra! R
 have F:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear*-R;omega
 exact Hc 19 (_B 7 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L v) (_L h)) (_B 6 (_L k) (_L fund)))) (_B 10 (_B 8 (_L x) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L i) (_L g)) (_B 13 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wy) (_B 2 (_L (_p (_s oD (_n 32)))) (_L (_p (_s (_n 32) oD))))) (_B 4 (_L (jQ (_p (_g lT)) (_p (_s oJ (_n 2))))) (_B 5 (_L (_p rM)) (_L Wq)))) (_B 9 (_B 7 (_L Wc) (_B 8 (_L Wz) (_L (jQ (_p (_s qE sZ)) (_p (_s (_a oJ pI) oD)))))) (_B 11 (_B 10 (_L (_p pI)) (_L (_p (_a (_a (_s qE sZ) oJ) pI)))) (_B 12 (_L Wl) (_L Wd))))) (_B 20 (_B 16 (_B 14 (_L We) (_B 15 (_L Wf) (_L Ws))) (_B 18 (_B 17 (_L (_p oI)) (_L (_p (_s oH lT)))) (_B 19 (_L (_p oJ)) (_L Wi)))) (_B 23 (_B 21 (_L Wj) (_B 22 (_L Wm) (_L (_p pR)))) (_B 25 (_B 24 (_L (_p tR)) (_L (_p (_a (_s oW oJ) oA)))) (_B 26 (_L (_p (_s (_s oJ oA) oW))) (_L _0)))))) (_C 12 (-1) (_V 4 0x11201060114021a) (_J 7 (_J 0 (_J 8 (_J 3 (_V 12 0x80102760a0f34200428d002682c0818293240402750a242440103029a0105) (_V 11 0x47c0a182004081c283ce0834009a0b02760a44901009d828909100105)) (_V 12 0x240e02060a18050428101390a233828079828d34009a0b2404d209090c0105)) (_J 0 (_V 3 0x40101070100) (_V 12 0x240e01390a480fb028601a00a04d01f382a6800079829124042509090c0105))) (_J 7 (_J 3 (_J 0 (_V 12 0xcd06080102760a0f3828d002682c04e4293240401a80a24244009c829a0105) (_J 0 (_V 12 0x1120401ce0702760a0e6802682c0818293240402760a242440103029a0105) (_V 12 0x240e016d0a48081828601380a04d01c07982839a0a9a0024045909090c0105))) (_J 15 (_J 8 (_J 0 (_V 11 0x2060a182004081c283ce0802760a34d002682c901013b028909100105) (_J 0 (_V 3 0x4010100010f) (_V 12 0x9038081828601a00a0404e4283ce0a01e60a366800d03c9010082c289090c0105))) (_V 12 0x90380b60286710101390a233828045028d9a0b340fd2112404090c0105)) (_V 11 0x2060a181007381c081c28302760a36682e683c901013b028909100105))) (_J 7 (_V 14 0xc0829603ab0a5c07b428e0bc60a18297c28103ab0a1c101828a02720a640bc828d01a80a441560295b4042d0c0505) (_V 12 0x9a16240e02d80a1b680404e4287ce0a01140a37484408302952404090c0105))))) 26 (_6 A (_2 B.1 B.2) C (_2 E F) G (_2 H K) (_2 L M) (_2 N O) P (_2 Q S) (_2 T U) (_2 W b.1) b.2 (_2 d j) (_2 n o.1) (_2 o.2 iX)) (by decide+kernel)
private lemma ldd(d:HR i v k r e w g a c x D h)(f:afZ i v k r e w g a c x D h)
 (b:h=32)(Q:0<=fund)(S:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain⟨H,j,l,m,B,n,o,K,L,O,C,M,p⟩:=d
 obtain⟨P,q,s,T,t,A,u,y,z,Ua,Ub,E,U,V,N⟩:=f
 have F:0<=h-32/\0<=32-h:=by clear*-b;omega
 have J:0<g:=by clear*-P b;omega
 suffices I:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[sS.value,uvo,if_pos J]
  linarith only[I]
 by_contra! R
 have G:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear*-R;omega
 exact Hc 20 (_B 7 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L v) (_L h)) (_B 6 (_L k) (_L fund)))) (_B 10 (_B 8 (_L x) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L i) (_L g)) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L WA) (_B 2 (_L Wc) (_L (_p rM)))) (_B 4 (_L (_p (_a (_s (_s oA (_m 2 sZ)) tR) oJ))) (_B 5 (_L (_p (_s (_s (_a (_m 2 sZ) tR) oJ) oA))) (_L (_p (_s oD (_n 32))))))) (_B 9 (_B 7 (_L (_p (_s (_n 32) oD))) (_B 8 (_L Wq) (_L (_p pI)))) (_B 10 (_L Wf) (_B 11 (_L (_p tR)) (_L (_p (_a qE oD))))))) (_B 18 (_B 15 (_B 13 (_L (jQ (_p (_g lT)) (Bp (_p (_s tR (_n 1))) (_p (_s (_n 1) tR))))) (_B 14 (_L (_p pR)) (_L Wm))) (_B 16 (_L (_p oI)) (_B 17 (_L Wd) (_L Wl)))) (_B 21 (_B 19 (_L (_p (_s (_s (_a (_m 2 oJ) pI) (_m 4 lT)) oA))) (_B 20 (_L WB) (_L (_p lT)))) (_B 22 (_L We) (_B 23 (_L _0) (_L _0)))))) (_J 0 (_V 14 0x4dc0a2b60242d5828110bc0a159c4c0b6429204dc0a0c1200280039c0a44135028bd802d60836100607) (_J 0 (_V 14 0xe7028d04dc0a2b60242d5828103900a159c4c0b6429204dc0a0c1350280e40ed802d60836100607) (_J 0 (_C 1 89 (_V 14 0x2683409d828ad20902060a04177828502760a0c069028003b80a3b382c900b4850243c084c2960107) (_J 12 (_V 14 0x39c29342418482810ca40a1818b828ce7039a0001ce0a4409a828b6c02067b0a206c3c12502960307) (_V 14 0x3020a34081c2890a1e0a053014185428c06150a0c10c8295040e0a00189828e04060a2ed00829ac2882d0f0507))) (_V 14 0x2400a34107028a0af60a0413b0285971303b10a48107028301b00a00057029104d40a2f6008065828836100607)))) 22 (_6 A (_2 B C) E.1 (_2 E.2 F.1) F.2 (_2 G H) K (_2 L M) N (_2 O P) Q (_2 S T) U (_2 V j) l (_2 iX iX)) (by decide+kernel)
lemma hJv(height:h=32):uvo.afT 9 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D l m j b
 rcases l with ⟨f,d|d|d|d⟩
 ·exact lda f d height j b
 ·exact ldb f d height j b
 ·exact ldc f d height j b
 ·exact ldd f d height j b
