import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
open ProximityPrize.SubmissionBinaryLower.ar2
namespace m3F
abbrev Wa:_F:=(_p (_s (_s (_n 1) oH) lT))
abbrev Wb:_F:=(_p (_a (_s (_s (_m 2 oD) oJ) (_m 4 lT)) (_m 3 oH)))
abbrev Wc:_F:=(_p (_s pI (_m 4 oI)))
abbrev Wd:_F:=(_p (_a (_s qE pI) (_m 4 oI)))
abbrev We:_F:=(_p (_s (_s oA pR) (_m 2 rX)))
abbrev Wf:_F:=(_p (_s (_a (_m 2 rX) pR) oA))
abbrev Wg:_F:=(jJ (_s (_s (_s (_m 8 oD) (_m 4 oJ)) (_n 34)) (_m 31 oH)) tR)
abbrev Wn:_F:=(jQ (_p (_g lT)) (Bp (_p (_s oA (_n 2))) (_p (_g oJ))))
abbrev Wo:_F:=(jQ (_p rM) (jQ (_p (_s (_s (_s oA oJ) oD) oI)) (jQ (_p (_s (_a (_s oD oA) oJ) (_m 3 oI))) (_p (_s oW (_m 4 oI))))))
abbrev Wp:_F:=(jQ (_p (_s (_s (_s oA oJ) oD) oI)) (jQ (_p (_s (_a (_s oD oA) oJ) oI)) (Bp (_p (_a (_s oD oA) oJ)) (_p (_s (_s oA oJ) oD)))))
abbrev Wh:_F:=(jQ (_p rM) (jQ (_p (_s (_s (_s oA oJ) oD) oI)) (_p (_s (_a (_s oD oA) oJ) oI))))
abbrev Wi:_F:=(jQ (_p (_s pI (_m 12 oI))) (jQ (_p (_s (_m 4 oI) pI)) (_p (_s qE pI))))
abbrev Wj:_F:=(jQ (_p (_s pI (_m 8 oI))) (jQ (_p (_s rM (_m 6 oI))) (jQ (_p (_a (_a (_s (_s (_m 3 oI) sZ) (_m 2 pI)) oJ) oA)) (_p (_a (_a (_s (_m 6 oI) (_m 2 pI)) oA) oH)))))
abbrev Wk:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 1 oD) (_m 6 oA)) (_m 7 pR)) (_m 4 pI)) (_m 2 oH)) (_m 14 lT)) (_m 3 rM)) (_m 13 pR)) (_m 2 qE)) (_m 1 oW))))
abbrev Wl:_F:=(jQ (_p (_s pI (_m 8 oI))) (jQ (_p rM) (jQ (_p (_s (_a (_s (_m 5 oI) oD) oA) oJ)) (_p (_s (_a (_s oD oA) oJ) (_m 9 oI))))))
abbrev Wm:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 55 oA) (_m 55 pR)) (_m 33 pI)) (_m 55 oH)) (_m 55 lT)) (_m 22 rM)) (_m 55 pR)) (_m 17 qE)) (_m 4 oW)) (_m 1 tR))))
end m3F
open m3F
section ProofsEdge73row10_51
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux8:sS:=⟨1,6,-7,-4,2,-14,3,13,2,1⟩
variable {i v k r e w g a c x D h fund:ℤ}
private lemma lcF(l:HR i v k r e w g a c x D h)(m:afY i v k r e w g a c x D h)
 (f:h=64)(o:0<=fund)(p:8*k-4*w-34-31*i<=fund):0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain⟨N,q,Q,s,L,j,n,b,t,G,M,O,H⟩:=l
 obtain⟨C,V,W,A,u,y,E,B,F,P⟩:=m
 have S:0<=h-64/\0<=64-h:=by clear*-f;omega
 have z:¬0<g:=by clear*-C f;omega
 suffices d:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x by
  simp only[sS.value,ux8,if_neg z]
  linarith only[d]
 by_contra! I
 have K:0<=-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x):=by clear*-I;omega
 exact Hc 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L k) (_L x)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L c))) (_B 11 (_B 10 (_L e) (_L g)) (_B 12 (_L (0:ℤ)) (_L ((r-e)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wn) (_B 2 (_L Wo) (_L (_p pI)))) (_B 4 (_L (_p (_g pI))) (_B 5 (_L (jQ (_p (_s oA (_n 2))) (jQ (_p (_g oA)) (jQ (_p (_s oJ (_n 2))) (_p (_g oJ)))))) (_L Wp)))) (_B 9 (_B 7 (_L (_p qE)) (_B 8 (_L We) (_L Wf))) (_B 11 (_B 10 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 1 oD) (_m 6 oA)) (_m 7 pR)) (_m 4 pI)) (_m 2 oH)) (_m 14 lT)) (_m 3 rM)) (_m 13 (_n 0))) (_m 2 qE)) (_m 1 oW))))) (_L (_p (_s (_n 1) pR)))) (_B 12 (_L (_p oW)) (_L (_p oH)))))) (_B 20 (_B 16 (_B 14 (_L (_p (_a rM oI))) (_B 15 (_L Wh) (_L Wa))) (_B 18 (_B 17 (_L (_p (_s oI (_n 64)))) (_L (_p (_s (_n 64) oI)))) (_B 19 (_L (_p (_s (_a oA oH) oJ))) (_L (jQ (_p oJ) (_p (_a oD oJ))))))) (_B 23 (_B 21 (_L Wb) (_B 22 (_L (_p oA)) (_L (_p (_a oD oH))))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 12 (-1) (_V 4 0x115010a01080217) (_J 5 (_J 19 (_V 12 0xa0609141116230a0f101e05220f271314030f0d050b0509) (_V 12 0x6060114150a09101205260f13130c03090d030b290c0309)) (_J 5 (_J 1 (_V 13 0x206010a0110010503010e0f011204030607010b0f0c0c170109) (_J 1 (_V 3 0x21001050101) (_J 1 (_J 4 (_J 0 (_V 11 0x206070a010106040e0001120403030d010b010c0109) (_C 12 0 (_V 4 0x10a010401080219) (_V 11 0x20601010e0f011804030707030d010b100c0e190109))) (_J 4 (_J 0 (_V 12 0x206010101040e00011204030707030d010b010c0e170109) (_Z 0 4)) (_J 4 (_J 0 (_V 12 0x206020a010101040e00021204030507030d010b0a170109) (_Z 24 4)) (_J 0 (_V 11 0x206010101040e0004030707030d010b020c0e170109) (_C 12 0 (_V 4 0x10a010001080219) (_V 11 0x20601010e0f010404030707030d010b100c0e190109)))))) (_V 12 0x2060615070a0210010501010e0f01120403030d0f0c0109)))) (_J 14 (_J 0 (_V 12 0x6060114020a090e010526000c031307030b030c26170309) (_C 12 0 (_V 4 0x10a01000108021a) (_V 11 0x206030e01050e0f011904030707010b100c0e1a0109))) (_J 14 (_V 3 0x110010e0105) (_V 3 0x110010e0118)))))) 23 (_6 A (_2 B C.1) C.2 (_2 E F) G (_2 H.1 H.2) (_2 K L) (_2 M N) O (_2 P Q) (_2 S.1 S.2) (_2 V W) b (_2 j n) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma lcG(C:HR i v k r e w g a c x D h)(E:agv i v k r e w g a c x D h)
 (A:h=64)(S:0<=fund)(T:8*k-4*w-34-31*i<=fund):0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain⟨F,U,G,V,W,b,H,d,f,K,L,M,j⟩:=C
 obtain⟨B,N,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0<=h-64/\0<=64-h:=by clear*-A;omega
 have J:0<g:=by clear*-B A;omega
 suffices I:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[sS.value,ux8,if_pos J]
  linarith only[I]
 by_contra! R
 have Q:0<=-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear*-R;omega
 linarith only[Q,F,L,M,B,N,G,O,P,H,K]
private lemma lcH(U:HR i v k r e w g a c x D h)(V:afS i v k r e w g a c x D h)
 (S:h=64)(d:0<=fund)(f:8*k-4*w-34-31*i<=fund):0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain⟨W,j,L,l,M,O,m,E,b,T,F,n,o⟩:=U
 obtain⟨P,G,p,Q,A,q,s,t,u,y,z,H,N,Ua,Ub,Uc,Ud,B⟩:=V
 have C:0<=h-64/\0<=64-h:=by clear*-S;omega
 have J:0<g:=by clear*-P S;omega
 suffices I:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[sS.value,ux8,if_pos J]
  linarith only[I]
 by_contra! R
 have K:0<=-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear*-R;omega
 exact Hc 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L k) (_L x)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L c))) (_B 10 (_L e) (_B 11 (_L g) (_L a))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L Wi) (_L Wj)) (_B 3 (_L (_p (_s oI (_n 64)))) (_L (_p (_s (_n 64) oI))))) (_B 6 (_B 5 (_L Wb) (_L (_p oW))) (_B 7 (_L (_p (_s pR lT))) (_B 8 (_L (_p (_a (_s oD oA) oJ))) (_L (_p (_s (_s oA oJ) oD))))))) (_B 14 (_B 11 (_B 10 (_L Wk) (_L Wa)) (_B 12 (_L (_p (_s (_n 1) pR))) (_B 13 (_L (_p (_a (_a (_s rM pI) oA) oH))) (_L (_p oA))))) (_B 16 (_B 15 (_L Wc) (_L Wd)) (_B 17 (_L (_p qE)) (_B 18 (_L (_p oH)) (_L (_p sZ))))))) (_J 1 (_J 0 (_V 12 0x1040a0d0e0b0c02090c0107060a0300060f200603050309) (_J 0 (_V 3 0x40201010100) (_V 12 0x1040a0d0e0b18020301090c0107060a0600200603050309))) (_J 1 (_J 0 (_V 12 0x1040a0d0e0b0c02090c0107060a0300060f200603050309) (_J 0 (_V 12 0x104130d140b0602090101070600060f2606030503110309) (_V 12 0x1040d0d110b12020301060c0107030a0600230603050309))) (_J 1 (_V 12 0x2100212010406020201030c0108040a0606030e01050109) (_V 12 0x6100104040b08020a01090c0107100a1606110e03050309)))) 19 (_6 A B C.1 C.2 E F G (_2 H.1 H.2) K L M (_2 N O) P Q T (_2 W b)) (by decide+kernel)
private lemma lcI(U:HR i v k r e w g a c x D h)(V:afZ i v k r e w g a c x D h)
 (S:h=64)(W:0<=fund)(b:8*k-4*w-34-31*i<=fund):0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain⟨d,f,B,C,j,l,m,M,E,N,F,O,n⟩:=U
 obtain⟨P,G,o,T,p,A,q,s,t,u,y,H,Q,z,Ua⟩:=V
 have K:0<=h-64/\0<=64-h:=by clear*-S;omega
 have J:0<g:=by clear*-P S;omega
 suffices I:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[sS.value,ux8,if_pos J]
  linarith only[I]
 by_contra! R
 have L:0<=-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear*-R;omega
 exact Hc 15 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L k) (_L x)))) (_B 9 (_B 7 (_L h) (_B 8 (_L D) (_L c))) (_B 10 (_L e) (_B 11 (_L g) (_L a))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L Wl) (_L Wa)) (_B 3 (_L (_p pR)) (_L (_p sZ)))) (_B 6 (_B 5 (_L (_p oW)) (_L (_p (_s pR lT)))) (_B 7 (_L (_p (_a (_s (_s oJ (_m 2 pI)) sZ) oA))) (_L (_p (_s (_s (_a (_m 2 pI) sZ) oA) oJ)))))) (_B 12 (_B 10 (_B 9 (_L (_p (_s oI (_n 64)))) (_L (_p (_s (_n 64) oI)))) (_B 11 (_L Wk) (_L Wb))) (_B 14 (_B 13 (_L (_p qE)) (_L (_p (_a rM oI)))) (_B 15 (_L Wc) (_B 16 (_L (_p (_s (_s (_a (_m 2 oA) oH) (_m 4 lT)) oJ))) (_L Wd)))))) (_J 0 (_V 13 0xe03030b10023e080b0f0e06080110000c101405120d0604060a) (_J 0 (_V 13 0xc0c0e03030b100210080b0f0e06080112001405040e0604060a) (_J 0 (_V 13 0xa0c1303080b0602020813060e010b001805120e0f0d0504050a) (_V 13 0x40c05030a020a08080f05060201030002100805090d0304030a)))) 17 (_6 A B C E F G H.1 H.2 K.1 K.2 L M N O P (_2 Q T)) (by decide+kernel)
lemma lbH(height:h=64):ux8.afT 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D l m j b
 rcases l with ⟨f,d|d|d|d⟩
 ·exact lcF f d height j b
 ·exact lcG f d height j b
 ·exact lcH f d height j b
 ·exact lcI f d height j b
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row10_51
section ProofsEdge73row8_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyB:sS:=⟨0,55,-55,-33,55,-55,22,55,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private lemma lc6(f:HR i v k r e w g a c x D h)(j:afY i v k r e w g a c x D h)
 (d:h=32)(W:0<=fund)(O:8*k-4*w-34-31*i<=fund):0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain⟨L,n,S,o,M,l,m,b,p,G,N,P,T⟩:=f
 obtain⟨F,U,V,A,q,s,t,C,B,H⟩:=j
 have E:0<=h-32/\0<=32-h:=by clear*-d;omega
 have y:¬0<g:=by clear*-F d;omega
 suffices u:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund by
  simp only[sS.value,uyB,if_neg y]
  linarith only[u]
 by_contra! z
 have K:0<=-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund):=by clear*-z;omega
 exact Hc 13 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 5 (_B 4 (_L v) (_L k)) (_B 6 (_L x) (_L h)))) (_B 10 (_B 8 (_L D) (_B 9 (_L c) (_L e))) (_B 12 (_B 11 (_L g) (_L (0:ℤ))) (_B 13 (_L ((r-e)/2)) (_L fund))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wn) (_B 2 (_L Wp) (_L Wo))) (_B 4 (_L (_p (_s oI (_n 32)))) (_B 5 (_L (_p (_s (_n 32) oI))) (_L (_p pI))))) (_B 9 (_B 7 (_L (_p (_g pI))) (_B 8 (_L (_p qE)) (_L Wh))) (_B 11 (_B 10 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 55 oA) (_m 55 pR)) (_m 33 pI)) (_m 55 oH)) (_m 55 lT)) (_m 22 rM)) (_m 55 (_n 0))) (_m 17 qE)) (_m 4 oW)) (_m 1 tR))))) (_L (_p oH))) (_B 12 (_L (_p (_s (_n 1) pR))) (_L (_p oW)))))) (_B 20 (_B 16 (_B 14 (_L Wg) (_B 15 (_L (_p (_a rM oI))) (_L Wa))) (_B 18 (_B 17 (_L We) (_L Wf)) (_B 19 (_L (_p (_s (_a oA oH) oJ))) (_L (jQ (_p oJ) (_p (_a oD oJ))))))) (_B 23 (_B 21 (_L (_p tR)) (_B 22 (_L Wb) (_L (_p oA)))) (_B 25 (_B 24 (_L (_p (_a oD oH))) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 12 (-1) (_V 4 0x116010b01110218) (_J 19 (_J 1 (_V 13 0x11070b152117370b210337010b0f42132106160e040c01140109) (_J 1 (_J 2 (_V 14 0x1107040b080308011602370f0c1221063310040c430a6618010d0109) (_J 2 (_V 3 0x20301010102) (_J 2 (_J 0 (_V 14 0x1107040b0203080237000c1221063310160e040c0c0a6618010d0109) (_V 13 0x1107370b02030802370f0c193f002106160e040c4f0a010d0109)) (_J 0 (_V 14 0x1107040b02030801040237000c1221063310160e0c0a6618010d0109) (_V 13 0x1107370b020308010402370f0c193f002106160e4f0a010d0109))))) (_J 8 (_J 0 (_V 10 0x11071608370021063710040c370a01146e180109) (_V 12 0x44073715dc0b58086e196e00a5138406100c370a04140409)) (_J 8 (_V 3 0x10301080101) (_V 3 0x10301080119))))) (_J 1 (_V 13 0x11070415370b21033701270f37132106160e040c330a010d0109) (_J 1 (_J 2 (_V 14 0x1107040b080308011602370f0c1221063310040c430a6618010d0109) (_J 2 (_V 3 0x20301010102) (_J 2 (_J 0 (_V 14 0x1107040b0203080237000c1221063310160e040c0c0a6618010d0109) (_V 13 0x1107370b02030802370f0c193f002106160e040c4f0a010d0109)) (_J 0 (_V 14 0x1107040b02030801040237000c1221063310160e0c0a6618010d0109) (_V 13 0x1107370b020308010402370f0c193f002106160e4f0a010d0109))))) (_J 8 (_J 0 (_V 10 0x11071608370021063710040c370a01146e180109) (_V 10 0x1107370b1608370f37002106040c6e0a01140109)) (_J 8 (_V 3 0x10301080101) (_V 3 0x10301080119))))))) 24 (_6 A (_2 B C) E.1 (_2 E.2 F.1) F.2 (_2 G H) (_2 K L) (_2 M N) O (_2 P S) (_2 T.1 T.2) (_2 U V) W (_2 b l) (_2 m iX) (_2 iX iX)) (by decide+kernel)
private lemma lc7(C:HR i v k r e w g a c x D h)(E:agv i v k r e w g a c x D h)
 (A:h=32)(S:0<=fund)(F:8*k-4*w-34-31*i<=fund):0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain⟨G,T,H,U,V,W,b,K,d,L,M,N,f⟩:=C
 obtain⟨B,j,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0<=h-32/\0<=32-h:=by clear*-A;omega
 have J:0<g:=by clear*-B A;omega
 suffices I:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[sS.value,uyB,if_pos J]
  linarith only[I]
 by_contra! R
 have Q:0<=-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear*-R;omega
 linarith only[Q,F,G,M,N,B,H,O,P,K,L]
private lemma lc8(b:HR i v k r e w g a c x D h)(d:afS i v k r e w g a c x D h)
 (V:h=32)(M:0<=fund)(G:8*k-4*w-34-31*i<=fund):0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain⟨f,m,H,n,Q,S,o,K,j,W,C,p,P⟩:=b
 obtain⟨T,N,q,U,A,s,t,u,y,z,Ua,l,L,Ub,Uc,Ud,Ue,B⟩:=d
 have E:0<=h-32/\0<=32-h:=by clear*-V;omega
 have J:0<g:=by clear*-T V;omega
 suffices I:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[sS.value,uyB,if_pos J]
  linarith only[I]
 by_contra! O
 have F:0<=-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear*-O;omega
 exact Hc 22 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 5 (_B 4 (_L v) (_L k)) (_B 6 (_L x) (_L h)))) (_B 10 (_B 8 (_L D) (_B 9 (_L c) (_L e))) (_B 12 (_B 11 (_L g) (_L a)) (_B 13 (_L ((r-e)/2)) (_L fund))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L Wi) (_B 2 (_L Wj) (_L (_p oW)))) (_B 4 (_L (_p (_s oI (_n 32)))) (_B 5 (_L (_p (_s (_n 32) oI))) (_L Wm)))) (_B 9 (_B 7 (_L Wg) (_B 8 (_L Wa) (_L Wb))) (_B 10 (_L (_p (_a (_a (_s rM pI) oA) oH))) (_B 11 (_L (_p tR)) (_L (_p (_s pR lT))))))) (_B 18 (_B 15 (_B 13 (_L We) (_B 14 (_L Wf) (_L (_p (_s (_n 1) pR))))) (_B 16 (_L (_p oA)) (_B 17 (_L Wc) (_L Wd)))) (_B 21 (_B 19 (_L (_p qE)) (_B 20 (_L (_p oH)) (_L (_p sZ)))) (_B 22 (_L (_p (_a (_s oD oA) oJ))) (_B 23 (_L (_p (_s (_s oA oJ) oD))) (_L _0)))))) (_C 12 (-1) (_V 4 0x10f010e010d0217) (_J 1 (_J 0 (_V 13 0x37023b00c144828901a20a1c058828003eb0a441e6c28b079b0a33b00810283cd829737063b05) (_J 0 (_V 3 0x40301010100) (_V 12 0x408210f1d0e3003060116090a0711001d0b040201060105))) (_J 1 (_J 0 (_V 13 0x37023b00c144828901a20a1c058828003eb0a441e6c28b079b0a33b00810283cd829737063b05) (_J 0 (_V 10 0x160110001111370b370c04023713010a6e170105) (_V 12 0x408270f230e24030601100904071100230b040201060105))) (_J 1 (_V 13 0x4e5c29216d10a502b7c2883f610a0c5b44281195a0a243cd829613e50a1c83d4290049c0a09582b4418049c285) (_V 11 0x3eb0a4b70201448283079b0a041448289093d0a1c32b4290ec02040a37063b05))))) 23 (_6 A (_2 B C) E.1 (_2 E.2 F) G (_2 H K) L (_2 M N) P.1 (_2 P.2 Q) S (_2 T U) W (_2 f j) l.1 (_2 l.2 iX)) (by decide+kernel)
private lemma lc9(d:HR i v k r e w g a c x D h)(f:afZ i v k r e w g a c x D h)
 (U:h=32)(G:0<=fund)(O:8*k-4*w-34-31*i<=fund):0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain⟨V,j,W,P,l,m,n,H,K,L,B,M,o⟩:=d
 obtain⟨N,p,q,b,s,A,t,u,y,z,Ua,C,Q,S,E⟩:=f
 have T:0<=h-32/\0<=32-h:=by clear*-U;omega
 have J:0<g:=by clear*-N U;omega
 suffices I:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[sS.value,uyB,if_pos J]
  linarith only[I]
 by_contra! R
 have F:0<=-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear*-R;omega
 exact Hc 25 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L w) (_L r))) (_B 5 (_B 4 (_L v) (_L k)) (_B 6 (_L x) (_L h)))) (_B 10 (_B 8 (_L D) (_B 9 (_L c) (_L e))) (_B 12 (_B 11 (_L g) (_L a)) (_B 13 (_L (0:ℤ)) (_L fund))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L Wl) (_L (_p oW))) (_B 3 (_L (_p (_a (_s (_s oJ (_m 2 pI)) sZ) oA))) (_B 4 (_L (_p (_s (_s (_a (_m 2 pI) sZ) oA) oJ))) (_L (jQ (_p (_g lT)) (Bp (_p (_s sZ (_n 1))) (_p (_s (_n 1) sZ)))))))) (_B 8 (_B 6 (_L Wm) (_B 7 (_L (_p tR)) (_L Wb))) (_B 9 (_L (_p sZ)) (_B 10 (_L (_p qE)) (_L (_p (_a rM oI))))))) (_B 16 (_B 13 (_B 12 (_L Wc) (_L Wg)) (_B 14 (_L (_p pR)) (_B 15 (_L (_p (_s (_s (_a (_m 2 oA) oH) (_m 4 lT)) oJ))) (_L (_p (_s (_a (_a (_s (_a (_m 4 pI) (_m 4 oA)) (_m 2 pR)) (_m 5 oH)) (_n 2)) (_m 5 oJ))))))) (_B 19 (_B 17 (_L (_p (_s oI (_n 32)))) (_B 18 (_L (_p (_s (_n 32) oI))) (_L (_p oH)))) (_B 20 (_L Wa) (_B 21 (_L Wd) (_L _0)))))) (_J 0 (_V 14 0x95f60a204ba0287203a0a34078f20390101d0a3d159428e95f60a0a12e02806d2c0a52352028a19b00a0406c828604ba0a3019b0285) (_J 0 (_V 14 0x6d2c0a2657d828812e80a1c80e828d5e300a40407428f45650a3a57d82828d480a005e3028b19b00a0406c828604ba0a3019b0285) (_J 0 (_J 4 (_V 12 0x110921080b070b0421021600210b160a0401161201060105) (_V 12 0x11090b07210421020b131600210b160a0401211201060105)) (_V 14 0x32096f082e0d6e10170f380e6f023313280023146e0a1401050c0505)))) 21 (_6 A B C.1 (_2 C.2 E) F (_2 G H) K (_2 L M) N O P (_2 Q S) T.1 (_2 T.2 V) W (_2 b iX)) (by decide+kernel)
lemma lc5(height:h=32):uyB.afT 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D l m j b
 rcases l with ⟨f,d|d|d|d⟩
 ·exact lc6 f d height j b
 ·exact lc7 f d height j b
 ·exact lc8 f d height j b
 ·exact lc9 f d height j b
