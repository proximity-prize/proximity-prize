import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
open ProximityPrize.SubmissionBinaryLower.ar2
namespace m3Q
abbrev Wa:_F:=(_p (_s oW (_n 16)))
abbrev Wb:_F:=(_p (_s (_n 16) oW))
abbrev Wc:_F:=(_p (_s (_s oA qE) (_m 2 pI)))
abbrev Wd:_F:=(_p (_s (_a (_m 2 pI) qE) oA))
abbrev We:_F:=(_p (_s (_n 1) qE))
abbrev Wf:_F:=(_p (_s (_s (_n 1) oH) oJ))
abbrev Wg:_F:=(_p (_a (_s (_s (_m 2 oD) lT) (_m 4 oJ)) (_m 3 oH)))
abbrev Wh:_F:=(_p (_a (_s sZ pR) (_m 4 oW)))
abbrev Wi:_F:=(_p (_s pR (_m 4 oW)))
abbrev Wj:_F:=(jJ (_s (_s (_s (_m 8 oD) (_m 4 lT)) (_n 34)) (_m 31 oH)) tR)
abbrev Wk:_F:=(jQ (_p (_s (_s (_s oA lT) oD) oW)) (jQ (_p (_s (_a (_s oD oA) lT) oW)) (Bp (_p (_a (_s oD oA) lT)) (_p (_s (_s oA lT) oD)))))
abbrev Wl:_F:=(jQ (_p oI) (jQ (_p (_s (_s (_s oA lT) oD) oW)) (jQ (_p (_s (_a (_s oD oA) lT) (_m 3 oW))) (_p (_s rM (_m 4 oW))))))
abbrev Wm:_F:=(jQ (_p oI) (jQ (_p (_s (_s (_s oA lT) oD) oW)) (_p (_s (_a (_s oD oA) lT) oW))))
abbrev Wn:_F:=(jQ (_p (_g oJ)) (Bp (_p (_s oA (_n 2))) (_p (_g lT))))
abbrev Wo:_F:=(jQ (_p (_s pR (_m 12 oW))) (jQ (_p (_s (_m 4 oW) pR)) (_p (_s sZ pR))))
abbrev Wp:_F:=(jQ (_p (_s pR (_m 8 oW))) (jQ (_p (_s oI (_m 6 oW))) (jQ (_p (_a (_a (_s (_s (_m 3 oW) rX) (_m 2 pR)) lT) oA)) (_p (_a (_a (_s (_m 6 oW) (_m 2 pR)) oA) oH)))))
abbrev Wq:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 oA) (_m 45 qE)) (_m 27 pR)) (_m 39 oH)) (_m 55 oJ)) (_m 18 oI)) (_m 38 qE)) (_m 14 sZ)) (_m 4 rM)) (_m 1 tR))))
abbrev Wr:_F:=(jQ (_p (_s pR (_m 8 oW))) (jQ (_p oI) (jQ (_p (_s (_a (_s (_m 5 oW) oD) oA) lT)) (_p (_s (_a (_s oD oA) lT) (_m 9 oW))))))
abbrev Ws:_F:=(jQ (_p (_g oJ)) (Bp (_p (_s rX (_n 1))) (_p (_s (_n 1) rX))))
abbrev Wt:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 3 oD) (_m 16 oA)) (_m 19 qE)) (_m 11 pR)) (_m 25 oH)) (_m 38 oJ)) (_m 8 oI)) (_m 7 qE)) (_m 5 sZ)) (_m 2 rM))))
end m3Q
open m3Q
section ProofsEdge73row6_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvn:sS:=⟨0,45,-45,-27,39,-55,18,38,14,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private lemma lc1(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (d:h=16)(W:0<=fund)(S:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain⟨L,o,N,p,M,m,n,f,q,H,O,U,F⟩:=j
 obtain⟨G,V,b,P,s,t,u,B,A,C⟩:=l
 have E:0<=h-16/\0<=16-h:=by clear*-d;omega
 have z:¬0<g:=by clear*-G d;omega
 suffices y:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund by
  simp only[sS.value,uvn,if_neg z]
  linarith only[y]
 by_contra! I
 have K:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund):=by clear*-I;omega
 exact Hc 15 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L D)))) (_B 10 (_B 8 (_L x) (_B 9 (_L e) (_L g))) (_B 12 (_B 11 (_L ((r-e)/2)) (_L c)) (_B 13 (_L (0:ℤ)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wk) (_B 2 (_L Wl) (_L Wm))) (_B 5 (_B 4 (_L Wa) (_L Wb)) (_B 6 (_L Wc) (_L Wd)))) (_B 10 (_B 8 (_L (_p pR)) (_B 9 (_L (_p (_g pR))) (_L (_p sZ)))) (_B 12 (_B 11 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 oA) (_m 45 qE)) (_m 27 pR)) (_m 39 oH)) (_m 55 oJ)) (_m 18 oI)) (_m 38 (_n 0))) (_m 14 sZ)) (_m 4 rM)) (_m 1 tR))))) (_L (_p oH))) (_B 13 (_L We) (_L Wf))))) (_B 21 (_B 17 (_B 15 (_L (_p rM)) (_B 16 (_L Wn) (_L Wj))) (_B 19 (_B 18 (_L (_p (_a oI oW))) (_L (_p (_s (_a oA oH) lT)))) (_B 20 (_L (_p tR)) (_L (jQ (_p lT) (_p (_a oD lT))))))) (_B 24 (_B 22 (_L Wg) (_B 23 (_L (_p oA)) (_L (_p (_a oD oH))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 10 (-1) (_V 4 0x116010c01060218) (_J 20 (_J 0 (_V 13 0x11824c455fc5f84321c0f84013c34044829487085a11140e0513050a) (_J 0 (_J 1 (_V 14 0xe09040c080308001201370d0c121b082905040e330b52180110010a) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 14 0xe09040c06030801370d0c121b0829051211040e330b52180110010a) (_V 14 0xe09040c060308000401370d0c121b0829051211330b52180110010a)))) (_J 2 (_J 15 (_V 10 0xe091202370f1b082d05040e270b01135a18010a) (_C 10 0 (_V 4 0x10c010f0106021b) (_V 10 0xe091202370d1b082d05040e5e0b01135a1b010a))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))) (_J 0 (_V 13 0xe0904152d0c1b032d00270d2d141b081211040e230b0110010a) (_J 0 (_J 1 (_V 14 0xe09040c080308001201370d0c121b082905040e330b52180110010a) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 14 0xe09040c06030801370d0c121b0829051211040e330b52180110010a) (_V 14 0xe09040c060308000401370d0c121b0829051211330b52180110010a)))) (_J 2 (_J 15 (_V 10 0xe091202370f1b082d05040e270b01135a18010a) (_C 10 0 (_V 4 0x10c010f0106021b) (_V 10 0xe091202370d1b082d05040e5e0b01135a1b010a))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))))) 24 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F.1 F.2) G.1 (_2 G.2 H) (_2 K L) (_2 M N) O (_2 P S) (_2 U V) (_2 W b) f (_2 m n) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma lc2(C:HR i v k r e w g a c x D h)(E:agv i v k r e w g a c x D h)
 (A:h=16)(T:0<=fund)(F:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-16/\0<=16-h:=by clear*-A;omega
 have J:0<g:=by clear*-B A;omega
 suffices I:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[sS.value,uvn,if_pos J]
  linarith only[I]
 by_contra! R
 have S:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear*-R;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private lemma lc3(f:HR i v k r e w g a c x D h)(j:afS i v k r e w g a c x D h)
 (b:h=16)(H:0<=fund)(O:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain⟨P,n,L,o,C,Q,p,S,l,d,E,q,T⟩:=f
 obtain⟨W,U,s,V,A,t,u,y,z,Ua,Ub,m,K,Uc,M,Ud,Ue,B⟩:=j
 have G:0<=h-16/\0<=16-h:=by clear*-b;omega
 have J:0<g:=by clear*-W b;omega
 suffices I:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[sS.value,uvn,if_pos J]
  linarith only[I]
 by_contra! N
 have F:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear*-N;omega
 exact Hc 21 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L D)))) (_B 10 (_B 8 (_L x) (_B 9 (_L e) (_L g))) (_B 12 (_B 11 (_L ((r-e)/2)) (_L c)) (_B 13 (_L a) (_L fund))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L Wo) (_B 2 (_L Wp) (_L We))) (_B 4 (_L (_p rM)) (_B 5 (_L Wq) (_L Wa)))) (_B 9 (_B 7 (_L Wb) (_B 8 (_L (_p tR)) (_L (_p (_a (_a (_s oI pR) oA) oH))))) (_B 10 (_L Wf) (_B 11 (_L (jQ (_p (_g oJ)) (_p (_s oA (_n 2))))) (_L Wj))))) (_B 18 (_B 15 (_B 13 (_L (_p oH)) (_B 14 (_L (_p oA)) (_L Wg))) (_B 16 (_L Wc) (_B 17 (_L Wd) (_L (_p (_s qE oJ)))))) (_B 21 (_B 19 (_L Wh) (_B 20 (_L Wi) (_L (_p sZ)))) (_B 23 (_B 22 (_L (_p rX)) (_L (_p (_a (_s oD oA) lT)))) (_B 24 (_L (_p (_s (_s oA lT) oD))) (_L _0)))))) (_C 10 (-1) (_V 4 0x10d010201100218) (_J 1 (_J 0 (_V 12 0x23020405120805000e1237111b0f0403150c010736180104) (_J 0 (_V 3 0x40501010100) (_V 12 0x40e1b0d180228050501120816090e0011110403010b0104))) (_J 1 (_J 0 (_V 12 0x23020405120805000e1237111b0f0403150c010736180104) (_J 0 (_J 10 (_V 11 0x260d1201370a0d000e12070f0403270c01070e180104) (_V 10 0x70212012d0a37090d000e1204035e0c01070104)) (_V 12 0x40e200d1d021e0505010d0811090e0016110403010b0104))) (_J 1 (_V 14 0x10220a504aac29509350a38204428233db0a144aac28114be0a2031c82971a8d0a246bdc293049c0a0da01efc2c049c284) (_V 12 0xce8294c40e019d0a08109828506390a041098288099d0a24297c293ec030a07310b3b04))))) 24 (_6 A (_2 B C) E (_2 F G.1) G.2 (_2 H K) L (_2 M O) P (_2 Q S) T.1 (_2 T.2 U) V (_2 W d) (_2 l m.1) (_2 m.2 iX)) (by decide+kernel)
private lemma lc4(l:HR i v k r e w g a c x D h)(m:afZ i v k r e w g a c x D h)
 (f:h=16)(H:0<=fund)(Q:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain⟨S,n,T,o,O,q,s,C,E,P,F,K,j⟩:=l
 obtain⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0<=h-16/\0<=16-h:=by clear*-f;omega
 have d:0<g:=by clear*-L f;omega
 suffices b:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[sS.value,uvn,if_pos d]
  linarith only[b]
 by_contra! I
 have G:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear*-I;omega
 exact Hc 22 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L D)))) (_B 10 (_B 8 (_L x) (_B 9 (_L e) (_L g))) (_B 12 (_B 11 (_L ((r-e)/2)) (_L c)) (_B 13 (_L a) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L Wr) (_B 2 (_L (_p (_a (_s (_s lT (_m 2 pR)) rX) oA))) (_L (_p (_s (_s (_a (_m 2 pR) rX) oA) lT))))) (_B 5 (_B 4 (_L Wg) (_L (_p rX))) (_B 6 (_L (_p rM)) (_L Wq)))) (_B 10 (_B 8 (_L (_p tR)) (_B 9 (_L (_p (_a oI oW))) (_L Wi))) (_B 12 (_B 11 (_L Ws) (_L Wa)) (_B 13 (_L Wb) (_L We))))) (_B 21 (_B 17 (_B 15 (_L (_p sZ)) (_B 16 (_L Wj) (_L (_p oH)))) (_B 19 (_B 18 (_L Wf) (_L Wh)) (_B 20 (_L (_p (_s (_s (_a (_m 2 oA) oH) (_m 4 oJ)) lT))) (_L (_p (_s (_a (_a (_s (_a (_m 4 pR) (_m 4 oA)) (_m 2 qE)) (_m 5 oH)) (_n 2)) (_m 5 lT))))))) (_B 25 (_B 23 (_B 22 (_L Wc) (_L Wd)) (_B 24 (_L (_p oJ)) (_L (_p qE)))) (_B 27 (_B 26 (_L (_p (_s qE oJ))) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 0 (_V 14 0x24ca0a1011602830a4e0a3612e028b02570a50645c29324ca0a0491902801df80a489a2028808900a14043828701160a3c0890286) (_J 0 (_V 14 0x1df80a38932828404580a0c293828d19b00a2c095c29419170a4c932828126880a0019b028908900a14043828701160a3c0890286) (_J 0 (_C 8 0 (_V 13 0xe0e1b0409031b01120013191b09120804050c1001071a1a0106) (_C 10 21 (_V 11 0x3040103050d0e0b0301031102000609051607170a1b) (_J 10 (_V 15 0x9c10340c08f828c01160a289c046801504b3455b02060170c40181c066829ba31a0606) (_V 13 0xe0e0903070d1b0a1b01131112001b09120804051f1001070106)))) (_V 14 0x17c3804642841f18015e0a2d1051e44c046428101550a45e001cc4804382883c050f0f0f06)))) 26 (_6 A (_2 B.1 B.2) (_2 C E) (_2 F G) H (_2 K L) (_2 M N.1) (_2 N.2 O) P (_2 Q S) (_2 T U) (_2 V W) (_2 j.1 j.2) (_2 n o) (_2 p iX) (_2 iX iX)) (by decide+kernel)
lemma hJu(height:h=16):uvn.afT 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D l m j b
 rcases l with ⟨f,d|d|d|d⟩
 ·exact lc1 f d height j b
 ·exact lc2 f d height j b
 ·exact lc3 f d height j b
 ·exact lc4 f d height j b
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_94
section ProofsEdge73row6_40
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def utb:sS:=⟨3,16,-19,-11,25,-38,8,7,5,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private lemma lcX(j:HR i v k r e w g a c x D h)(l:afY i v k r e w g a c x D h)
 (f:h=16)(o:0<=fund)(p:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain⟨O,q,P,s,G,m,n,V,t,H,N,S,C⟩:=j
 obtain⟨E,W,T,B,u,y,z,F,A,K⟩:=l
 have L:0<=h-16/\0<=16-h:=by clear*-f;omega
 have d:¬0<g:=by clear*-E f;omega
 suffices b:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x by
  simp only[sS.value,utb,if_neg d]
  linarith only[b]
 by_contra! I
 have M:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x):=by clear*-I;omega
 exact Hc 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L D) (_B 8 (_L x) (_L e))) (_B 10 (_L g) (_B 11 (_L ((r-e)/2)) (_L c))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wk) (_B 2 (_L Wn) (_L Wc))) (_B 4 (_L Wd) (_B 5 (_L (_p pR)) (_L (_p (_g pR)))))) (_B 9 (_B 7 (_L Wl) (_B 8 (_L We) (_L (_p sZ)))) (_B 11 (_B 10 (_L Wm) (_L Wa)) (_B 12 (_L Wb) (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 3 oD) (_m 16 oA)) (_m 19 qE)) (_m 11 pR)) (_m 25 oH)) (_m 38 oJ)) (_m 8 oI)) (_m 7 (_n 0))) (_m 5 sZ)) (_m 2 rM))))))))) (_B 20 (_B 16 (_B 14 (_L (_p rM)) (_B 15 (_L (_p oH)) (_L Wf))) (_B 18 (_B 17 (_L (_p (_a oI oW))) (_L (jQ (_p lT) (_p (_a oD lT))))) (_B 19 (_L Wg) (_L (_p (_s (_a oA oH) lT)))))) (_B 23 (_B 21 (_L (_p oA)) (_B 22 (_L (_p (_a oD oH))) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 10 (-1) (_V 4 0x114010701030216) (_J 0 (_J 17 (_V 12 0x19082c1207155f07280a50000e0f7c11370528100a0d050c) (_V 12 0x50801121307080a1000220f11110b050810020d380e010c)) (_J 0 (_J 6 (_V 13 0x5080307030a03000806260f03130b051002020d3c0e2016010c) (_J 6 (_V 3 0x20a01000106) (_J 6 (_J 1 (_V 13 0x5080307010a0306260103130b0510020810020d160e2016010c) (_C 10 0 (_V 4 0x107010101030218) (_V 12 0x508010a0306260f03170b0513020810020d3f0e2618010c))) (_V 13 0x5080307030a03000206260f03130b05100208103c0e2016010c)))) (_J 9 (_C 3 0 (_J 1 (_V 11 0x5080809030026010b051302020d190e03182616010c) (_C 10 0 (_V 4 0x10701010103021a) (_V 11 0x50808090300260f0b051302020d3f0e261a0318010c))) (_V 12 0x5080912120708090f17020f0b050102020d18180216010c)) (_J 9 (_V 3 0x10a01090100) (_V 3 0x10a01090117)))))) 22 (_6 A (_2 B C.1) C.2 (_2 E.1 E.2) F (_2 G H) (_2 K L.1) (_2 L.2 M) N (_2 O P) (_2 S T) (_2 V W) m (_2 n iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma lcY(C:HR i v k r e w g a c x D h)(E:agv i v k r e w g a c x D h)
 (A:h=16)(S:0<=fund)(T:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain⟨F,U,G,V,H,W,K,b,d,L,M,N,f⟩:=C
 obtain⟨B,j,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0<=h-16/\0<=16-h:=by clear*-A;omega
 have J:0<g:=by clear*-B A;omega
 suffices I:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[sS.value,utb,if_pos J]
  linarith only[I]
 by_contra! R
 have Q:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear*-R;omega
 linarith only[Q,F,M,N,B,G,O,P,H,K,L]
private lemma lcZ(f:HR i v k r e w g a c x D h)(j:afS i v k r e w g a c x D h)
 (b:h=16)(l:0<=fund)(m:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain⟨E,n,N,o,L,W,p,F,d,U,G,q,V⟩:=f
 obtain⟨P,Q,s,S,B,t,u,y,z,Ua,Ub,H,O,M,Uc,Ud,Ue,A⟩:=j
 have C:0<=h-16/\0<=16-h:=by clear*-b;omega
 have J:0<g:=by clear*-P b;omega
 suffices I:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[sS.value,utb,if_pos J]
  linarith only[I]
 by_contra! R
 have K:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear*-R;omega
 exact Hc 15 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L D) (_B 8 (_L x) (_L e))) (_B 11 (_B 10 (_L g) (_L ((r-e)/2))) (_B 12 (_L c) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L Wp) (_L Wo)) (_B 3 (_L Wa) (_B 4 (_L Wb) (_L (_p oH))))) (_B 8 (_B 6 (_L Wg) (_B 7 (_L (_p rM)) (_L (_p (_a (_s oD oA) lT))))) (_B 9 (_L (_p (_s (_s oA lT) oD))) (_B 10 (_L Wt) (_L We))))) (_B 17 (_B 14 (_B 12 (_L (jQ (_p (_s oI pR)) (_p (_s (_a oA oH) oW)))) (_B 13 (_L Wf) (_L (_p (_a (_a (_s oI pR) oA) oH))))) (_B 15 (_L Wi) (_B 16 (_L (_p (_s qE oJ))) (_L Wh)))) (_B 20 (_B 18 (_L (_p sZ)) (_B 19 (_L Wc) (_L Wd))) (_B 21 (_L (_p oA)) (_B 22 (_L (_p rX)) (_L _0)))))) (_C 10 (-1) (_V 4 0x114010a01130216) (_J 11 (_J 0 (_J 1 (_V 13 0x1050402080b01071d0c02010510050f11120206330422160109) (_J 1 (_V 3 0x40201000101) (_V 12 0x10509142e0a10020200080d01070501220f02060e040109))) (_J 0 (_J 1 (_V 13 0x1050402080b01071d0c02010510050f11120206330422160109) (_J 1 (_V 13 0x1051d0a04020800010706010510220f11120206160422160109) (_V 12 0x1050b142e0a0c020200060d01070501220f020610040109))) (_J 0 (_V 13 0x1911331516053c0ac3023300280b1d08660c570e0a06a1040509) (_V 12 0x51101050c0a16021100080b0107220c1f0e020627040109)))) (_J 0 (_V 12 0x1050c0a05020200090b080d0107220c0510020627040109) (_J 0 (_V 12 0x1050c0a030202000b0b060d0107220c0510020627040109) (_J 0 (_V 13 0x19111b150e053c0a4b021b00280d0d08860c270e0a06b1040509) (_V 12 0x51101050c0a06020900080d0107220c0f0e020627040109)))))) 22 (_6 A B C.1 (_2 C.2 E) F (_2 G H.1) H.2 (_2 K L) M (_2 N O) P (_2 Q S) U (_2 V.1 V.2) W (_2 d iX)) (by decide+kernel)
private lemma lc0(m:HR i v k r e w g a c x D h)(n:afZ i v k r e w g a c x D h)
 (f:h=16)(o:0<=fund)(p:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain⟨K,q,L,s,C,t,u,O,T,P,E,M,j⟩:=m
 obtain⟨Q,l,U,S,y,A,z,Ua,Ub,Uc,N,B,V,Ud,F⟩:=n
 have G:0<=h-16/\0<=16-h:=by clear*-f;omega
 have d:0<g:=by clear*-Q f;omega
 suffices b:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[sS.value,utb,if_pos d]
  linarith only[b]
 by_contra! I
 have H:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear*-I;omega
 exact Hc 15 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L D) (_B 8 (_L x) (_L e))) (_B 11 (_B 10 (_L g) (_L ((r-e)/2))) (_B 12 (_L c) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L Wr) (_B 2 (_L (_p (_a (_s (_s lT (_m 2 pR)) rX) oA))) (_L (_p (_s (_s (_a (_m 2 pR) rX) oA) lT))))) (_B 4 (_L We) (_B 5 (_L (_p rM)) (_L Ws)))) (_B 9 (_B 7 (_L Wa) (_B 8 (_L Wb) (_L Wt))) (_B 11 (_B 10 (_L (_p oH)) (_L Wf)) (_B 12 (_L (_p (_a oI oW))) (_L (jQ (_p (_s pR (_m 8 oW))) (jQ (_p oI) (jQ (_p (_s (_a (_s oW oD) oA) lT)) (_p (_s (_a (_s oD oA) lT) (_m 5 oW))))))))))) (_B 20 (_B 16 (_B 14 (_L Wg) (_B 15 (_L (_p sZ)) (_L Wi))) (_B 18 (_B 17 (_L Wh) (_L (_p rX))) (_B 19 (_L (jQ (_p (_s pR (_m 8 oW))) (_p (_s (_m 4 oW) pR)))) (_L (_p (_s (_s (_a (_m 2 oA) oH) (_m 4 oJ)) lT)))))) (_B 23 (_B 21 (_L Wc) (_B 22 (_L Wd) (_L (_p (_s qE oJ))))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_J 0 (_V 13 0x2611090d480398061d1326014c0a28001e10300b0c04aa090608) (_J 0 (_V 13 0x1e0e2611090d940328061d13260130004c160a0f0c045e090608) (_J 0 (_C 2 44 (_V 13 0x50e1811090d0c0341061801020a0f00250f080b020417170108) (_J 5 (_V 13 0x311020d0c0321071e05030101000510080b020413090c170108) (_C 4 42 (_V 13 0xa0e120d18033d0619051901040a07001c0f100b040417190208) (_J 12 (_V 13 0x5834f00c048c28633053301480c660a1d001910280b0a04a1090508) (_J 12 (_V 12 0xa0e030d18030b0508130b01100c200a0404410905170208) (_J 12 (_V 13 0x50e0c03040608050801080c260a050f080b02043f090b190108) (_C 10 22 (_V 9 0x2030306010501010100020f0215041a0119) (_J 18 (_V 13 0x5834f00c048c28633053301660a1d0019104812280b0a04a1090508) (_V 14 0x3d0703180302030c1c0a05100c120a161614080b020435092c1a0108))))))))) (_V 13 0x80e0d1124031d0616130d011a0a09000710180b06044f090308)))) 23 (_6 A (_2 B.1 B.2) C (_2 E F) G.1 (_2 G.2 H) (_2 K L) (_2 M N) O (_2 P Q) (_2 S T) (_2 U V) j.1 (_2 j.2 l) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma fqI(height:h=16):utb.afT 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D l m j b
 rcases l with ⟨f,d|d|d|d⟩
 ·exact lcX f d height j b
 ·exact lcY f d height j b
 ·exact lcZ f d height j b
 ·exact lc0 f d height j b
