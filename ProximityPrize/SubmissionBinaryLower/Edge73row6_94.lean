import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8:Prop}(x1:a1)(x2:a2)(x3:a3)(x4:a4)(x5:a5)(x6:a6)(x7:a7)(x8:a8)(y1:b1)(y2:b2)(y3:b3)(y4:b4)(y5:b5)(y6:b6)(y7:b7)(y8:b8):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 y1 y2 y3 y4 y5 y6 y7 y8)
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq519_0:_F:=(_p (_s _v5 (_n 16)))
private abbrev _cq519_1:_F:=(_p (_s (_n 16) _v5))
private abbrev _cq519_2:_F:=(_p (_s (_s _v2 _v8) (_m 2 _v10)))
private abbrev _cq519_3:_F:=(_p (_s (_a (_m 2 _v10) _v8) _v2))
private abbrev _cq519_4:_F:=(_p (_s (_n 1) _v8))
private abbrev _cq519_5:_F:=(_p (_s (_s (_n 1) _v0) _v1))
private abbrev _cq519_6:_F:=(_p (_a (_s (_s (_m 2 _v4) _v3) (_m 4 _v1)) (_m 3 _v0)))
private abbrev _cq519_7:_F:=(_p (_a (_s _v11 _v9) (_m 4 _v5)))
private abbrev _cq519_8:_F:=(_p (_s _v9 (_m 4 _v5)))
private abbrev _cq519_9:_F:=(_le (_s (_s (_s (_m 8 _v4) (_m 4 _v3)) (_n 34)) (_m 31 _v0)) _v13)
private abbrev _cq519_10:_F:=(_al (_p (_s (_s (_s _v2 _v3) _v4) _v5)) (_al (_p (_s (_a (_s _v4 _v2) _v3) _v5)) (_bo (_p (_a (_s _v4 _v2) _v3)) (_p (_s (_s _v2 _v3) _v4)))))
private abbrev _cq519_11:_F:=(_al (_p _v6) (_al (_p (_s (_s (_s _v2 _v3) _v4) _v5)) (_al (_p (_s (_a (_s _v4 _v2) _v3) (_m 3 _v5))) (_p (_s _v7 (_m 4 _v5))))))
private abbrev _cq519_12:_F:=(_al (_p _v6) (_al (_p (_s (_s (_s _v2 _v3) _v4) _v5)) (_p (_s (_a (_s _v4 _v2) _v3) _v5))))
private abbrev _cq519_13:_F:=(_al (_p (_g _v1)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v3))))
private abbrev _cq519_14:_F:=(_al (_p (_s _v9 (_m 12 _v5))) (_al (_p (_s (_m 4 _v5) _v9)) (_p (_s _v11 _v9))))
private abbrev _cq519_15:_F:=(_al (_p (_s _v9 (_m 8 _v5))) (_al (_p (_s _v6 (_m 6 _v5))) (_al (_p (_a (_a (_s (_s (_m 3 _v5) _v12) (_m 2 _v9)) _v3) _v2)) (_p (_a (_a (_s (_m 6 _v5) (_m 2 _v9)) _v2) _v0)))))
private abbrev _cq519_16:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 _v2) (_m 45 _v8)) (_m 27 _v9)) (_m 39 _v0)) (_m 55 _v1)) (_m 18 _v6)) (_m 38 _v8)) (_m 14 _v11)) (_m 4 _v7)) (_m 1 _v13))))
private abbrev _cq519_17:_F:=(_al (_p (_s _v9 (_m 8 _v5))) (_al (_p _v6) (_al (_p (_s (_a (_s (_m 5 _v5) _v4) _v2) _v3)) (_p (_s (_a (_s _v4 _v2) _v3) (_m 9 _v5))))))
private abbrev _cq519_18:_F:=(_al (_p (_g _v1)) (_bo (_p (_s _v12 (_n 1))) (_p (_s (_n 1) _v12))))
private abbrev _cq519_19:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 3 _v4) (_m 16 _v2)) (_m 19 _v8)) (_m 11 _v9)) (_m 25 _v0)) (_m 38 _v1)) (_m 8 _v6)) (_m 7 _v8)) (_m 5 _v11)) (_m 2 _v7))))
section ProofsEdge73row6_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvn:EdgeRate70:=⟨0,45,-45,-27,39,-55,18,38,14,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8W(j:EdgeCore70 i v k r e w g a c x D h)(l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=16)(W:0<=fund)(S:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain⟨L,o,N,p,M,m,n,f,q,H,O,U,F⟩:=j
 obtain⟨G,V,b,P,s,t,u,B,A,C⟩:=l
 have E:0<=h-16/\0<=16-h:=by clear*-d;omega
 have hg:¬0<g:=by clear*-G d;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund):=by clear*-hn;omega
 exact _go 15 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L D)))) (_B 10 (_B 8 (_L x) (_B 9 (_L e) (_L g))) (_B 12 (_B 11 (_L ((r-e)/2)) (_L c)) (_B 13 (_L (0:ℤ)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq519_10) (_B 2 (_L _cq519_11) (_L _cq519_12))) (_B 5 (_B 4 (_L _cq519_0) (_L _cq519_1)) (_B 6 (_L _cq519_2) (_L _cq519_3)))) (_B 10 (_B 8 (_L (_p _v9)) (_B 9 (_L (_p (_g _v9))) (_L (_p _v11)))) (_B 12 (_B 11 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 _v2) (_m 45 _v8)) (_m 27 _v9)) (_m 39 _v0)) (_m 55 _v1)) (_m 18 _v6)) (_m 38 (_n 0))) (_m 14 _v11)) (_m 4 _v7)) (_m 1 _v13))))) (_L (_p _v0))) (_B 13 (_L _cq519_4) (_L _cq519_5))))) (_B 21 (_B 17 (_B 15 (_L (_p _v7)) (_B 16 (_L _cq519_13) (_L _cq519_9))) (_B 19 (_B 18 (_L (_p (_a _v6 _v5))) (_L (_p (_s (_a _v2 _v0) _v3)))) (_B 20 (_L (_p _v13)) (_L (_al (_p _v3) (_p (_a _v4 _v3))))))) (_B 24 (_B 22 (_L _cq519_6) (_B 23 (_L (_p _v2)) (_L (_p (_a _v4 _v0))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 10 (-1) (_V 4 0x116010c01060218) (_J 20 (_J 0 (_V 13 0x11824c455fc5f84321c0f84013c34044829487085a11140e0513050a) (_J 0 (_J 1 (_V 14 0xe09040c080308001201370d0c121b082905040e330b52180110010a) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 14 0xe09040c06030801370d0c121b0829051211040e330b52180110010a) (_V 14 0xe09040c060308000401370d0c121b0829051211330b52180110010a)))) (_J 2 (_J 15 (_V 10 0xe091202370f1b082d05040e270b01135a18010a) (_C 10 0 (_V 4 0x10c010f0106021b) (_V 10 0xe091202370d1b082d05040e5e0b01135a1b010a))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))) (_J 0 (_V 13 0xe0904152d0c1b032d00270d2d141b081211040e230b0110010a) (_J 0 (_J 1 (_V 14 0xe09040c080308001201370d0c121b082905040e330b52180110010a) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 14 0xe09040c06030801370d0c121b0829051211040e330b52180110010a) (_V 14 0xe09040c060308000401370d0c121b0829051211330b52180110010a)))) (_J 2 (_J 15 (_V 10 0xe091202370f1b082d05040e270b01135a18010a) (_C 10 0 (_V 4 0x10c010f0106021b) (_V 10 0xe091202370d1b082d05040e5e0b01135a1b010a))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))))) 24 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F.1 F.2) G.1 (_2 G.2 H) (_2 K L) (_2 M N) O (_2 P S) (_2 U V) (_2 W b) f (_2 m n) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide+kernel)
private theorem uB8X(C:EdgeCore70 i v k r e w g a c x D h)(E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16)(T:0<=fund)(F:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-16/\0<=16-h:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear*-hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uB8Y(f:EdgeCore70 i v k r e w g a c x D h)(j:EdgeCase270 i v k r e w g a c x D h)
 (b:h=16)(H:0<=fund)(O:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain⟨P,n,L,o,C,Q,p,S,l,d,E,q,T⟩:=f
 obtain⟨W,U,s,V,A,t,u,y,z,Ua,Ub,m,K,Uc,M,Ud,Ue,B⟩:=j
 have G:0<=h-16/\0<=16-h:=by clear*-b;omega
 have hg:0<g:=by clear*-W b;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear*-hn;omega
 exact _go 21 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L D)))) (_B 10 (_B 8 (_L x) (_B 9 (_L e) (_L g))) (_B 12 (_B 11 (_L ((r-e)/2)) (_L c)) (_B 13 (_L a) (_L fund))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq519_14) (_B 2 (_L _cq519_15) (_L _cq519_4))) (_B 4 (_L (_p _v7)) (_B 5 (_L _cq519_16) (_L _cq519_0)))) (_B 9 (_B 7 (_L _cq519_1) (_B 8 (_L (_p _v13)) (_L (_p (_a (_a (_s _v6 _v9) _v2) _v0))))) (_B 10 (_L _cq519_5) (_B 11 (_L (_al (_p (_g _v1)) (_p (_s _v2 (_n 2))))) (_L _cq519_9))))) (_B 18 (_B 15 (_B 13 (_L (_p _v0)) (_B 14 (_L (_p _v2)) (_L _cq519_6))) (_B 16 (_L _cq519_2) (_B 17 (_L _cq519_3) (_L (_p (_s _v8 _v1)))))) (_B 21 (_B 19 (_L _cq519_7) (_B 20 (_L _cq519_8) (_L (_p _v11)))) (_B 23 (_B 22 (_L (_p _v12)) (_L (_p (_a (_s _v4 _v2) _v3)))) (_B 24 (_L (_p (_s (_s _v2 _v3) _v4))) (_L _0)))))) (_C 10 (-1) (_V 4 0x10d010201100218) (_J 1 (_J 0 (_V 12 0x23020405120805000e1237111b0f0403150c010736180104) (_J 0 (_V 3 0x40501010100) (_V 12 0x40e1b0d180228050501120816090e0011110403010b0104))) (_J 1 (_J 0 (_V 12 0x23020405120805000e1237111b0f0403150c010736180104) (_J 0 (_J 10 (_V 11 0x260d1201370a0d000e12070f0403270c01070e180104) (_V 10 0x70212012d0a37090d000e1204035e0c01070104)) (_V 12 0x40e200d1d021e0505010d0811090e0016110403010b0104))) (_J 1 (_V 14 0x10220a504aac29509350a38204428233db0a144aac28114be0a2031c82971a8d0a246bdc293049c0a0da01efc2c049c284) (_V 12 0xce8294c40e019d0a08109828506390a041098288099d0a24297c293ec030a07310b3b04))))) 24 (_6 A (_2 B C) E (_2 F G.1) G.2 (_2 H K) L (_2 M O) P (_2 Q S) T.1 (_2 T.2 U) V (_2 W d) (_2 l m.1) (_2 m.2 _r0)) (by decide+kernel)
private theorem uB8Z(l:EdgeCore70 i v k r e w g a c x D h)(m:EdgeCase370 i v k r e w g a c x D h)
 (f:h=16)(H:0<=fund)(Q:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain⟨S,n,T,o,O,q,s,C,E,P,F,K,j⟩:=l
 obtain⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0<=h-16/\0<=16-h:=by clear*-f;omega
 have hg:0<g:=by clear*-L f;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear*-hn;omega
 exact _go 22 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 5 (_B 4 (_L w) (_L k)) (_B 6 (_L h) (_L D)))) (_B 10 (_B 8 (_L x) (_B 9 (_L e) (_L g))) (_B 12 (_B 11 (_L ((r-e)/2)) (_L c)) (_B 13 (_L a) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq519_17) (_B 2 (_L (_p (_a (_s (_s _v3 (_m 2 _v9)) _v12) _v2))) (_L (_p (_s (_s (_a (_m 2 _v9) _v12) _v2) _v3))))) (_B 5 (_B 4 (_L _cq519_6) (_L (_p _v12))) (_B 6 (_L (_p _v7)) (_L _cq519_16)))) (_B 10 (_B 8 (_L (_p _v13)) (_B 9 (_L (_p (_a _v6 _v5))) (_L _cq519_8))) (_B 12 (_B 11 (_L _cq519_18) (_L _cq519_0)) (_B 13 (_L _cq519_1) (_L _cq519_4))))) (_B 21 (_B 17 (_B 15 (_L (_p _v11)) (_B 16 (_L _cq519_9) (_L (_p _v0)))) (_B 19 (_B 18 (_L _cq519_5) (_L _cq519_7)) (_B 20 (_L (_p (_s (_s (_a (_m 2 _v2) _v0) (_m 4 _v1)) _v3))) (_L (_p (_s (_a (_a (_s (_a (_m 4 _v9) (_m 4 _v2)) (_m 2 _v8)) (_m 5 _v0)) (_n 2)) (_m 5 _v3))))))) (_B 25 (_B 23 (_B 22 (_L _cq519_2) (_L _cq519_3)) (_B 24 (_L (_p _v1)) (_L (_p _v8)))) (_B 27 (_B 26 (_L (_p (_s _v8 _v1))) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 0 (_V 14 0x24ca0a1011602830a4e0a3612e028b02570a50645c29324ca0a0491902801df80a489a2028808900a14043828701160a3c0890286) (_J 0 (_V 14 0x1df80a38932828404580a0c293828d19b00a2c095c29419170a4c932828126880a0019b028908900a14043828701160a3c0890286) (_J 0 (_C 8 0 (_V 13 0xe0e1b0409031b01120013191b09120804050c1001071a1a0106) (_C 10 21 (_V 11 0x3040103050d0e0b0301031102000609051607170a1b) (_J 10 (_V 15 0x9c10340c08f828c01160a289c046801504b3455b02060170c40181c066829ba31a0606) (_V 13 0xe0e0903070d1b0a1b01131112001b09120804051f1001070106)))) (_V 14 0x17c3804642841f18015e0a2d1051e44c046428101550a45e001cc4804382883c050f0f0f06)))) 26 (_6 A (_2 B.1 B.2) (_2 C E) (_2 F G) H (_2 K L) (_2 M N.1) (_2 N.2 O) P (_2 Q S) (_2 T U) (_2 V W) (_2 j.1 j.2) (_2 n o) (_2 p _r0) (_2 _r0 _r0)) (by decide+kernel)
theorem uAuE(height:h=16):uvn.Good72 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8W base cur height pos floor
 ·exact uB8X base cur height pos floor
 ·exact uB8Y base cur height pos floor
 ·exact uB8Z base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_94
section ProofsEdge73row6_40
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def utb:EdgeRate70:=⟨3,16,-19,-11,25,-38,8,7,5,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8S(j:EdgeCore70 i v k r e w g a c x D h)(l:EdgeCase070 i v k r e w g a c x D h)
 (f:h=16)(o:0<=fund)(p:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain⟨O,q,P,s,G,m,n,V,t,H,N,S,C⟩:=j
 obtain⟨E,W,T,B,u,y,z,F,A,K⟩:=l
 have L:0<=h-16/\0<=16-h:=by clear*-f;omega
 have hg:¬0<g:=by clear*-E f;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x):=by clear*-hn;omega
 exact _go 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L D) (_B 8 (_L x) (_L e))) (_B 10 (_L g) (_B 11 (_L ((r-e)/2)) (_L c))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cq519_10) (_B 2 (_L _cq519_13) (_L _cq519_2))) (_B 4 (_L _cq519_3) (_B 5 (_L (_p _v9)) (_L (_p (_g _v9)))))) (_B 9 (_B 7 (_L _cq519_11) (_B 8 (_L _cq519_4) (_L (_p _v11)))) (_B 11 (_B 10 (_L _cq519_12) (_L _cq519_0)) (_B 12 (_L _cq519_1) (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 3 _v4) (_m 16 _v2)) (_m 19 _v8)) (_m 11 _v9)) (_m 25 _v0)) (_m 38 _v1)) (_m 8 _v6)) (_m 7 (_n 0))) (_m 5 _v11)) (_m 2 _v7))))))))) (_B 20 (_B 16 (_B 14 (_L (_p _v7)) (_B 15 (_L (_p _v0)) (_L _cq519_5))) (_B 18 (_B 17 (_L (_p (_a _v6 _v5))) (_L (_al (_p _v3) (_p (_a _v4 _v3))))) (_B 19 (_L _cq519_6) (_L (_p (_s (_a _v2 _v0) _v3)))))) (_B 23 (_B 21 (_L (_p _v2)) (_B 22 (_L (_p (_a _v4 _v0))) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_C 10 (-1) (_V 4 0x114010701030216) (_J 0 (_J 17 (_V 12 0x19082c1207155f07280a50000e0f7c11370528100a0d050c) (_V 12 0x50801121307080a1000220f11110b050810020d380e010c)) (_J 0 (_J 6 (_V 13 0x5080307030a03000806260f03130b051002020d3c0e2016010c) (_J 6 (_V 3 0x20a01000106) (_J 6 (_J 1 (_V 13 0x5080307010a0306260103130b0510020810020d160e2016010c) (_C 10 0 (_V 4 0x107010101030218) (_V 12 0x508010a0306260f03170b0513020810020d3f0e2618010c))) (_V 13 0x5080307030a03000206260f03130b05100208103c0e2016010c)))) (_J 9 (_C 3 0 (_J 1 (_V 11 0x5080809030026010b051302020d190e03182616010c) (_C 10 0 (_V 4 0x10701010103021a) (_V 11 0x50808090300260f0b051302020d3f0e261a0318010c))) (_V 12 0x5080912120708090f17020f0b050102020d18180216010c)) (_J 9 (_V 3 0x10a01090100) (_V 3 0x10a01090117)))))) 22 (_6 A (_2 B C.1) C.2 (_2 E.1 E.2) F (_2 G H) (_2 K L.1) (_2 L.2 M) N (_2 O P) (_2 S T) (_2 V W) m (_2 n _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide+kernel)
private theorem uB8T(C:EdgeCore70 i v k r e w g a c x D h)(E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16)(S:0<=fund)(T:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain⟨F,U,G,V,H,W,K,b,d,L,M,N,f⟩:=C
 obtain⟨B,j,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0<=h-16/\0<=16-h:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have Q:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear*-hn;omega
 linarith only[Q,F,M,N,B,G,O,P,H,K,L]
private theorem uB8U(f:EdgeCore70 i v k r e w g a c x D h)(j:EdgeCase270 i v k r e w g a c x D h)
 (b:h=16)(l:0<=fund)(m:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain⟨E,n,N,o,L,W,p,F,d,U,G,q,V⟩:=f
 obtain⟨P,Q,s,S,B,t,u,y,z,Ua,Ub,H,O,M,Uc,Ud,Ue,A⟩:=j
 have C:0<=h-16/\0<=16-h:=by clear*-b;omega
 have hg:0<g:=by clear*-P b;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear*-hn;omega
 exact _go 15 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L D) (_B 8 (_L x) (_L e))) (_B 11 (_B 10 (_L g) (_L ((r-e)/2))) (_B 12 (_L c) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L _cq519_15) (_L _cq519_14)) (_B 3 (_L _cq519_0) (_B 4 (_L _cq519_1) (_L (_p _v0))))) (_B 8 (_B 6 (_L _cq519_6) (_B 7 (_L (_p _v7)) (_L (_p (_a (_s _v4 _v2) _v3))))) (_B 9 (_L (_p (_s (_s _v2 _v3) _v4))) (_B 10 (_L _cq519_19) (_L _cq519_4))))) (_B 17 (_B 14 (_B 12 (_L (_al (_p (_s _v6 _v9)) (_p (_s (_a _v2 _v0) _v5)))) (_B 13 (_L _cq519_5) (_L (_p (_a (_a (_s _v6 _v9) _v2) _v0))))) (_B 15 (_L _cq519_8) (_B 16 (_L (_p (_s _v8 _v1))) (_L _cq519_7)))) (_B 20 (_B 18 (_L (_p _v11)) (_B 19 (_L _cq519_2) (_L _cq519_3))) (_B 21 (_L (_p _v2)) (_B 22 (_L (_p _v12)) (_L _0)))))) (_C 10 (-1) (_V 4 0x114010a01130216) (_J 11 (_J 0 (_J 1 (_V 13 0x1050402080b01071d0c02010510050f11120206330422160109) (_J 1 (_V 3 0x40201000101) (_V 12 0x10509142e0a10020200080d01070501220f02060e040109))) (_J 0 (_J 1 (_V 13 0x1050402080b01071d0c02010510050f11120206330422160109) (_J 1 (_V 13 0x1051d0a04020800010706010510220f11120206160422160109) (_V 12 0x1050b142e0a0c020200060d01070501220f020610040109))) (_J 0 (_V 13 0x1911331516053c0ac3023300280b1d08660c570e0a06a1040509) (_V 12 0x51101050c0a16021100080b0107220c1f0e020627040109)))) (_J 0 (_V 12 0x1050c0a05020200090b080d0107220c0510020627040109) (_J 0 (_V 12 0x1050c0a030202000b0b060d0107220c0510020627040109) (_J 0 (_V 13 0x19111b150e053c0a4b021b00280d0d08860c270e0a06b1040509) (_V 12 0x51101050c0a06020900080d0107220c0f0e020627040109)))))) 22 (_6 A B C.1 (_2 C.2 E) F (_2 G H.1) H.2 (_2 K L) M (_2 N O) P (_2 Q S) U (_2 V.1 V.2) W (_2 d _r0)) (by decide+kernel)
private theorem uB8V(m:EdgeCore70 i v k r e w g a c x D h)(n:EdgeCase370 i v k r e w g a c x D h)
 (f:h=16)(o:0<=fund)(p:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain⟨K,q,L,s,C,t,u,O,T,P,E,M,j⟩:=m
 obtain⟨Q,l,U,S,y,A,z,Ua,Ub,Uc,N,B,V,Ud,F⟩:=n
 have G:0<=h-16/\0<=16-h:=by clear*-f;omega
 have hg:0<g:=by clear*-Q f;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear*-hn;omega
 exact _go 15 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L v) (_L r))) (_B 4 (_L w) (_B 5 (_L k) (_L h)))) (_B 9 (_B 7 (_L D) (_B 8 (_L x) (_L e))) (_B 11 (_B 10 (_L g) (_L ((r-e)/2))) (_B 12 (_L c) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cq519_17) (_B 2 (_L (_p (_a (_s (_s _v3 (_m 2 _v9)) _v12) _v2))) (_L (_p (_s (_s (_a (_m 2 _v9) _v12) _v2) _v3))))) (_B 4 (_L _cq519_4) (_B 5 (_L (_p _v7)) (_L _cq519_18)))) (_B 9 (_B 7 (_L _cq519_0) (_B 8 (_L _cq519_1) (_L _cq519_19))) (_B 11 (_B 10 (_L (_p _v0)) (_L _cq519_5)) (_B 12 (_L (_p (_a _v6 _v5))) (_L (_al (_p (_s _v9 (_m 8 _v5))) (_al (_p _v6) (_al (_p (_s (_a (_s _v5 _v4) _v2) _v3)) (_p (_s (_a (_s _v4 _v2) _v3) (_m 5 _v5))))))))))) (_B 20 (_B 16 (_B 14 (_L _cq519_6) (_B 15 (_L (_p _v11)) (_L _cq519_8))) (_B 18 (_B 17 (_L _cq519_7) (_L (_p _v12))) (_B 19 (_L (_al (_p (_s _v9 (_m 8 _v5))) (_p (_s (_m 4 _v5) _v9)))) (_L (_p (_s (_s (_a (_m 2 _v2) _v0) (_m 4 _v1)) _v3)))))) (_B 23 (_B 21 (_L _cq519_2) (_B 22 (_L _cq519_3) (_L (_p (_s _v8 _v1))))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_J 0 (_V 13 0x2611090d480398061d1326014c0a28001e10300b0c04aa090608) (_J 0 (_V 13 0x1e0e2611090d940328061d13260130004c160a0f0c045e090608) (_J 0 (_C 2 44 (_V 13 0x50e1811090d0c0341061801020a0f00250f080b020417170108) (_J 5 (_V 13 0x311020d0c0321071e05030101000510080b020413090c170108) (_C 4 42 (_V 13 0xa0e120d18033d0619051901040a07001c0f100b040417190208) (_J 12 (_V 13 0x5834f00c048c28633053301480c660a1d001910280b0a04a1090508) (_J 12 (_V 12 0xa0e030d18030b0508130b01100c200a0404410905170208) (_J 12 (_V 13 0x50e0c03040608050801080c260a050f080b02043f090b190108) (_C 10 22 (_V 9 0x2030306010501010100020f0215041a0119) (_J 18 (_V 13 0x5834f00c048c28633053301660a1d0019104812280b0a04a1090508) (_V 14 0x3d0703180302030c1c0a05100c120a161614080b020435092c1a0108))))))))) (_V 13 0x80e0d1124031d0616130d011a0a09000710180b06044f090308)))) 23 (_6 A (_2 B.1 B.2) C (_2 E F) G.1 (_2 G.2 H) (_2 K L) (_2 M N) O (_2 P Q) (_2 S T) (_2 U V) j.1 (_2 j.2 l) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide+kernel)
theorem uAdw(height:h=16):utb.Good72 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8S base cur height pos floor
 ·exact uB8T base cur height pos floor
 ·exact uB8U base cur height pos floor
 ·exact uB8V base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_40
