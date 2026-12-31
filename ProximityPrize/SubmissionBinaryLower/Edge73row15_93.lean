import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8:Prop}(x1:a1)(x2:a2)(x3:a3)(x4:a4)(x5:a5)(x6:a6)(x7:a7)(x8:a8)(y1:b1)(y2:b2)(y3:b3)(y4:b4)(y5:b5)(y6:b6)(y7:b7)(y8:b8):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 y1 y2 y3 y4 y5 y6 y7 y8)
private def _x0(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2(a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _h0:=0xd4169032bc10602c600118075420904da40c302404a4287030e0106
private def _h1:=0xc08ea030406460b1200350fa50c6a090c040e02d41703070105
private def _h2:=0x278828401b00a285be828321d80a23443c173428e09e20a1824c028007740a40276028c01b00a1407b82826c012409
private def _h3:=0xe0729142d0a080308001201370b0c121b06030c430901100108
private def _h4:=0xe07040a020308000301370b0c121b06290e12114309521801100108
private def _h5:=0xe071202370d1b062d0e030c370901135a180108
private def _h6:=0x40c1b0b040412071d0905000e0e0a0303021708010a0106
private def _h7:=0x140905180c02e5136c0e14071b004e0f6c0a0c048d06d81a0305
private def _h8:=0x5025b030300b744db040501f94346c01383c301007782860305
private def _h9:=0x1409e00cd8021b016c0e14074e00e512710a0c048d06e21a0305
private def _ha:=0x502405b428c017e0a0805c82906c0e1407e50d1b004e0f01010a2c3010080829b0305
private def _hb:=0x10c02020101010d0211010b0119021b
private def _hc:=0x50243009b038501f80346c01383c1449c428301005b4286e21b0305
private def _hd:=0x14095b031b0105106c0e14074e0f6c0a0c048806e51ed81b0305
private def _he:=0x1380a3805d828a780901960a23c0083452f44805d828501b00a04f034c01009b828c0c07
private def _hf:=0x37429ac26d0201288282dd0501330a015c41c806083ed02c5010046428c0507
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqd9c_0:_F:=(_p (_s (_s (_n 1) _v6) _v8))
private abbrev _cqd9c_1:_F:=(_p (_a (_s (_s (_m 2 _v1) _v3) (_m 4 _v8)) (_m 3 _v6)))
private abbrev _cqd9c_2:_F:=(_p (_s (_n 1) _v5))
private abbrev _cqd9c_3:_F:=(_p (_s (_s _v2 _v5) (_m 2 _v11)))
private abbrev _cqd9c_4:_F:=(_p (_s (_a (_m 2 _v11) _v5) _v2))
private abbrev _cqd9c_5:_F:=(_le (_s (_s (_s (_m 8 _v1) (_m 4 _v3)) (_n 34)) (_m 31 _v6)) _v12)
private abbrev _cqd9c_6:_F:=(_p (_a _v4 _v0))
private abbrev _cqd9c_7:_F:=(_p (_a (_s _v10 _v9) (_m 4 _v0)))
private abbrev _cqd9c_8:_F:=(_p (_s _v9 (_m 4 _v0)))
private abbrev _cqd9c_9:_F:=(_al (_p _v4) (_al (_p (_s (_s (_s _v2 _v3) _v1) _v0)) (_p (_s (_a (_s _v1 _v2) _v3) _v0))))
private abbrev _cqd9c_10:_F:=(_al (_p _v4) (_al (_p (_s (_s (_s _v2 _v3) _v1) _v0)) (_al (_p (_s (_a (_s _v1 _v2) _v3) (_m 3 _v0))) (_p (_s _v7 (_m 4 _v0))))))
private abbrev _cqd9c_11:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 176 _v2) (_m 175 _v5)) (_m 105 _v9)) (_m 213 _v6)) (_m 213 _v8)) (_m 70 _v4)) (_m 53 _v10)) (_m 12 _v7)) (_m 3 _v12))))
private abbrev _cqd9c_12:_F:=(_al (_p (_g _v8)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v3))))
private abbrev _cqd9c_13:_F:=(_al (_p _v3) (_p (_a _v1 _v3)))
private abbrev _cqd9c_14:_F:=(_al (_p (_s _v9 (_m 12 _v0))) (_al (_p (_s (_m 4 _v0) _v9)) (_p (_s _v10 _v9))))
private abbrev _cqd9c_15:_F:=(_al (_p (_s _v9 (_m 8 _v0))) (_al (_p (_s _v4 (_m 6 _v0))) (_al (_p (_a (_a (_s (_s (_m 3 _v0) _v13) (_m 2 _v9)) _v3) _v2)) (_p (_a (_a (_s (_m 6 _v0) (_m 2 _v9)) _v2) _v6)))))
private abbrev _cqd9c_16:_F:=(_p (_a (_a (_s _v4 _v9) _v2) _v6))
private abbrev _cqd9c_17:_F:=(_al (_p (_s _v9 (_m 8 _v0))) (_al (_p _v4) (_al (_p (_s (_a (_s (_m 5 _v0) _v1) _v2) _v3)) (_p (_s (_a (_s _v1 _v2) _v3) (_m 9 _v0))))))
private abbrev _cqd9c_18:_F:=(_p (_a (_s (_s _v3 (_m 2 _v9)) _v13) _v2))
private abbrev _cqd9c_19:_F:=(_p (_s (_s (_a (_m 2 _v9) _v13) _v2) _v3))
private abbrev _cqd9c_20:_F:=(_p (_s (_s (_a (_m 2 _v2) _v6) (_m 4 _v8)) _v3))
private abbrev _cqd9c_21:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v9) (_m 4 _v2)) (_m 2 _v5)) (_m 5 _v6)) (_n 2)) (_m 5 _v3)))
private abbrev _cqd9c_22:_F:=(_al (_p (_s (_s (_s _v2 _v3) _v1) _v0)) (_al (_p (_s (_a (_s _v1 _v2) _v3) _v0)) (_bo (_p (_a (_s _v1 _v2) _v3)) (_p (_s (_s _v2 _v3) _v1)))))
private abbrev _cqd9c_23:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 _v2) (_m 45 _v5)) (_m 27 _v9)) (_m 55 _v6)) (_m 55 _v8)) (_m 18 _v4)) (_m 55 _v5)) (_m 14 _v10)) (_m 3 _v7)) (_m 1 _v12))))
private abbrev _cqd9c_24:_F:=(_al (_p (_g _v8)) (_bo (_p (_s _v13 (_n 1))) (_p (_s (_n 1) _v13))))
private abbrev _cqd9c_25:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 20 _v1) (_m 67 _v2)) (_m 87 _v5)) (_m 53 _v9)) (_m 103 _v6)) (_m 103 _v8)) (_m 36 _v4)) (_m 51 _v5)) (_m 26 _v10)) (_m 4 _v7))))
private abbrev _cqd9c_26:_F:=(_al (_p (_s _v9 (_m 8 _v0))) (_p (_s (_m 4 _v0) _v9)))
section
section ProofsEdge73row15_93
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyA:EdgeRate70:=⟨0,176,-175,-105,213,-213,70,0,53,12⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8O(l:EdgeCore70 i v k r e w g a c x D h)(m:EdgeCase070 i v k r e w g a c x D h)
 (f:256<=h)(V:0<=fund)(Q:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain⟨H,o,K,p,E,O,n,j,q,F,L,S,T⟩:=l
 obtain⟨C,W,P,M,s,t,u,B,y,A⟩:=m
 have N:0<=h-256:=by clear*-f;omega
 have hg:¬0<g:=by clear*-C f;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear*-hn;omega
 exact _go 17 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 4 (_L w) (_B 5 (_L D) (_L e)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L v))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqd9c_9) (_B 2 (_L _cqd9c_10) (_L (_p _v9)))) (_B 4 (_L (_p (_g _v9))) (_B 5 (_L _cqd9c_2) (_L (_p _v10))))) (_B 9 (_B 7 (_L _cqd9c_11) (_B 8 (_L (_p _v6)) (_L _cqd9c_0))) (_B 11 (_B 10 (_L (_p _v7)) (_L _cqd9c_12)) (_B 12 (_L (_p (_s _v0 (_n 256)))) (_L (_p _v2)))))) (_B 19 (_B 16 (_B 14 (_L _cqd9c_13) (_B 15 (_L _cqd9c_5) (_L _cqd9c_6))) (_B 17 (_L _cqd9c_3) (_B 18 (_L _cqd9c_4) (_L (_p _v12))))) (_B 22 (_B 20 (_L (_p (_s (_a _v2 _v6) _v3))) (_B 21 (_L _cqd9c_1) (_L (_p (_a _v1 _v6))))) (_B 24 (_B 23 (_L _0) (_L _0)) (_B 25 (_L _0) (_L _0)))))) (_C 4 (-1) (_J 0 (_Z 22 0) (_J 0 (_J 13 (_V 13 0x350532144c15af046a0bb0000d08e20d6903460f0c0903120106) (_V 13 0x35050c14af046a0bb000a508b00d6903460f0c09f907030e0106)) (_J 1 (_V 13 _h0) (_J 1 (_V 3 0x20b01000101) (_J 1 (_V 13 (_x0 _h0 80 0x680000064c27c46d3440bc3)) (_V 13 (_x2 _h0 135 0xd00000025 63 0x2503))))))) (_C 11 (-1) (_V 4 0x10c010401110217) (_J 10 (_V 11 0xd41404335429a40ebc403027541c0c48057829746160106) (_C 11 0 (_V 4 0x104010a01110219) (_V 11 0x3505d508010a6903af100c0901aa0a1c0c48057829946160106))))) 22 (_6 A (_2 B C.1) C.2 (_2 E F) G (_2 H K) (_2 L M) (_2 N O) P (_2 Q S) T.1 (_2 T.2 V) W (_2 j n) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide+kernel)
private theorem uB8P(C:EdgeCore70 i v k r e w g a c x D h)(E:EdgeCase170 i v k r e w g a c x D h)
 (A:256<=h)(T:0<=fund)(F:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-256:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear*-hn;omega
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private theorem uB8Q(j:EdgeCore70 i v k r e w g a c x D h)(l:EdgeCase270 i v k r e w g a c x D h)
 (b:256<=h)(d:0<=fund)(K:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain⟨C,o,U,p,E,S,q,L,m,f,F,s,M⟩:=j
 obtain⟨V,O,t,T,A,u,y,z,Ua,Ub,Uc,n,N,Ud,P,Ue,Uf,B⟩:=l
 have H:0<=h-256:=by clear*-b;omega
 have hg:0<g:=by clear*-V b;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear*-hn;omega
 exact _go 20 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqd9c_14) (_B 2 (_L _cqd9c_15) (_L (_p _v6)))) (_B 4 (_L _cqd9c_2) (_B 5 (_L (_p _v7)) (_L _cqd9c_11)))) (_B 9 (_B 7 (_L (_p (_s _v0 (_n 256)))) (_B 8 (_L _cqd9c_5) (_L _cqd9c_1))) (_B 10 (_L _cqd9c_3) (_B 11 (_L _cqd9c_4) (_L _cqd9c_16))))) (_B 18 (_B 15 (_B 13 (_L (_p (_s _v5 _v8))) (_B 14 (_L (_al (_p (_g _v8)) (_p (_s _v2 (_n 2))))) (_L (_p _v2)))) (_B 16 (_L _cqd9c_7) (_B 17 (_L _cqd9c_0) (_L _cqd9c_8)))) (_B 21 (_B 19 (_L (_p _v12)) (_B 20 (_L (_p _v10)) (_L (_p _v13)))) (_B 23 (_B 22 (_L (_p (_a (_s _v1 _v2) _v3))) (_L (_p (_s (_s _v2 _v3) _v1)))) (_B 24 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x10e0103010a0217) (_J 1 (_J 0 (_V 13 _h1) (_J 0 (_V 3 0x40601010100) (_V 12 0x3021a838055028390061201460b3500a50c0c040e0203070105))) (_J 1 (_J 0 (_V 13 _h1) (_J 0 (_J 13 (_V 11 0x43918075434d000d43ebc24301354080c4805782970105) (_C 11 0 (_V 4 0x103010d010a0218) (_V 11 0x4601d4103400350f010cb0090c0401a90a080c4805802980105))) (_V 12 0x3021f03805502836c061201340b3500a50c0c04200203070105))) (_J 1 (_V 14 0x1090a4c04f8294a608036b0a0c0de8286013e0a04057828bd41601910a4007342913c0499020f070505) (_V 12 0x35130c08af0348066a01460ba510b1110c04490203070105))))) 23 (_6 A (_2 B C) E (_2 F G) H (_2 K L) M.1 (_2 M.2 N) O (_2 P S) T (_2 U V) d (_2 f m) (_2 n.1 n.2) (_2 _r0 _r0)) (by decide+kernel)
private theorem uB8R(V:EdgeCore70 i v k r e w g a c x D h)(W:EdgeCase370 i v k r e w g a c x D h)
 (T:256<=h)(d:0<=fund)(B:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain⟨C,f,b,j,E,l,m,M,F,N,G,O,n⟩:=V
 obtain⟨P,o,p,U,q,A,s,t,u,y,z,H,Q,S,Ua⟩:=W
 have K:0<=h-256:=by clear*-T;omega
 have hg:0<g:=by clear*-P T;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear*-hn;omega
 exact _go 24 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L (0:ℤ))) (_B 13 (_L fund) (_L a))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqd9c_17) (_L _cqd9c_5)) (_B 3 (_L (_p _v6)) (_L _cqd9c_2))) (_B 6 (_B 5 (_L (_p _v13)) (_L (_p _v7))) (_B 7 (_L _cqd9c_18) (_B 8 (_L _cqd9c_19) (_L (_p (_s _v0 (_n 256)))))))) (_B 13 (_B 11 (_B 10 (_L _cqd9c_11) (_L _cqd9c_1)) (_B 12 (_L (_p _v10)) (_L _cqd9c_6))) (_B 15 (_B 14 (_L _cqd9c_8) (_L _cqd9c_20)) (_B 16 (_L _cqd9c_21) (_B 17 (_L _cqd9c_7) (_L _cqd9c_0)))))) (_J 0 (_V 14 _h2) (_J 0 (_V 14 (_x0 _h2 92 0x3a5800f085200385d280093722002f5ffc3fb93810c2f002003480060eac00402190001)) (_J 0 (_V 14 0x42428b02100a13b0280dac2830e0802100a19e444058028002130a34057828c3c050d020f010509) (_V 14 (_x2 _h2 140 0x4b02da409c83341c1251e40dd23500b124e000ac000001800000294000005b 53 0x5))))) 18 (_6 A B C E F G H.1 (_2 H.2 K) L M N O P Q S (_2 U b)) (by decide+kernel)
theorem uB8N(height:256<=h):uyA.Good72 3 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8O base cur height pos floor
 ·exact uB8P base cur height pos floor
 ·exact uB8Q base cur height pos floor
 ·exact uB8R base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row15_93
section ProofsEdge73row12_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux9:EdgeRate70:=⟨0,45,-45,-27,55,-55,18,55,14,3⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8J(l:EdgeCore70 i v k r e w g a c x D h)(m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=128)(W:0<=fund)(Q:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain⟨K,o,M,p,L,b,n,j,q,G,N,T,P⟩:=l
 obtain⟨F,U,d,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-128/\0<=128-h:=by clear*-f;omega
 have hg:¬0<g:=by clear*-F f;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund):=by clear*-hn;omega
 exact _go 14 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 4 (_L w) (_B 5 (_L D) (_L e)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L v))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L fund))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqd9c_22) (_B 2 (_L _cqd9c_10) (_L _cqd9c_9))) (_B 5 (_B 4 (_L (_p (_s _v0 (_n 128)))) (_L (_p (_s (_n 128) _v0)))) (_B 6 (_L (_p _v9)) (_L (_p (_g _v9)))))) (_B 10 (_B 8 (_L (_p _v10)) (_B 9 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 _v2) (_m 45 _v5)) (_m 27 _v9)) (_m 55 _v6)) (_m 55 _v8)) (_m 18 _v4)) (_m 55 (_n 0))) (_m 14 _v10)) (_m 3 _v7)) (_m 1 _v12))))) (_L (_p _v6)))) (_B 12 (_B 11 (_L _cqd9c_2) (_L _cqd9c_0)) (_B 13 (_L (_p _v7)) (_L _cqd9c_12))))) (_B 21 (_B 17 (_B 15 (_L _cqd9c_3) (_B 16 (_L _cqd9c_4) (_L _cqd9c_5))) (_B 19 (_B 18 (_L _cqd9c_6) (_L (_p (_s (_a _v2 _v6) _v3)))) (_B 20 (_L (_p _v12)) (_L (_p _v2))))) (_B 24 (_B 22 (_L _cqd9c_13) (_B 23 (_L _cqd9c_1) (_L (_p (_a _v1 _v6))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x114010a010f0218) (_J 21 (_J 0 (_V 13 0xe070d1613172d0a1b032d00030b3a151b061211030c01130108) (_J 0 (_J 1 (_V 13 _h3) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 13 (_x0 _h3 64 0xe000001250a3b1917140917)) (_V 14 _h4)))) (_J 2 (_J 13 (_V 10 _h5) (_C 11 0 (_V 4 0x10a010d010f021b) (_V 10 (_x2 _h5 113 0x3 16 0x590000000003)))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))) (_J 0 (_V 13 (_x0 _h3 44 0x2d02000013002500350a1a1e1714091700007)) (_J 0 (_J 1 (_V 13 _h3) (_J 1 (_V 3 0x20301000101) (_J 1 (_V 13 (_x0 _h3 64 0xe000001250a3b1917140917)) (_V 14 _h4)))) (_J 2 (_J 13 (_V 10 _h5) (_C 11 0 (_V 4 0x10a010d010f021b) (_V 10 (_x2 _h5 113 0x3 16 0x590000000003)))) (_J 2 (_V 3 0x10301020100) (_V 3 0x10301020119))))))) 24 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F.1 F.2) G (_2 H K) (_2 L M) (_2 N O) P.1 (_2 P.2 Q) (_2 T U) (_2 W b) d (_2 j n) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide+kernel)
private theorem uB8K(C:EdgeCore70 i v k r e w g a c x D h)(E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128)(T:0<=fund)(F:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain⟨G,U,H,V,W,b,d,K,f,L,M,N,j⟩:=C
 obtain⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-128/\0<=128-h:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear*-hn;omega
 linarith only[S,F,G,M,N,B,O,H,P,Q,K,L]
private theorem uB8L(d:EdgeCore70 i v k r e w g a c x D h)(f:EdgeCase270 i v k r e w g a c x D h)
 (W:h=128)(P:0<=fund)(M:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain⟨K,n,L,o,j,N,p,O,l,T,C,q,b⟩:=d
 obtain⟨U,E,s,Q,A,t,u,y,z,Ua,Ub,m,H,Uc,Ud,Ue,Uf,B⟩:=f
 have F:0<=h-128/\0<=128-h:=by clear*-W;omega
 have hg:0<g:=by clear*-U W;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear*-hn;omega
 exact _go 23 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L fund) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqd9c_14) (_B 2 (_L _cqd9c_15) (_L (_p _v7)))) (_B 4 (_L (_p (_s _v5 _v8))) (_B 5 (_L (_p (_s _v0 (_n 128)))) (_L (_p (_s (_n 128) _v0)))))) (_B 9 (_B 7 (_L _cqd9c_23) (_B 8 (_L _cqd9c_16) (_L (_p _v6)))) (_B 10 (_L _cqd9c_0) (_B 11 (_L _cqd9c_5) (_L (_p _v2)))))) (_B 18 (_B 15 (_B 13 (_L _cqd9c_1) (_B 14 (_L (_p _v12)) (_L _cqd9c_7))) (_B 16 (_L (_p _v10)) (_B 17 (_L _cqd9c_8) (_L _cqd9c_3)))) (_B 21 (_B 19 (_L _cqd9c_4) (_B 20 (_L _cqd9c_2) (_L (_p _v13)))) (_B 23 (_B 22 (_L (_p (_a (_s _v1 _v2) _v3))) (_L (_p (_s (_s _v2 _v3) _v1)))) (_B 24 (_L _0) (_L _0)))))) (_C 2 172 (_J 1 (_J 0 (_V 12 _h6) (_J 0 (_V 3 0x40401010100) (_V 12 (_x0 _h6 81 0x16000b8307870c048007)))) (_J 1 (_C 11 (-1) (_V 4 0x10b011301120218) (_J 0 (_V 12 _h6) (_J 0 (_V 10 0x12010d000e0e37032d1103023708010d5a180106) (_V 12 0x40c200b1e0405010d071d090e000a0303021c08010a0106)))) (_J 1 (_V 14 0x1b2028f0fbd0a5015cc28c3d410a103ef428108b80a1c29f829604d80a0c6c7829001740a09bc34349c2970d0a7c06) (_V 11 0xe0f8004520112072d090a039b100302010d37170106)))) (_V 11 0x50f240512072d09090e0a0303025208010d1b170106)) 23 (_6 A (_2 B C) E (_2 F.1 F.2) G (_2 H K) L (_2 M N) O (_2 P Q) T (_2 U b.1) b.2 (_2 j l) (_2 m.1 m.2) (_2 _r0 _r0)) (by decide+kernel)
private theorem uB8M(f:EdgeCore70 i v k r e w g a c x D h)(j:EdgeCase370 i v k r e w g a c x D h)
 (U:h=128)(G:0<=fund)(O:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain⟨V,l,W,P,m,n,o,H,K,L,B,M,p⟩:=f
 obtain⟨N,b,q,d,s,A,t,u,y,z,Ua,C,Q,S,E⟩:=j
 have T:0<=h-128/\0<=128-h:=by clear*-U;omega
 have hg:0<g:=by clear*-N U;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear*-hn;omega
 exact _go 25 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L (0:ℤ))) (_B 13 (_L fund) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L _cqd9c_17) (_L (_p _v7))) (_B 3 (_L _cqd9c_18) (_B 4 (_L _cqd9c_19) (_L _cqd9c_24)))) (_B 8 (_B 6 (_L _cqd9c_23) (_B 7 (_L (_p _v12)) (_L _cqd9c_1))) (_B 9 (_L (_p _v13)) (_B 10 (_L (_p _v10)) (_L _cqd9c_6))))) (_B 17 (_B 14 (_B 12 (_L _cqd9c_8) (_B 13 (_L _cqd9c_5) (_L (_p _v5)))) (_B 15 (_L _cqd9c_20) (_B 16 (_L _cqd9c_21) (_L (_p (_s _v0 (_n 128))))))) (_B 20 (_B 18 (_L (_p (_s (_n 128) _v0))) (_B 19 (_L (_p _v6)) (_L _cqd9c_0))) (_B 21 (_L (_p (_s _v5 _v8))) (_B 22 (_L _cqd9c_7) (_L _0)))))) (_J 0 (_V 14 0x9b2828807580a1c705828d84b80a400d5c28f16170a389b2828224640a0077e029526880a2819b02814e0601d60a300890285) (_J 0 (_V 14 0x77e028926ca0a201d602871c160a3466c029003570a3c585c28e26ca0a089a20280066c0a2c19b02814e0601d60a300890285) (_J 0 (_J 4 (_V 13 0xe091b08090709041b0212000a141b0b120a03011c1201060105) (_V 13 0xe0909071b041b02091312000a141b0b120a0301251201060105)) (_V 14 0x5f09e908ee0d015e0a40b03f043ba408d44de001cc54043828a2d010f0c0f05)))) 22 (_6 A B C.1 (_2 C.2 E) F (_2 G H) K (_2 L M) N (_2 O P) Q (_2 S T.1) T.2 (_2 V W) b (_2 d _r0)) (by decide+kernel)
theorem uB8I(height:h=128):ux9.Good72 1 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8J base cur height pos floor
 ·exact uB8K base cur height pos floor
 ·exact uB8L base cur height pos floor
 ·exact uB8M base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row12_94
end
section
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux7:EdgeRate70:=⟨20,67,-87,-53,103,-103,36,51,26,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB75(n:EdgeCore70 i v k r e w g a c x D h)(o:EdgeCase070 i v k r e w g a c x D h)
 (l:h=4)(q:0<=fund)(s:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain⟨H,t,P,u,K,m,p,b,y,F,M,N,O⟩:=n
 obtain⟨E,d,W,A,V,z,Q,B,C,S⟩:=o
 have L:0<=h-4/\0<=4-h:=by clear*-l;omega
 have hg:¬0<g:=by clear*-E l;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x):=by clear*-hn;omega
 exact _go 15 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 4 (_L w) (_B 5 (_L D) (_L e)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L v))) (_B 10 (_L g) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqd9c_12) (_B 2 (_L _cqd9c_10) (_L _cqd9c_22))) (_B 5 (_B 4 (_L (_p _v9)) (_L (_p (_g _v9)))) (_B 6 (_L (_p _v10)) (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 20 _v1) (_m 67 _v2)) (_m 87 _v5)) (_m 53 _v9)) (_m 103 _v6)) (_m 103 _v8)) (_m 36 _v4)) (_m 51 (_n 0))) (_m 26 _v10)) (_m 4 _v7)))))))) (_B 10 (_B 8 (_L (_p _v6)) (_B 9 (_L _cqd9c_2) (_L (_p (_s _v0 (_n 4)))))) (_B 12 (_B 11 (_L (_p (_s (_n 4) _v0))) (_L (_p _v7))) (_B 13 (_L _cqd9c_6) (_L _cqd9c_3))))) (_B 21 (_B 17 (_B 15 (_L _cqd9c_4) (_B 16 (_L _cqd9c_0) (_L (_al (_p (_s _v2 (_n 2))) (_al (_p (_g _v2)) (_al (_p (_s _v3 (_n 2))) (_p (_g _v3)))))))) (_B 19 (_B 18 (_L _cqd9c_9) (_L (_al (_p (_g _v8)) (_al (_p _v3) (_p (_s (_a _v1 _v3) (_n 1))))))) (_B 20 (_L _cqd9c_13) (_L _cqd9c_1)))) (_B 25 (_B 23 (_B 22 (_L (_p (_s (_a _v2 _v6) _v3))) (_L (_p _v2))) (_B 24 (_L (_p (_a _v1 _v6))) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x1160108010e0218) (_J 2 (_J 19 (_V 12 0x82057714c51701b30a226c24053c282270f01c60a4c0424284b40c140b0506) (_J 18 (_V 12 0x13814505004142885d09c902e512dd139f046c0c0c0bf9070306) (_J 18 (_V 12 0x68056714015c0a21f0240430282e5128e13d404900c100b67070406) (_V 12 0x4e05141401050a217427240b943f744a7c11b030302c07782870306)))) (_J 2 (_C 1 8 (_J 1 (_J 0 (_V 13 0x1a051408140914022401670014153504430d040b530786180106) (_V 12 0x1a055708140914022401670f141a57003504040bce070106)) (_J 1 (_V 3 0x20901020101) (_J 1 (_V 13 0x681450200918289ce01670fce153504430d240c040bba1986180106) (_J 0 (_J 16 (_V 11 0x1a055708140204014310670014153504240c53070106) (_J 16 (_V 12 0x1a05140204011410670014153504570d240c5307ae180106) (_J 16 (_V 11 0x1a055708140204014310670057153504240c10070106) (_V 11 0x1a0514020401141067003504570d240c6707ae180106)))) (_C 11 0 (_V 4 0x1080100010e021b) (_V 11 0x1a0514020401670f141a3504570d240cce07ae1b0106)))))) (_J 0 (_V 12 0x1a051408240a67003504430d240c040b6707141986180106) (_J 1 (_V 10 0x1a0557082401670f43003504040bce0714190106) (_J 1 (_V 3 0x20901020101) (_J 1 (_V 12 0x1a05570818091401670f141a57003504240c040bce070106) (_V 11 0x1a055708140a0401670f43003504240cce0714190106)))))) (_J 17 (_C 1 0 (_V 12 0x68056714171690116702d404015c0a34402d9c1f94680ae02980406) (_J 0 (_V 11 0x1a051408241167003504430d040b6707141a86180106) (_C 11 0 (_V 4 0x1080100010e021c) (_V 11 0x1a0524111402670f141b3504570d040bce07ae1c0106)))) (_J 17 (_V 3 0x10901110102) (_V 3 0x10901110119)))))) 24 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O.1) O.2 (_2 P Q) (_2 S V) (_2 W b) (_2 d m) (_2 p _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide+kernel)
private theorem uB76(N:EdgeCore70 i v k r e w g a c x D h)(O:EdgeCase170 i v k r e w g a c x D h)
 (C:h=4)(V:0<=fund)(W:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain⟨E,b,P,d,F,f,Q,S,j,G,H,K,l⟩:=N
 obtain⟨B,T,m,n,o,p,q,s,t,u,y,U,A,z,Ua,Ub⟩:=O
 have L:0<=h-4/\0<=4-h:=by clear*-C;omega
 have hg:0<g:=by clear*-B C;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear*-hn;omega
 obtain A|A:=A
 ·linarith only[M,E,H,K,B,T,U,A,L,F,S,G]
 ·linarith only[M,E,H,K,B,P,A,L,F,Q,G]
private theorem uB77(u:EdgeCore70 i v k r e w g a c x D h)(y:EdgeCase270 i v k r e w g a c x D h)
 (s:h=4)(z:0<=fund)(Ua:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain⟨G,t,N,Ub,M,o,Uc,K,n,b,E,Ud,L⟩:=u
 obtain⟨U,V,d,P,A,Ue,Uf,Ug,Uh,Ui,Uj,H,O,S,W,Uk,f,B⟩:=y
 have C:0<=h-4/\0<=4-h:=by clear*-s;omega
 have hg:0<g:=by clear*-U s;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear*-hn;omega
 exact _go 16 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cqd9c_14) (_L _cqd9c_15)) (_B 3 (_L (_p (_s _v0 (_n 4)))) (_L (_p (_s (_n 4) _v0))))) (_B 6 (_B 5 (_L (_p _v7)) (_L _cqd9c_25)) (_B 7 (_L (_p _v6)) (_L (_p (_a (_s _v1 _v2) _v3)))))) (_B 12 (_B 10 (_B 9 (_L (_p (_s (_s _v2 _v3) _v1))) (_L _cqd9c_1)) (_B 11 (_L _cqd9c_3) (_L _cqd9c_4))) (_B 14 (_B 13 (_L _cqd9c_2) (_L _cqd9c_0)) (_B 15 (_L _cqd9c_16) (_L _cqd9c_7))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_al (_p (_s _v4 _v9)) (_p (_s (_a _v2 _v6) _v0)))) (_L _cqd9c_8)) (_B 19 (_L (_p (_s _v5 _v8))) (_L (_al (_p (_g _v8)) (_p (_s _v2 (_n 2))))))) (_B 22 (_B 21 (_L (_p _v10)) (_L _cqd9c_26)) (_B 23 (_L (_al (_p (_s _v9 (_m 8 _v0))) (_p (_s _v4 (_m 2 _v0))))) (_L (_p _v13))))) (_B 28 (_B 26 (_B 25 (_L (_p _v2)) (_L (_p _v8))) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_C 11 (-1) (_V 4 0x118010c010b021a) (_J 16 (_J 1 (_J 0 (_J 19 (_V 13 _h7) (_V 12 _h8)) (_J 0 (_V 3 0x40201010100) (_V 13 _h9))) (_J 1 (_J 19 (_J 0 (_V 13 _h7) (_J 0 (_V 13 (_x2 _h7 105 0x3a0000004489448e800025 42 0x1d)) (_V 13 (_x0 _h7 40 0x2500ae00fe12891d45090f07000f0000000025)))) (_J 0 (_V 12 _h8) (_J 0 (_V 12 (_x0 _h8 87 0x588958818000000025)) (_V 12 (_x0 _h8 62 0xae00c612b1034517f10afe0d000f))))) (_J 1 (_V 13 0x20853745dac26d0300bf4282dd01b4107208570d01650a44501004642860505) (_V 12 0x4e1414096c0cee02dd016c101407e50d01870a44301004042860305)))) (_C 11 1 (_J 1 (_J 0 (_V 13 _ha) (_J 0 (_V 3 0x40201010100) (_V 12 0x14096c0c01490a086c05c441b038501f94353800301004042860305))) (_J 1 (_J 0 (_V 13 _ha) (_J 0 (_V 12 0x5024054428ce9026c01dd10140751004e0fe5120c041c060305) (_V 12 0x14096c0c012e0a086c0630414438501f94353800301004042860305))) (_J 1 (_V 14 0x2d85005c8297aa09025d0a30157828201720a07f03b2020a43409b429101610a2c70100b0829b0705) (_V 8 _hb)))) (_C 3 5 (_J 22 (_J 0 (_V 13 _hc) (_J 0 (_V 3 0x40201160100) (_V 13 (_x0 _hc 110 0xd40077187809f40afb0d000f)))) (_C 1 4 (_C 8 0 (_J 1 (_V 13 _hd) (_J 1 (_J 21 (_V 13 (_x0 _hd 97 0xf08b48f3c04ad042a8d)) (_V 13 (_x0 _hd 97 0x1300bb803a003c04ad040f8d))) (_J 1 (_V 13 0x20853745dac26d0300654282dd01b4167208b1111404c206571e0505) (_V 12 0x1a14240c22023301240e1407551104041006671e141c0105)))) (_C 10 7 (_C 11 3 (_J 1 (_V 4 0x4020101010f011f) (_J 1 (_V 13 0x14090c026c011407740d9f0f7112dd0a0c04016d0a19447c06e829b0305) (_J 1 (_V 13 0xd01401730a5f3824048028c02df0a0805cc28101200a5a942004f82912004ce06571d0805) (_V 8 (_x0 _hb 0 0x7003b))))) (_V 8 0x1090107030d0112010a081e031d0220)) (_J 0 (_V 13 (_x2 _h9 96 0xd400770f78090f07000f 16 0x1)) (_J 0 (_V 13 (_x2 _hc 190 0xc001 32 0xa0012c75d061f43835a42dd0c99)) (_V 13 (_x2 _hc 203 0x3 94 0x55004b1d1e03)))))) (_C 8 0 (_J 1 (_V 12 0x50c20030901240e1a0f1f0a04044306671e141d3e1b0105) (_J 1 (_V 12 0x2e03090104101b0e1a0f240a04044806671e141d481b0105) (_J 1 (_V 13 0x20853745dac26d0300654282dd01b4167208b1111404c206571e0505) (_V 11 0x1a14240c06031f01240e2d1104042406671e141d0105)))) (_C 11 3 (_J 1 (_J 0 (_V 12 0x50c0402240e670d09001a0f1f0a0404aa06141d3e1b0105) (_J 0 (_V 3 0x40201010100) (_V 13 (_x0 _hc 110 0xd400770f7809f40afb0d000f)))) (_J 1 (_J 0 (_V 12 0x50c0402240e670d09001a0f1f0a0404aa06141d3e1b0105) (_J 0 (_V 12 0x4022401480d1b001a0f1f12430a0404af06141d861b0105) (_V 13 0x1409a2021b01510e1407c50d4e0020128c0a0c04016d0a18046029b0305))) (_J 1 (_V 14 0x1a053945d9c279c300924282e50190167e08f611570b10046706ae1f0405) (_V 8 (_x0 _hb 0 0x3060305))))) (_J 21 (_V 13 (_x2 _h9 96 0xb801770f78095a085515 16 0x5)) (_V 12 0x8c032416480d1a0f1b151f12430a0404af06861f141d0105)))))) (_V 12 0x12143309480c8803480e3e08130d220f08041119711c0205))))) 26 (_6 (_2 A B) (_2 C.1 C.2) (_2 E F) (_2 G H.1) (_2 H.2 K) (_2 L.1 L.2) (_2 M N) (_2 O P) (_2 S U) (_2 V W) (_2 b d) (_2 f n) (_2 o t) (_2 _r0 _r0) (_2 _r0 _r0) (_q _r0 _r0 _r0)) (by decide+kernel)
private theorem uB78(n:EdgeCore70 i v k r e w g a c x D h)(o:EdgeCase370 i v k r e w g a c x D h)
 (l:h=4)(q:0<=fund)(s:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain⟨N,m,U,t,H,u,y,K,L,S,E,M,j⟩:=n
 obtain⟨O,p,V,T,z,B,Ua,Ub,Uc,Ud,A,F,b,f,d⟩:=o
 have C:0<=h-4/\0<=4-h:=by clear*-l;omega
 have hg:0<g:=by clear*-O l;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear*-hn;omega
 exact _go 18 (_B 7 (_B 3 (_B 1 (_L h) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L D)) (_B 6 (_L e) (_L i)))) (_B 10 (_B 8 (_L x) (_B 9 (_L v) (_L g))) (_B 12 (_B 11 (_L c) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_al (_p (_s _v9 (_m 8 _v0))) (_al (_p _v4) (_al (_p (_s (_a (_s _v0 _v1) _v2) _v3)) (_p (_s (_a (_s _v1 _v2) _v3) (_m 5 _v0))))))) (_B 2 (_L _cqd9c_17) (_L (_p (_s _v0 (_n 4)))))) (_B 5 (_B 4 (_L (_p (_s (_n 4) _v0))) (_L (_p _v7))) (_B 6 (_L _cqd9c_18) (_L _cqd9c_19)))) (_B 10 (_B 8 (_L _cqd9c_25) (_B 9 (_L _cqd9c_2) (_L _cqd9c_1))) (_B 12 (_B 11 (_L (_p _v13)) (_L _cqd9c_6)) (_B 13 (_L (_p _v6)) (_L _cqd9c_8))))) (_B 21 (_B 17 (_B 15 (_L (_p _v10)) (_B 16 (_L _cqd9c_7) (_L _cqd9c_0))) (_B 19 (_B 18 (_L _cqd9c_26) (_L _cqd9c_20)) (_B 20 (_L _cqd9c_24) (_L _cqd9c_21)))) (_B 24 (_B 22 (_L _cqd9c_3) (_B 23 (_L _cqd9c_4) (_L (_p _v8)))) (_B 26 (_B 25 (_L (_p (_s _v5 _v8))) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 1 (_V 13 0x1760a29e024065828805100a083452f44805d828501740a0404e028f01b00a2cc01009b828c0c07) (_J 1 (_V 13 _he) (_J 1 (_C 2 11 (_C 6 0 (_V 9 0x30a01090e0203050201060d0417031a0519) (_J 0 (_V 13 0xe50a67099008064a0a0b941405782807e01680f900b1004671a57190407) (_J 0 (_V 13 (_x2 _he 78 0x1 17 0xb)) (_J 0 (_V 13 0x1a03b94299c2640200b28282e5057e00f60d900b1004671a57190407) (_C 3 21 (_V 13 0x68395c2890200890282570514006710790d240b04046b1bce1a0107) (_V 7 0x1090a03031002010717031b0219)))))) (_J 0 (_V 13 _hf) (_J 0 (_V 13 0x680e6f0a2c0990083b126f05900008010a0d1004dd0c1f190407) (_J 0 (_V 13 (_x0 _hf 79 0x6e8431996010d4426d15b9361670fc2928812889981)) (_J 17 (_V 13 (_x0 _hf 79 0xac46f001bc9d926a04f)) (_C 11 5 (_V 4 0x1080116021a0119) (_J 19 (_V 13 0x50240a10283e51314004e0f51116c156c0b0c04f90cd81a71190307) (_V 14 0x4d0283141b1406140020101a0f431147186b15240b0404870cd61a0107)))))))) (_V 13 0x270380c8828a04220a2020402827714039f0a480c8828502d00a040c3028f05100a2e4010222828c2407)))) 25 (_6 A (_2 B C.1) (_2 C.2 E) (_2 F.1 F.2) G (_2 H K) (_2 L M) (_2 N O) S (_2 T U) (_2 V b) (_2 d f) j.1 (_2 j.2 m) (_2 p _r0) (_2 _r0 _r0)) (by decide+kernel)
theorem uB74(height:h=4):ux7.Good72 0 h:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB75 base cur height pos floor
 ·exact uB76 base cur height pos floor
 ·exact uB77 base cur height pos floor
 ·exact uB78 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end
