import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8:Prop}(x1:a1)(x2:a2)(x3:a3)(x4:a4)(x5:a5)(x6:a6)(x7:a7)(x8:a8)(y1:b1)(y2:b2)(y3:b3)(y4:b4)(y5:b5)(y6:b6)(y7:b7)(y8:b8):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 y1 y2 y3 y4 y5 y6 y7 y8)
private def _x0(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2(a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x1ad00a08103c29023c40a24103c281081b0a397f3028035a30a19607428306180a2ac0e82980307
private def _h1:=0x103c28450020a4430084f6428123c40a20103c28608f10a006b4028d4bf30a2818602850309
private def _h2:=0x50020a2c85bc2867e950a3c070cf438350020a25cd3c28050020a1cba4c2822cb00a34ee702880a280a046c1828e0505
private def _h3:=0x290b1104f6060c0c29093e05180019100f0e1e080a0127030502
private def _h4:=0x1c10282031e0a040c782851be70a000c782910e070a105c2c289095a0a30063c28d16eb0a20b8582970107
private def _h5:=0x7040a085c2c28b031e0a18063c28113ed0a146f9c280031e0a44381c284095a0a305bac2880107
private def _h6:=0x10a0a042e74291040603d20a2c2568290010a0a10095c28307040a344fb428a018f0a0836442890108
private def _h7:=0x10a0a0453dc291095a0a000f4828b010a0a101c1028d07030a304fb428a018f0a085bac2890108
private def _h8:=0x1c10292010a0a045ce828614f70a00256828e010a0a100f4828f13ed0a289504293018f0a0817182890108
private def _h9:=0x3ee50a2068a428740c20a2c058c683893ee50a0d6aec28024bc0a048c5029022df0a38bb0828c07cb0a08cec82860505
private def _ha:=0x7040a342ba428804ad0a1c2ae828b0ae90a0c2568280063c0a0424cc28e07cb0a3c063c2820c020a180b202990105
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqdad_0:_F:=(_p (_s _v0 (_n 16)))
private abbrev _cqdad_1:_F:=(_p (_s (_n 16) _v0))
private abbrev _cqdad_2:_F:=(_p (_s (_s (_n 1) _v6) _v3))
private abbrev _cqdad_3:_F:=(_p (_a (_s (_s (_m 2 _v5) _v1) (_m 4 _v3)) (_m 3 _v6)))
private abbrev _cqdad_4:_F:=(_p (_s (_s _v2 _v4) (_m 2 _v11)))
private abbrev _cqdad_5:_F:=(_p (_s (_a (_m 2 _v11) _v4) _v2))
private abbrev _cqdad_6:_F:=(_p (_s (_n 1) _v4))
private abbrev _cqdad_7:_F:=(_p (_a _v8 _v0))
private abbrev _cqdad_8:_F:=(_p (_s _v4 _v3))
private abbrev _cqdad_9:_F:=(_p (_a (_s _v10 _v9) (_m 4 _v0)))
private abbrev _cqdad_10:_F:=(_p (_s _v9 (_m 4 _v0)))
private abbrev _cqdad_11:_F:=(_al (_p (_s _v9 (_m 8 _v0))) (_p (_s (_m 4 _v0) _v9)))
private abbrev _cqdad_12:_F:=(_al (_p (_g _v3)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v1))))
private abbrev _cqdad_13:_F:=(_al (_p (_s (_s (_s _v2 _v1) _v5) _v0)) (_al (_p (_s (_a (_s _v5 _v2) _v1) _v0)) (_bo (_p (_a (_s _v5 _v2) _v1)) (_p (_s (_s _v2 _v1) _v5)))))
private abbrev _cqdad_14:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v2 _v1) _v5) _v0)) (_p (_s (_a (_s _v5 _v2) _v1) _v0))))
private abbrev _cqdad_15:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v2 _v1) _v5) _v0)) (_al (_p (_s (_a (_s _v5 _v2) _v1) (_m 3 _v0))) (_p (_s _v7 (_m 4 _v0))))))
private abbrev _cqdad_16:_F:=(_al (_p (_s _v2 (_n 2))) (_al (_p (_g _v2)) (_al (_p (_s _v1 (_n 2))) (_p (_g _v1)))))
private abbrev _cqdad_17:_F:=(_al (_p _v1) (_p (_a _v5 _v1)))
private abbrev _cqdad_18:_F:=(_al (_p (_s _v9 (_m 12 _v0))) (_al (_p (_s (_m 4 _v0) _v9)) (_p (_s _v10 _v9))))
private abbrev _cqdad_19:_F:=(_al (_p (_s _v8 _v9)) (_p (_s (_a _v2 _v6) _v0)))
private abbrev _cqdad_20:_F:=(_al (_p (_s _v9 (_m 8 _v0))) (_al (_p (_s _v8 (_m 6 _v0))) (_al (_p (_a (_a (_s (_s (_m 3 _v0) _v12) (_m 2 _v9)) _v1) _v2)) (_p (_a (_a (_s (_m 6 _v0) (_m 2 _v9)) _v2) _v6)))))
private abbrev _cqdad_21:_F:=(_p (_a (_a (_s _v8 _v9) _v2) _v6))
private abbrev _cqdad_22:_F:=(_al (_p (_s _v9 (_m 8 _v0))) (_al (_p _v8) (_al (_p (_s (_a (_s _v0 _v5) _v2) _v1)) (_p (_s (_a (_s _v5 _v2) _v1) (_m 5 _v0))))))
private abbrev _cqdad_23:_F:=(_al (_p (_s _v9 (_m 8 _v0))) (_al (_p _v8) (_al (_p (_s (_a (_s (_m 5 _v0) _v5) _v2) _v1)) (_p (_s (_a (_s _v5 _v2) _v1) (_m 9 _v0))))))
private abbrev _cqdad_24:_F:=(_p (_a (_s (_s _v1 (_m 2 _v9)) _v12) _v2))
private abbrev _cqdad_25:_F:=(_p (_s (_s (_a (_m 2 _v9) _v12) _v2) _v1))
private abbrev _cqdad_26:_F:=(_al (_p (_g _v3)) (_bo (_p (_s _v12 (_n 1))) (_p (_s (_n 1) _v12))))
private abbrev _cqdad_27:_F:=(_p (_s (_s (_a (_m 2 _v2) _v6) (_m 4 _v3)) _v1))
private abbrev _cqdad_28:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v9) (_m 4 _v2)) (_m 2 _v4)) (_m 5 _v6)) (_n 2)) (_m 5 _v1)))
private abbrev _cqdad_29:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 1039 _v5) (_m 6481 _v2)) (_m 7519 _v4)) (_m 4577 _v9)) (_m 1039 _v6)) (_m 9560 _v3)) (_m 3052 _v8)) (_m 14000 _v4)) (_m 2288 _v10)) (_m 520 _v7))))
private abbrev _cqdad_30:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 2 _v5) (_m 13 _v2)) (_m 15 _v4)) (_m 9 _v9)) (_m 18 _v6)) (_m 19 _v3)) (_m 6 _v8)) (_m 18 _v4)) (_m 5 _v10)) (_m 2 _v7))))
private abbrev _cqdad_31:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 798 _v5) (_m 5101 _v2)) (_m 5899 _v4)) (_m 3591 _v9)) (_m 6665 _v6)) (_m 7143 _v3)) (_m 2394 _v8)) (_m 11000 _v4)) (_m 1796 _v10)) (_m 399 _v7))))
section ProofsMoreEdge72row5_72345
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur2:EdgeRate70:=⟨1039,6481,-7519,-4577,1039,-9560,3052,14000,2288,520⟩
private theorem uDPJ(j:EdgeCore70 i v k r e w g a c x D h)(l:EdgeCase070 i v k r e w g a c x D h)
 (p:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain⟨U,m,Q,q,H,n,o,S,s,C,L,V,E⟩:=j
 obtain⟨F,d,W,A,t,u,O,M,B,K⟩:=l
 have N:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x):=by clear*-hn;omega
 exact _go 22 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 10 (_L g) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqdad_12) (_B 2 (_L _cqdad_13) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cqdad_4) (_L _cqdad_5)) (_B 6 (_L (_p _v9)) (_L (_p (_g _v9)))))) (_B 10 (_B 8 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 1039 _v5) (_m 6481 _v2)) (_m 7519 _v4)) (_m 4577 _v9)) (_m 1039 _v6)) (_m 9560 _v3)) (_m 3052 _v8)) (_m 14000 (_n 0))) (_m 2288 _v10)) (_m 520 _v7))))) (_B 9 (_L _cqdad_6) (_L _cqdad_14))) (_B 12 (_B 11 (_L (_p _v7)) (_L _cqdad_15)) (_B 13 (_L _cqdad_0) (_L _cqdad_1))))) (_B 21 (_B 17 (_B 15 (_L _cqdad_16) (_B 16 (_L _cqdad_2) (_L _cqdad_3))) (_B 19 (_B 18 (_L (_p _v6)) (_L _cqdad_7)) (_B 20 (_L _cqdad_17) (_L (_p (_s (_a _v2 _v6) _v1)))))) (_B 25 (_B 23 (_B 22 (_L (_p _v3)) (_L (_p _v2))) (_B 24 (_L (_p (_a _v5 _v6))) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x116010801040218) (_J 1 (_J 19 (_V 12 0xb2c02820c070a41eb4829792db0a210be428c7e950a062a7028f8a9c0a4d65942863b9c0a4828a028a0507) (_V 12 0x6b40282040f0a416074288282f0a312fcc2815fcc0a3d400829335a30a188f1029206180a297f302910307)) (_J 1 (_J 11 (_V 13 0x8f00a081038288040f0a30103c2810bec0a2c956028f040f0a50478428619510a0c082028a25580a44ca882980107) (_J 11 (_V 3 0x20c0101010b) (_J 11 (_J 0 (_V 12 0x8f00a081038288410c040f0a2c9560280040f0a50478428619510a0c2fb029202080a28ca882980107) (_C 11 0 (_V 4 0x10801000104021a) (_V 13 0x8f00a090430103c28b25580a3c103c299010011e10a18757c2830bec0a48082028a29670a44eaf829a0107))) (_J 0 (_V 12 0x8f00a081038288430c040f0a04082028b25580a00103c29411e10a1865442830bec0a48ca882980107) (_C 11 0 (_V 4 0x10801000104021a) (_V 13 0x8f00a090c30103c28102080a2c956028f040f0a64040047842861d5f0a0c2fb029229670a44eaf829a0107)))))) (_J 9 (_C 5 0 (_J 0 (_J 14 (_V 10 0x6b40282040f0a41607428823c40a24103c28150020a397f3028035a30a18186028a0307) (_J 14 (_V 11 _h0) (_J 14 (_V 11 0x8f00a083ac02901d5f0a202fb028919510a64a00428f28010a38478428602080a28f5a42950107) (_V 12 (_x0 (_xL _h0 30 240 0x825) 0 0xb821000accf42980307))))) (_V 4 0x101011b0100011a)) (_J 0 (_V 11 0x8f00a0810382880bec0a24956028011e10a18654428302080a28103c291040f0a68ca882980107) (_C 11 0 (_V 4 0x10801000104021c) (_V 12 0x11e00a0804405f60289081c0a052ab028f081b0a6c8f082863abe0a0c104028a52c70a45d5f029c0207)))) (_J 9 (_V 3 0x10c01090101) (_V 3 0x10c01090119)))))) 24 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F.1 F.2) G (_2 H K) (_2 L M) (_2 N.1 N.2) O (_2 Q S) (_2 U V) (_2 W d) (_2 m n) (_2 o _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide+kernel)
private theorem uDPK(A:EdgeCore70 i v k r e w g a c x D h)(B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear*-hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDPL(b:EdgeCore70 i v k r e w g a c x D h)(d:EdgeCase270 i v k r e w g a c x D h)
 (m:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain⟨U,f,N,Q,j,T,n,E,l,V,F,o,p⟩:=b
 obtain⟨W,L,P,O,A,q,s,t,u,y,z,G,S,H,B,Ua,Ub,M⟩:=d
 have C:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear*-hn;omega
 exact _go 22 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqdad_18) (_B 2 (_L (_al (_p (_g _v3)) (_p (_s _v2 (_n 2))))) (_L _cqdad_0))) (_B 4 (_L _cqdad_1) (_B 5 (_L _cqdad_3) (_L (_p _v7))))) (_B 9 (_B 7 (_L (_p (_a (_s _v5 _v2) _v1))) (_B 8 (_L (_p (_s (_s _v2 _v1) _v5))) (_L _cqdad_19))) (_B 10 (_L _cqdad_29) (_B 11 (_L _cqdad_8) (_L _cqdad_20))))) (_B 18 (_B 15 (_B 13 (_L _cqdad_2) (_B 14 (_L _cqdad_9) (_L _cqdad_11))) (_B 16 (_L (_p _v4)) (_B 17 (_L _cqdad_21) (_L (_p _v2))))) (_B 21 (_B 19 (_L (_p _v6)) (_B 20 (_L (_p _v10)) (_L _cqdad_10))) (_B 22 (_L (_p _v3)) (_B 23 (_L _cqdad_6) (_L (_p _v12))))))) (_J 11 (_J 0 (_J 8 (_J 1 (_V 11 _h1) (_V 11 (_x2 _h1 210 0x10f6c007000043db 60 0x143f))) (_V 12 (_x2 _h1 137 0x81e14216250d1a6c70946933d1d14603a00893e5801ca81a005 60 0x4439))) (_J 0 (_V 3 0x402010b0100) (_V 12 (_x0 _h1 60 0x103c2842c3e1a79366528002b53a2470c800e0000006000000002b350030000000d77fb)))) (_J 11 (_J 14 (_J 0 (_J 8 (_J 1 (_V 11 _h1) (_V 12 (_x0 (_xL _h1 30 167 0x2e002d231d06603a00493e5801c2fac005) 0 0x43402920309))) (_V 12 (_x2 _h1 137 0x81e14216250d1a6c70946933d1d14603a00893e5801ca81a005 60 0x4439))) (_J 0 (_V 3 0x4020100010e) (_V 12 (_x0 _h1 60 0x103c2842c3e1a79366528005af3a34c07401127cb00389f2c00a12210000488400377fb)))) (_J 1 (_V 11 (_x0 _h1 76 0xc07400a301d0024000000012210034000c003)) (_V 12 0x40f0a1030088f1028b50020a04103c28613d90a306b4028d1ad30a392fcc28a06180a144f642920309))) (_J 11 (_V 13 0x2cb00a4cb0f829715830a1198482822c3e0a2dfa5428f3b9c0a405aec28767da0a30eacc2940a280a140cb82950509) (_V 12 0x6b40293040f0a1044002822c3e0a2cf0a428f23c40a40103c28650020a303f2828a469d0a5018602850309)))) 24 (_6 A (_2 B C.1) C.2 (_2 E F) G.1 (_2 G.2 H) K (_2 L M) N (_2 O P) Q (_2 S T) U (_2 V W) f (_2 j l)) (by decide+kernel)
private theorem uDPM(p:EdgeCore70 i v k r e w g a c x D h)(q:EdgeCase370 i v k r e w g a c x D h)
 (u:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain⟨s,S,H,T,t,y,z,G,M,U,B,K,d⟩:=p
 obtain⟨W,l,N,O,Ua,C,Ub,Uc,Ud,Ue,A,L,f,o,b⟩:=q
 have E:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear*-hn;omega
 exact _go 24 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cqdad_22) (_B 2 (_L (_p _v7)) (_L _cqdad_23))) (_B 5 (_B 4 (_L _cqdad_0) (_L _cqdad_1)) (_B 6 (_L _cqdad_29) (_L _cqdad_3)))) (_B 11 (_B 9 (_B 8 (_L _cqdad_2) (_L _cqdad_7)) (_B 10 (_L _cqdad_24) (_L _cqdad_25))) (_B 13 (_B 12 (_L (_p _v12)) (_L _cqdad_11)) (_B 14 (_L _cqdad_9) (_L (_p _v3)))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_p _v4)) (_L (_p _v10))) (_B 18 (_L _cqdad_10) (_L _cqdad_26))) (_B 21 (_B 20 (_L _cqdad_4) (_L _cqdad_5)) (_B 22 (_L _cqdad_27) (_L _cqdad_8)))) (_B 27 (_B 25 (_B 24 (_L _cqdad_28) (_L (_p _v6))) (_B 26 (_L _cqdad_6) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 2 (_V 13 0x48b00a2c30b4286a5d60a3f832028306f80a5c66ac29548b00a2522c02873fda0a08d68028d47880a2030c02810605) (_J 2 (_V 13 0x35a00a40eb0028b0c2d0a1a5f9828f28e80a0cba4c2953ac00a24eb0028747880a0828e82910c300a0516c028e0605) (_J 2 (_C 2 44 (_V 9 0x30b01060e030309030702020611070e051a) (_C 4 0 (_C 11 22 (_V 4 0x114021c011b011a) (_J 0 (_V 13 _h2) (_J 0 (_V 13 0x35a00a40d68c28b19ff0a1955d428f8a340a10d68c28947880a00d68c2871ba40a0909c42960c300a051a7c29a0605) (_J 0 (_V 13 0x3e900a417f3028b29670a1ac4dc28f7feb0a0d7f3028936650a017f3028742710a454dd02880e380a046c1829a0705) (_J 12 (_V 13 (_x0 _h2 106 0x234d001dfa440050223003d7ffc001)) (_V 12 0x103c2863c290a3f9814284040f0a006b4028d1ad30a317f3029650020a4c8f1028806180a06801029c0305)))))) (_J 0 (_V 13 (_x0 _h2 16 0x7f5637320a4cfc10a234d00248d340077e910014088c00f172c0014c6d0009112e003d964c015)) (_J 0 (_V 13 0x8f000a423c2028b2f2d0a1a4c4828442710a563c20289bec00a023c202871d6a0a0882002810195100e6d8ef029a1005) (_J 0 (_V 13 0x3e900a417f3028b29670a19ffac2835fcc0a24d9942805fcc0a1d09c429153740a2038e0281b1370a6c6c1829a0705) (_J 12 (_V 13 (_x0 _h2 16 0x7f5637320a4cfc10a0000003977700027cb20029777000e172c0014c6d0009112e003d964c015)) (_C 5 41 (_C 6 0 (_V 12 0x42c028610b00a0023c028d08f10a302fb028802080a0475a028e2e010a74b80429c19510a6ca80429a0105) (_C 5 40 (_V 12 0x42c028610b00a00b80428708f00a3423c428c0bec0a2008202814b690a38b80429e19510a6ca80429a0105) (_V 11 0x53700a10956028708f00a3423c428c0bec0a200820281040f0a78a59c29d19510a6c654429a0105))) (_J 18 (_V 13 0x11e00a40478428b713d0a112ac029211e10a24478428217d80a201040281081e0a6067fc29c32a20a6c3b8029a0205) (_C 11 22 (_V 9 0x219030301120109010202110214041e011c) (_V 12 0x103c286e6050a10103c2801ad00a346b4c28c5fcc0a59400829323c40a201860281a0040a78f0a429b0305)))))))))) (_V 13 0x1a270a40c70028b8ce70a3cc38c28307290a5c88f829531c00a24c700287144b0a084a2428d3b9c0a2028a02810505)))) 26 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) (_2 H K) (_2 L.1 L.2) (_2 M N) (_2 O S) (_2 T U) (_2 W b) (_2 d.1 d.2) (_2 f l) (_2 o s) (_2 t _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide+kernel)
theorem uAR6(height:h=16):ur2.Good h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPJ base cur height
 ·exact uDPK base cur height
 ·exact uDPL base cur height
 ·exact uDPM base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row5_72345
section ProofsTEdgeCost4x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDM4(j:EdgeCore70 i v k r e w g a c x D h)(l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain⟨H,o,V,p,M,f,m,d,q,C,K,N,L⟩:=j
 obtain⟨E,W,b,A,s,t,O,B,F,P⟩:=l
 have Q:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x):=by clear*-hn;omega
 exact _go 13 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 10 (_L g) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqdad_12) (_B 2 (_L _cqdad_15) (_L (_p _v10)))) (_B 5 (_B 4 (_L (_p _v9)) (_L (_p (_g _v9)))) (_B 6 (_L _cqdad_13) (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 2 _v5) (_m 13 _v2)) (_m 15 _v4)) (_m 9 _v9)) (_m 18 _v6)) (_m 19 _v3)) (_m 6 _v8)) (_m 18 (_n 0))) (_m 5 _v10)) (_m 2 _v7)))))))) (_B 10 (_B 8 (_L (_p _v6)) (_B 9 (_L (_p _v7)) (_L _cqdad_4))) (_B 12 (_B 11 (_L _cqdad_5) (_L _cqdad_6)) (_B 13 (_L _cqdad_7) (_L _cqdad_16))))) (_B 21 (_B 17 (_B 15 (_L _cqdad_14) (_B 16 (_L _cqdad_0) (_L _cqdad_1))) (_B 19 (_B 18 (_L _cqdad_2) (_L (_p (_s (_a _v2 _v6) _v1)))) (_B 20 (_L _cqdad_17) (_L _cqdad_3)))) (_B 24 (_B 22 (_L (_p _v2)) (_B 23 (_L (_p (_a _v5 _v6))) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010b010a0217) (_J 5 (_J 19 (_V 12 0x190216141f164b0b230f4105071157132d041e0c0a080506) (_V 12 0xf0202142d0b150f2705311129131b04120c060861070306)) (_J 5 (_J 1 (_V 13 0x502020b020f020506011311021209040d09020823071a170106) (_J 1 (_V 3 0x20f01050101) (_J 1 (_C 5 48 (_J 0 (_J 13 (_V 11 0x5020f0b02010d0d130002120904060c020810070106) (_J 13 (_V 12 0x5020201020d1300021209040f09060c020810071e170106) (_J 13 (_V 11 0x5020f0b02010d0d13000f120904060c020803070106) (_V 11 0x5020201020d130009040f09060c020812071e170106)))) (_V 5 0x30f0101011901000118)) (_J 0 (_V 12 0x502020b0610130009040d09060c0208120702181a170106) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 0x50202011311021909040f09060c020825071e1a0106)))) (_V 13 0x502020b040f020502011311021209040d09060c23071a170106)))) (_J 14 (_C 5 0 (_V 12 0x140213140b15180e130524043c0908080f07311978170406) (_J 0 (_V 11 0x502020b060e130009040d090208120702191a170106) (_C 11 0 (_V 4 0x10b0100010a021b) (_V 11 0x502060e02051311021a09040f09020825071e1b0106)))) (_J 14 (_V 3 0x10f010e0105) (_V 3 0x10f010e0118)))))) 23 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O) P (_2 Q.1 Q.2) (_2 V W) (_2 b d) f (_2 m _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide+kernel)
private theorem uDM5(A:EdgeCore70 i v k r e w g a c x D h)(B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear*-hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDM6(b:EdgeCore70 i v k r e w g a c x D h)(d:EdgeCase270 i v k r e w g a c x D h)
 (j:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear*-hn;omega
 exact _go 14 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L _cqdad_20) (_L _cqdad_18)) (_B 3 (_L (_p _v6)) (_B 4 (_L _cqdad_3) (_L (_p _v7))))) (_B 8 (_B 6 (_L _cqdad_8) (_B 7 (_L (_p (_a (_s _v5 _v2) _v1))) (_L (_p (_s (_s _v2 _v1) _v5))))) (_B 9 (_L _cqdad_0) (_B 10 (_L _cqdad_1) (_L _cqdad_30))))) (_B 17 (_B 14 (_B 12 (_L _cqdad_2) (_B 13 (_L _cqdad_21) (_L _cqdad_19))) (_B 15 (_L (_p _v2)) (_B 16 (_L _cqdad_9) (_L (_p _v10))))) (_B 20 (_B 18 (_L _cqdad_10) (_B 19 (_L _cqdad_4) (_L _cqdad_5))) (_B 21 (_L (_p _v12)) (_B 22 (_L _cqdad_6) (_L _0)))))) (_J 13 (_J 0 (_J 1 (_V 12 0x203170e0c08120c0206280b06010f0f090506044602030a) (_J 1 (_V 3 0x40801000101) (_V 12 0x203170e30080600120c0206280b0f01090506044602030a))) (_J 0 (_C 11 (-1) (_V 4 0x10e011501130216) (_J 1 (_V 13 0x2030c08120c0206110b06010f0f2005171206042f022e16030a) (_J 1 (_V 12 0x203010e120002060c010f0f31052812060430025016030a) (_V 12 0x2031d0e240806000c0c0206280b0f01090506044c02030a)))) (_J 0 (_V 13 0x191029141103910829001e0d18070c0b0f0543110a043302050a) (_V 12 0xf1002032e082900120d0206280b0905491106042f02030a)))) (_J 0 (_V 12 0x2030b080600170d120c0206280b0f0f090506042f02030a) (_J 0 (_V 12 0x203050806001d0d0c0c0206280b0f0f090506042f02030a) (_J 0 (_V 13 0x191017140b03370817001e0c0c07240b0f051f110a043f02050a) (_V 12 0xf1002030a081700120c0206280b0905251106042f02030a))))) 22 (_6 A B C (_2 E F) G (_2 H.1 H.2) K.1 (_2 K.2 L) M (_2 N O) P (_2 Q S) T (_2 V.1 V.2) W (_2 f _r0)) (by decide+kernel)
private theorem uDM7(j:EdgeCore70 i v k r e w g a c x D h)(l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain⟨E,m,n,T,p,q,s,F,M,O,B,K,f⟩:=j
 obtain⟨U,P,Q,S,t,A,u,y,z,Ua,G,L,V,b,N⟩:=l
 have H:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear*-hn;omega
 exact _go 15 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqdad_23) (_B 2 (_L (_p _v7)) (_L _cqdad_30))) (_B 4 (_L (_p _v6)) (_B 5 (_L _cqdad_3) (_L _cqdad_22)))) (_B 9 (_B 7 (_L _cqdad_0) (_B 8 (_L _cqdad_1) (_L _cqdad_7))) (_B 11 (_B 10 (_L _cqdad_24) (_L _cqdad_25)) (_B 12 (_L (_p _v12)) (_L _cqdad_26))))) (_B 20 (_B 16 (_B 14 (_L (_p _v10)) (_B 15 (_L _cqdad_8) (_L _cqdad_11))) (_B 18 (_B 17 (_L _cqdad_9) (_L (_p _v4))) (_B 19 (_L _cqdad_10) (_L _cqdad_27)))) (_B 23 (_B 21 (_L _cqdad_28) (_B 22 (_L _cqdad_4) (_L _cqdad_5))) (_B 25 (_B 24 (_L (_p _v3)) (_L _cqdad_2)) (_B 26 (_L _0) (_L _0)))))) (_J 0 (_V 13 0xf82c30109844042028601142d133e0948003c104808180182030c02) (_J 0 (_V 13 0x3c0d3e0b0c042611300601142d133e0948000c12180182030c02) (_J 0 (_J 12 (_C 2 44 (_V 13 0x50d100b06040311240610090a0017120608020105170d190102) (_J 5 (_V 13 _h3) (_J 5 (_V 13 0xf0d100b05040713100912050400090e05120601200305190302) (_J 5 (_V 13 (_x0 _h3 66 0xc018e03f9c09482894145c3000145878a87)) (_J 15 (_V 13 (_x0 _h3 80 0x26050110271f)) (_C 11 22 (_V 13 0x2047407310c02050f100c0f0916120806013003121a32190302) (_V 13 0x2040111740702050f100c0f310e2915120806013003521a0302))))))) (_V 13 0x190d11040207290c29090c1818000f0e25121e080a0133030502)) (_V 13 0x1e036682e084700182c52ac4e68252000f0436021200406982832402)))) 25 (_6 A (_2 B C) E (_2 F G) H.1 (_2 H.2 K) (_2 L.1 L.2) (_2 M N) O (_2 P Q) (_2 S T) (_2 U V) b (_2 f.1 f.2) (_2 m n) (_2 _r0 _r0)) (by decide+kernel)
theorem uB9U(height:h=16):uyM.Good h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDM4 base cur height
 ·exact uDM5 base cur height
 ·exact uDM6 base cur height
 ·exact uDM7 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur1:EdgeRate70:=⟨798,5101,-5899,-3591,6665,-7143,2394,11000,1796,399⟩
private theorem uDPF(j:EdgeCore70 i v k r e w g a c x D h)(l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x):=by clear*-hn;omega
 exact _go 21 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 10 (_L g) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqdad_12) (_B 2 (_L _cqdad_15) (_L (_p _v10)))) (_B 5 (_B 4 (_L (_p _v9)) (_L (_p (_g _v9)))) (_B 6 (_L _cqdad_16) (_L _cqdad_13)))) (_B 10 (_B 8 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 798 _v5) (_m 5101 _v2)) (_m 5899 _v4)) (_m 3591 _v9)) (_m 6665 _v6)) (_m 7143 _v3)) (_m 2394 _v8)) (_m 11000 (_n 0))) (_m 1796 _v10)) (_m 399 _v7))))) (_B 9 (_L (_p _v6)) (_L _cqdad_4))) (_B 12 (_B 11 (_L _cqdad_5) (_L _cqdad_6)) (_B 13 (_L _cqdad_7) (_L (_p _v7)))))) (_B 21 (_B 17 (_B 15 (_L _cqdad_0) (_B 16 (_L _cqdad_1) (_L _cqdad_14))) (_B 19 (_B 18 (_L (_p (_s (_a _v2 _v6) _v1))) (_L _cqdad_2)) (_B 20 (_L _cqdad_17) (_L _cqdad_3)))) (_B 24 (_B 22 (_L (_p _v2)) (_B 23 (_L (_p (_a _v5 _v6))) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 4 0x115010b010a0217) (_J 6 (_J 19 (_V 12 0x8c502821ee50a50d5b429673370a2cd37c28e63a10a183fbc29282860a4d188c2842ec20a301f2c28d0507) (_V 12 0x1c10282010a0a505c2c28b0a930a384fb428617bf0a4853dc2930e070a10256828c018f0a34baa82880107)) (_J 6 (_J 1 (_V 13 0x7040a080c7828b031e0a380c78286095a0a046f9c292031e0a44381c28413ed0a24063c28d32d20a209f682970107) (_J 1 (_V 3 0x20e01060101) (_J 1 (_C 5 48 (_J 0 (_J 5 (_V 11 0x7040a085c2c28b031e0a044fb42851be70a000c782910e070a10256828c018f0a345bac2880107) (_J 5 (_V 12 _h4) (_J 5 (_V 11 0x7040a085c2c28b031e0a044fb42851be70a005c2c2910e070a10256828c018f0a340bf82880107) (_V 11 (_x2 _h4 196 0x1c10282041a000c000000418f9001463e4011 61 0x671))))) (_V 5 0x30e0101011901000118)) (_J 0 (_V 12 (_x0 _h4 32 0x28291000a0000000034640151dea0034794400508d500046e1800515f50040273)) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 (_x2 _h4 199 0x382050408340018000000800000090000001 16 0x231b0000000000d))))) (_C 5 16 (_J 0 (_J 5 (_V 11 _h5) (_J 5 (_V 12 (_x0 _h4 76 0x1c0a4400418f9001463e40110d190054643000d1e5100142354001)) (_J 5 (_V 11 (_x2 _h5 120 0x1415 30 0x1415)) (_V 11 (_x0 (_xR _h4 30 166 0x1c0a4400418f9001463e4011) 0 0x1b860014e3f401f2f11))))) (_V 5 0x10e0106011901000118)) (_J 0 (_V 12 (_x0 _h4 32 0x28000000a1a68000463e4011000000001398000000000006e1800515f50040273)) (_C 11 0 (_V 4 0x10b0100010a021a) (_V 11 (_x0 (_xR _h4 30 169 0x38148800800000090000001) 0 0x347f0014e3f40122f11)))))))) (_J 16 (_C 5 0 (_V 12 0x70402821be70a503dbc29525680a406f9c286381c0a1170b0289063c0a3451bc288473d0a66e1602970407) (_J 0 (_V 11 0x7040a080c7828b095a0a406f9c2800e070a104fb4289018f0a346824288031e0a649f682970107) (_C 11 0 (_V 4 0x10b0100010a021b) (_V 11 0x7040a082568290031e0a186f9c292031e0a68381c284170b0a24063c28d35f00a20b85829b0107)))) (_J 16 (_V 3 0x10e01100106) (_V 3 0x10e01100118)))))) 23 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O) T.1 (_2 T.2 U) (_2 V W) (_2 b d) f (_2 m _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide+kernel)
private theorem uDPG(A:EdgeCore70 i v k r e w g a c x D h)(B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear*-hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDPH(j:EdgeCore70 i v k r e w g a c x D h)(l:EdgeCase270 i v k r e w g a c x D h)
 (n:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain⟨K,m,Q,b,d,T,o,B,f,U,C,p,q⟩:=j
 obtain⟨V,L,N,O,E,s,t,u,y,z,Ua,F,S,P,M,Ub,Uc,A⟩:=l
 have G:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear*-hn;omega
 exact _go 23 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L (0:ℤ)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqdad_20) (_B 2 (_L _cqdad_3) (_L (_p _v7)))) (_B 4 (_L _cqdad_18) (_B 5 (_L (_p (_a (_s _v5 _v2) _v1))) (_L (_p (_s (_s _v2 _v1) _v5)))))) (_B 9 (_B 7 (_L _cqdad_0) (_B 8 (_L _cqdad_1) (_L _cqdad_31))) (_B 10 (_L (_p _v6)) (_B 11 (_L _cqdad_8) (_L (_al (_p (_g _v3)) (_p (_s _v2 (_n 2))))))))) (_B 18 (_B 15 (_B 13 (_L _cqdad_11) (_B 14 (_L _cqdad_9) (_L _cqdad_19))) (_B 16 (_L _cqdad_2) (_B 17 (_L _cqdad_21) (_L (_p _v2))))) (_B 21 (_B 19 (_L (_p _v10)) (_B 20 (_L _cqdad_10) (_L (_p _v4)))) (_B 23 (_B 22 (_L _cqdad_6) (_L (_p _v12))) (_B 24 (_L (_p _v3)) (_L _0)))))) (_C 1 17 (_J 14 (_J 0 (_J 3 (_J 11 (_V 12 _h6) (_V 12 (_x2 _h6 166 0xf9b1eb31a342a20005085000500b6000b 32 0x5cb))) (_J 3 (_V 3 0x40601000103) (_V 12 (_x0 _h6 91 0x850716033248604cb0d2622d40068586802010a000a01ae800e00000070229)))) (_J 0 (_J 12 (_J 3 (_J 11 (_V 12 _h6) (_V 12 (_x2 _h6 166 0xf9b1eb31a342a20005085000500b6000b 32 0x5cb))) (_J 3 (_V 3 0x4060103010c) (_V 12 (_x2 _h6 106 0x10a0e2c066490c18fc1a002a2001b085000500b6000b05530000154c001 31 0xe79)))) (_J 11 (_V 11 _h7) (_V 11 (_x2 _h7 166 0x1dad004476b400b02d8003c0b6000b 31 0x62b)))) (_J 0 (_V 13 0x23140a48fb942961a290a0773d42863ee50a0103082942ec20a3892f028522df0a2999a429307cb0a08cec82890508) (_V 12 _h8)))) (_J 0 (_V 12 (_x2 _h8 197 0xc1c00981a7800e2ada0030fb5001c000000f 76 0x14e9001cdab0019)) (_J 0 (_J 12 (_V 12 (_x2 _h7 122 0x10a0a040d3c0071f6a007c000001002d8003c0b6000b00000000155 30 0x132d)) (_V 12 (_x2 _h7 196 0x42828102d800500000017000000005c94005 30 0x45200000000000171f))) (_J 0 (_V 13 0xe080a484da029603fd0a04ee8028613680a004ad029001be0a149f6828a1d760a4c0c7828215670a2436b42980208) (_V 12 (_x2 _h8 197 0x27780000fb50000000000f 92 0xdf3)))))) (_V 12 0x12b82920db10a0495a028727da0a504ad029015260a141ed428f095a0a340c7828206ab0a5c8b5c2980208)) 24 (_6 A (_2 B C) E (_2 F.1 F.2) G.1 (_2 G.2 H) K (_2 L M) N (_2 O P) Q (_2 S T) U (_2 V b) (_2 d f) (_2 m _r0)) (by decide+kernel)
private theorem uDPI(m:EdgeCore70 i v k r e w g a c x D h)(n:EdgeCase370 i v k r e w g a c x D h)
 (p:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain⟨G,l,o,M,q,s,t,H,K,O,C,N,b⟩:=m
 obtain⟨Q,P,U,S,u,B,y,z,Ua,Ub,A,E,f,j,V⟩:=n
 have L:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear*-hn;omega
 exact _go 25 (_B 6 (_B 3 (_B 1 (_L h) (_B 2 (_L w) (_L r))) (_B 4 (_L v) (_B 5 (_L e) (_L k)))) (_B 9 (_B 7 (_L i) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L g) (_L c)) (_B 12 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqdad_22) (_B 2 (_L _cqdad_23) (_L (_p _v7)))) (_B 5 (_B 4 (_L _cqdad_24) (_L _cqdad_25)) (_B 6 (_L _cqdad_31) (_L (_p _v6))))) (_B 10 (_B 8 (_L _cqdad_3) (_B 9 (_L (_p _v12)) (_L _cqdad_0))) (_B 12 (_B 11 (_L _cqdad_1) (_L (_p _v4))) (_B 13 (_L _cqdad_7) (_L (_p _v10)))))) (_B 21 (_B 17 (_B 15 (_L _cqdad_8) (_B 16 (_L _cqdad_10) (_L _cqdad_9))) (_B 19 (_B 18 (_L _cqdad_11) (_L _cqdad_26)) (_B 20 (_L _cqdad_4) (_L _cqdad_5)))) (_B 25 (_B 23 (_B 22 (_L _cqdad_27) (_L _cqdad_28)) (_B 24 (_L (_p _v3)) (_L _cqdad_2))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 1 (_V 13 0x125720e20e07028702de420e2c1087e038908770a5b0c0c2950125720e0c04b270381fc900a400542a038c381c0a08084e683862405) (_J 1 (_V 13 0xfc900a340495c8388381c0a1c0b790838bc0300a2421dc296c3030a540495c83830150a80e04c03028f381c0a08084e683862405) (_J 1 (_C 2 44 (_V 9 0x30801070e09030303180201060f07170519) (_C 11 22 (_J 0 (_V 13 _h9) (_J 0 (_V 13 _ha) (_J 0 (_V 13 (_x0 _h9 106 0xfb1878a9717ef1723608c98623d8040ad7ec00a645e000c000000101cb007855e0001)) (_C 5 41 (_V 14 0x542428834120a1d153c28a15090a0c7c242802a180a41de38294381c0a30256828228de0a5dd1e429bef1c0a6be4702990605) (_J 18 (_V 14 0x382028d0e070a21635c28a37ce0a48381c2830e070a049f6829412b40a300c7828234120a18510c29b4fb40a68ce982990205) (_V 14 0xe08028d37ce0a1c04f50c389bb4f0a4aed3c28383810a0404199838f9f680a512b4028c0c780a08a3782862cd50a6c04fb4039a0805)))))) (_J 0 (_V 13 _h9) (_J 0 (_V 13 _ha) (_J 0 (_V 13 (_x0 _h9 106 0xfb1878a9717ef1723608c98623d8040ad7ec00a645e000c000000101cb007855e0001)) (_J 17 (_V 13 (_x0 _h9 136 0x1f81c00107a80045e6bc001)) (_V 13 0x10a0a1c449428b3c440a28042828007040a401c0c29117bf0a3853dc293095a0a30063c28216eb0a18a7b829a0105))))))) (_V 13 0x96fc0a37ce4828802f7320e2c042c0038914ef0a5bec7c295f3920a0dc0e028165940a400542a038c381c0a080915e83862405)))) 25 (_6 A (_2 B C) (_2 E.1 E.2) (_2 F G) H (_2 K L.1) (_2 L.2 M) (_2 N O) P (_2 Q S) (_2 U V) (_2 b.1 b.2) (_2 f j) (_2 l o) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide+kernel)
theorem uAR5(height:h=16):ur1.Good h:=by
 refine⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPF base cur height
 ·exact uDPG base cur height
 ·exact uDPH base cur height
 ·exact uDPI base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost4x70
