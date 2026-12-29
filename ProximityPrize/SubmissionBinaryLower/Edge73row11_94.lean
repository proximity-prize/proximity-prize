import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqbc1_0:_F:=(_p (_s (_n 1) _v0))
private abbrev _cqbc1_1:_F:=(_le (_s (_s (_s (_m 8 _v5) (_m 4 _v2)) (_n 34)) (_m 31 _v10)) _v6)
private abbrev _cqbc1_2:_F:=(_p (_s (_s (_n 1) _v10) _v3))
private abbrev _cqbc1_3:_F:=(_p (_a (_s (_s (_m 2 _v5) _v2) (_m 4 _v3)) (_m 3 _v10)))
private abbrev _cqbc1_4:_F:=(_p (_s (_s _v1 _v0) (_m 2 _v12)))
private abbrev _cqbc1_5:_F:=(_p (_s (_a (_m 2 _v12) _v0) _v1))
private abbrev _cqbc1_6:_F:=(_p (_a (_s _v9 _v11) (_m 4 _v4)))
private abbrev _cqbc1_7:_F:=(_p (_s _v11 (_m 4 _v4)))
private abbrev _cqbc1_8:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 1970 _v1) (_m 1970 _v0)) (_m 1179 _v11)) (_m 1541 _v10)) (_m 2400 _v3)) (_m 786 _v8)) (_m 590 _v9)) (_m 134 _v7)) (_m 34 _v6))))
private abbrev _cqbc1_9:_F:=(_al (_p (_s _v11 (_m 8 _v4))) (_p (_s (_m 4 _v4) _v11)))
private abbrev _cqbc1_10:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 519 _v1) (_m 518 _v0)) (_m 308 _v11)) (_m 630 _v10)) (_m 630 _v3)) (_m 206 _v8)) (_m 154 _v9)) (_m 36 _v7)) (_m 9 _v6))))
private abbrev _cqbc1_11:_F:=(_al (_p (_g _v3)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v2))))
private abbrev _cqbc1_12:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v1 _v2) _v5) _v4)) (_al (_p (_s (_a (_s _v5 _v1) _v2) (_m 3 _v4))) (_p (_s _v7 (_m 4 _v4))))))
private abbrev _cqbc1_13:_F:=(_al (_p (_s (_s (_s _v1 _v2) _v5) _v4)) (_al (_p (_s (_a (_s _v5 _v1) _v2) _v4)) (_bo (_p (_a (_s _v5 _v1) _v2)) (_p (_s (_s _v1 _v2) _v5)))))
private abbrev _cqbc1_14:_F:=(_al (_p _v8) (_al (_p (_s (_s (_s _v1 _v2) _v5) _v4)) (_p (_s (_a (_s _v5 _v1) _v2) _v4))))
private abbrev _cqbc1_15:_F:=(_al (_p (_s _v11 (_m 12 _v4))) (_al (_p (_s (_m 4 _v4) _v11)) (_p (_s _v9 _v11))))
private abbrev _cqbc1_16:_F:=(_al (_p (_s _v11 (_m 8 _v4))) (_al (_p (_s _v8 (_m 6 _v4))) (_al (_p (_a (_a (_s (_s (_m 3 _v4) _v13) (_m 2 _v11)) _v2) _v1)) (_p (_a (_a (_s (_m 6 _v4) (_m 2 _v11)) _v1) _v10)))))
private abbrev _cqbc1_17:_F:=(_al (_p (_s _v11 (_m 8 _v4))) (_al (_p _v8) (_al (_p (_s (_a (_s (_m 5 _v4) _v5) _v1) _v2)) (_p (_s (_a (_s _v5 _v1) _v2) (_m 9 _v4))))))
private abbrev _cqbc1_18:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v11) (_m 4 _v1)) (_m 2 _v0)) (_m 5 _v10)) (_n 2)) (_m 5 _v2)))
section ProofsEdge73row11_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvm : EdgeRate70 :=⟨0,1970,-1970,-1179,1541,-2400,786,0,590,134⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8E (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=64) (W:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨L,o,Q,p,M,m,n,f,q,G,O,S,N⟩:=j
 obtain ⟨F,V,b,A,s,t,u,B,C,H⟩:=l
 have E:0≤h-64 ∧ 0≤64-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - F d;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 exact _go 21 (_B 6 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 4 (_L v) (_B 5 (_L h) (_L k)))) (_B 9 (_B 7 (_L fund) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L c) (_L i)) (_B 12 (_L g) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqbc1_11) (_B 2 (_L _cqbc1_12) (_L _cqbc1_13))) (_B 5 (_B 4 (_L (_p (_s _v4 (_n 64)))) (_L (_p (_s (_n 64) _v4)))) (_B 6 (_L (_p _v11)) (_L (_p (_g _v11)))))) (_B 10 (_B 8 (_L (_p _v9)) (_B 9 (_L _cqbc1_14) (_L _cqbc1_8))) (_B 12 (_B 11 (_L (_p _v10)) (_L _cqbc1_0)) (_B 13 (_L _cqbc1_4) (_L _cqbc1_5))))) (_B 21 (_B 17 (_B 15 (_L (_p _v7)) (_B 16 (_L _cqbc1_1) (_L _cqbc1_2))) (_B 19 (_B 18 (_L (_p (_a _v8 _v4))) (_L (_p (_s (_a _v1 _v10) _v2)))) (_B 20 (_L (_p _v6)) (_L (_al (_p _v2) (_p (_a _v5 _v2))))))) (_B 24 (_B 22 (_L _cqbc1_3) (_B 23 (_L (_p _v1)) (_L (_p (_a _v5 _v10))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_C 12 (-1) (_V 4 0x116010b010d0218) (_J 20 (_J 2 (_V 13 0x2e1828707b30a545c50297267a0a2c5c80283267a0a0840502902e2d0a505c1c2860f5a0a440a7828eaa130509) (_J 2 (_J 1 (_V 14 0x24e0a1e202c044028301100a080c4828109600a400660292049b0a181ca828c860e09af0a283950298220f0109) (_J 1 (_V 3 0x20301020101) (_J 1 (_J 0 (_V 14 0x24e0a1e202c780c044028109600a000660292049b0a181ca828c03120a4618393c283950298220f0109) (_V 13 0x93828707b20a2c780c044028109600a40066029908c20a00126c28603120a4618382d1c28a220f0109)) (_J 0 (_V 14 0x24e0a1e202c580c0440282860109600a000660292049b0a181ca828c03120a453c283950298220f0109) (_V 13 0x93828707b20a2c580c0440282860109600a40066029908c20a00126c28603120a442d1c28a220f0109))))) (_J 8 (_J 0 (_V 10 0x93828703120a202580280049b0a181ec828c860e06050a28884c3d902980109) (_C 12 0 (_V 4 0x10b0100010d021b) (_V 10 0x93828703120a202580290049b0a181ec828c860e0f650a28884c3d9029b0109))) (_J 8 (_V 3 0x10301080102) (_V 3 0x10301080119))))) (_J 2 (_V 13 0x938287881507b20a2c128028307b20a081d0029007b20a50126c28603120a4618381e3c28a220f0109) (_J 2 (_J 1 (_V 14 0x24e0a1e202c044028301100a080c4828109600a400660292049b0a181ca828c860e09af0a283950298220f0109) (_J 1 (_V 3 0x20301020101) (_J 1 (_J 0 (_V 14 0x24e0a1e202c780c044028109600a000660292049b0a181ca828c03120a4618393c283950298220f0109) (_V 13 0x93828707b20a2c780c044028109600a40066029908c20a00126c28603120a4618382d1c28a220f0109)) (_J 0 (_V 14 0x24e0a1e202c580c0440282860109600a000660292049b0a181ca828c03120a453c283950298220f0109) (_V 13 0x93828707b20a2c580c0440282860109600a40066029908c20a00126c28603120a442d1c28a220f0109))))) (_J 8 (_J 0 (_V 10 0x93828703120a202580280049b0a181ec828c860e06050a28884c3d902980109) (_C 12 0 (_V 4 0x10b0100010d021b) (_V 10 0x93828703120a202580290049b0a181ec828c860e0f650a28884c3d9029b0109))) (_J 8 (_V 3 0x10301080102) (_V 3 0x10301080119))))))) 24 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E.1,E.2⟩,⟨F.1,F.2⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨⟨L,M⟩,⟨N.1,N.2⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨⟨S,V⟩,⟨W,b⟩⟩⟩,⟨⟨f,⟨m,n⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB8F (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-64 ∧ 0≤64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private theorem uB8G (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (l:h=64) (L:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨U,s,N,t,G,d,u,S,p,m,E,y,O⟩:=n
 obtain ⟨f,W,H,P,A,z,Ua,Ub,Uc,Ud,Ue,q,T,B,K,Uf,Ug,M⟩:=o
 have C:0≤h-64 ∧ 0≤64-h:=by clear * - l;omega
 have hg:0<g:=by clear * - f l;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 exact _go 28 (_B 7 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L v) (_L h)) (_B 6 (_L k) (_L fund)))) (_B 10 (_B 8 (_L x) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L i) (_L g)) (_B 13 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqbc1_15) (_B 2 (_L (_al (_p (_s _v8 _v11)) (_p (_s (_a _v1 _v10) _v4)))) (_L (_p (_s _v4 (_n 64)))))) (_B 5 (_B 4 (_L (_p (_s (_n 64) _v4))) (_L (_p _v7))) (_B 6 (_L _cqbc1_8) (_L _cqbc1_0)))) (_B 10 (_B 8 (_L _cqbc1_9) (_B 9 (_L (_al (_p (_g _v3)) (_p (_s _v1 (_n 2))))) (_L (_p _v6)))) (_B 12 (_B 11 (_L _cqbc1_16) (_L _cqbc1_2)) (_B 13 (_L _cqbc1_4) (_L _cqbc1_5))))) (_B 21 (_B 17 (_B 15 (_L _cqbc1_6) (_B 16 (_L _cqbc1_1) (_L _cqbc1_3))) (_B 19 (_B 18 (_L (_p (_a (_a (_s _v8 _v11) _v1) _v10))) (_L (_p _v10))) (_B 20 (_L (_p (_s _v0 _v3))) (_L (_p _v1))))) (_B 24 (_B 22 (_L _cqbc1_7) (_B 23 (_L (_p _v9)) (_L (_p _v13)))) (_B 26 (_B 25 (_L (_p (_a (_s _v5 _v1) _v2))) (_L (_p (_s (_s _v1 _v2) _v5)))) (_B 27 (_L _0) (_L _0)))))) (_C 12 (-1) (_V 4 0x1140106010d021a) (_J 10 (_J 0 (_J 1 (_J 8 (_V 11 0x40209600a200c48281c500024e0a381ec828c860406050a4888243d9029a0105) (_C 12 0 (_V 4 0x1060108010d021b) (_V 11 0x40203120a04258028bc500024e0a381ec828c86040f650a4888243d9029b0105))) (_V 12 0x1ecc0a400718183860111cc0e08044380381b5260a4406b7c038b2d670a021fe828e1ee20a108c241ecc28f3b05)) (_J 0 (_V 3 0x402010a0100) (_V 12 0x2204012802940c2f0a1818a0282c50a03120a440b0c28b024e0a0011f42938604220f0105))) (_J 10 (_J 8 (_J 7 (_J 0 (_J 1 (_V 11 0x40209600a200c48281c500024e0a381ec828c860406050a4888243d9029a0105) (_V 12 0x1ecc0a400718183860111cc0e08044380381b5260a4406b7c038b2d670a021fe828e1ee20a108c241ecc28f3b05)) (_J 0 (_V 3 0x40201000107) (_V 12 0x22040128029407b20a1818a0282047d0a200c4829102c30a2c0938280c5078604220f0105))) (_V 10 0xc4828a09600a20093828e024d0a1c1ec828c860406050a4888243d9029a0105)) (_C 12 0 (_V 4 0x1060108010d021b) (_J 7 (_J 1 (_J 0 (_V 12 0x2580286040203120a071400093828e09600a4c1ec828c860406050a4888243d9029b0105) (_J 0 (_V 3 0x40201000107) (_V 12 0x2204030bc28606280a08128028803120a440b0c28b024e0a03141c11f42938604220f0105))) (_V 12 0x1ecc0a400718183865c300a08044380381b5260a4406b7c038b87fa0a38b59c2871ee20a108c241ecc28f3b05)) (_V 11 0x9600a180c4828a024e0a38093428709600a4c1ec828c860406050a4888243d9029b0105)))) (_J 10 (_V 14 0x2a7e20e580cca803970185dc0e4023787838608e9a40e080cca8038a0389be0e4408870039904b6300e2c1281843959a6a0a1027bc2891d3f0a3c049c285) (_V 12 0x87fa0a587b3029001c6060e1addd02820110e00e2ad49829101adf00e2c071cb43951ee20a108c241ecc28f3b05))))) 26 ⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨⟨C.2,E⟩,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨O.1,O.2⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S⟩⟩,⟨⟨T,U⟩,⟨W,d⟩⟩⟩,⟨⟨f,⟨m,p⟩⟩,⟨⟨q.1,q.2⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB8H (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase370 i v k r e w g a c x D h)
 (f:h=64) (K:0≤fund) (S:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨o,j,T,q,B,s,t,N,E,U,F,L,l⟩:=m
 obtain ⟨O,p,P,Q,u,A,y,z,Ua,Ub,Uc,G,V,W,Ud⟩:=n
 have C:0≤h-64 ∧ 0≤64-h:=by clear * - f;omega
 have hg:0<g:=by clear * - O f;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 exact _go 29 (_B 7 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L v) (_L h)) (_B 6 (_L k) (_L fund)))) (_B 10 (_B 8 (_L x) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L i) (_L g)) (_B 13 (_L ((r-e)/2)) (_L a))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqbc1_17) (_B 2 (_L _cqbc1_0) (_L (_p (_s _v4 (_n 64)))))) (_B 5 (_B 4 (_L (_p (_s (_n 64) _v4))) (_L (_p _v13))) (_B 6 (_L (_p _v7)) (_L (_p (_a (_s (_s _v2 (_m 2 _v11)) _v13) _v1)))))) (_B 10 (_B 8 (_L (_p (_s (_s (_a (_m 2 _v11) _v13) _v1) _v2))) (_B 9 (_L _cqbc1_8) (_L (_p _v6)))) (_B 12 (_B 11 (_L (_p (_a _v8 _v4))) (_L _cqbc1_3)) (_B 13 (_L _cqbc1_7) (_L _cqbc1_9))))) (_B 21 (_B 17 (_B 15 (_L _cqbc1_6) (_B 16 (_L _cqbc1_1) (_L _cqbc1_2))) (_B 19 (_B 18 (_L (_p _v9)) (_L (_p (_s (_s (_a (_m 2 _v1) _v10) (_m 4 _v3)) _v2)))) (_B 20 (_L _cqbc1_18) (_L (_p _v3))))) (_B 24 (_B 22 (_L _cqbc1_4) (_B 23 (_L _cqbc1_5) (_L (_p _v10)))) (_B 26 (_B 25 (_L (_p (_s _v0 _v3))) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 0 (_V 14 0x4aa460e11dc3028b0bcec20e0442716838246020a4c0d30f039204aa460e18122b9438003b33a0e3813b79838ad7220a14634c2891dc30a3c066c288) (_J 0 (_V 14 0x3b33a0e4412a918384770c0a2c2f3b08381035eac0e091808293034c3c0e4812a91838604ede60e035eac28cd7220a14634c2891dc30a3c066c288) (_J 0 (_C 5 166 (_C 10 0 (_V 14 0x93829107b20a101ec828b07b20a04a04828207b20a182b2428c03120a2a181455a0294220911110a683d902990108) (_C 2 333 (_V 13 0x24e0a441ec828407b20a04a04828207b20a1825802900ac90a300c4828a8605220907b20a6c3d9429a0108) (_V 14 0x49a0a10345c28b1ec80a06d038283049a0a183cc42901a2e0a0024e028e0c480a2808602851e0d0a5220248aac29b0408))) (_J 13 (_V 14 0x441a83846d4a0a2c07181838106678e0e080441a838673f80a42d67028087fa0a3806645438db5260a287b8828503370a24127c28f3b08) (_C 12 89 (_V 9 0x1040201030201060100020c0216041a0119) (_V 12 0x2580281157e0a0c093828e024d0a34258029807b20a540c4828a860506050a5c88243d9029a0108)))) (_V 14 0xa9882915b8e0a130c0828157bc0a0847b429331bd0a496e38286524c0a407f802801ac20a39707028a0fb40a140ff028f1e08)))) 25 ⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨⟨C.2,E⟩,⟨F,G.1⟩⟩⟩,⟨⟨G.2,⟨H,K⟩⟩,⟨⟨L,N⟩,⟨O,P⟩⟩⟩⟩,⟨⟨⟨Q,⟨S,T⟩⟩,⟨⟨U,V⟩,⟨W,j⟩⟩⟩,⟨⟨l.1,⟨l.2,o⟩⟩,⟨⟨p,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uAuD (height:h=64) : uvm.Good72 34 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8E base cur height pos floor
 ·exact uB8F base cur height pos floor
 ·exact uB8G base cur height pos floor
 ·exact uB8H base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row11_94

section ProofsEdge73row9_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvo : EdgeRate70 :=⟨0,519,-518,-308,630,-630,206,0,154,36⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8f (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (j:h=32) (d:0≤fund) (L:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨M,p,V,q,O,l,o,f,s,H,Q,N,P⟩:=m
 obtain ⟨F,S,W,A,t,u,B,C,G,U⟩:=n
 have E:0≤h-32 ∧ 0≤32-h:=by clear * - j;omega
 have hg:¬0<g:=by clear * - F j;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 exact _go 19 (_B 6 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 4 (_L v) (_B 5 (_L h) (_L k)))) (_B 9 (_B 7 (_L fund) (_B 8 (_L x) (_L D))) (_B 11 (_B 10 (_L c) (_L i)) (_B 12 (_L g) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqbc1_11) (_B 2 (_L (_al (_p (_s _v1 (_n 2))) (_al (_p (_g _v1)) (_al (_p (_s _v2 (_n 2))) (_p (_g _v2)))))) (_L _cqbc1_12))) (_B 5 (_B 4 (_L (_p (_s _v4 (_n 32)))) (_L (_p (_s (_n 32) _v4)))) (_B 6 (_L (_p _v11)) (_L (_p (_g _v11)))))) (_B 10 (_B 8 (_L _cqbc1_13) (_B 9 (_L (_p _v9)) (_L _cqbc1_10))) (_B 12 (_B 11 (_L _cqbc1_1) (_L (_p _v10))) (_B 13 (_L (_p (_a _v8 _v4))) (_L _cqbc1_0))))) (_B 21 (_B 17 (_B 15 (_L _cqbc1_4) (_B 16 (_L _cqbc1_5) (_L (_p _v7)))) (_B 19 (_B 18 (_L (_p (_s (_a _v1 _v10) _v2))) (_L _cqbc1_14)) (_B 20 (_L _cqbc1_2) (_L (_al (_p _v2) (_p (_a _v5 _v2))))))) (_B 25 (_B 23 (_B 22 (_L (_p _v6)) (_L _cqbc1_3)) (_B 24 (_L (_p _v1)) (_L (_p (_a _v5 _v10))))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_C 12 (-1) (_V 4 0x117010d010f0219) (_J 20 (_J 7 (_V 13 0xc0828802e50a5811642980a1e0a3418742830a230a1ee84c342029406040a18101828cb4102d150509) (_J 7 (_J 2 (_V 14 0x268208c35200d201f380809d82936c1101340a18078c28e241003690a2c0f18299090a0109) (_J 2 (_V 3 0x20301070102) (_J 2 (_J 0 (_J 1 (_V 13 0x9a0802060a34280d2008078c28102760a01b04404d0286ce0c2410f30b090a0109) (_J 1 (_V 14 0x9a080a034802230102760a01b04404d028602060a3b38309043cc2c1030299090a0109) (_J 1 (_V 14 0x26820045828d0a034802f30102760a00057c29101340a1bc03b383090400780299090a0109) (_V 14 0x26820280d20088c0409d8280491101340a18081828ece0c241001160a2c1030299090a0109)))) (_V 13 0x26820081828d0a03480202760a4db068093c28001340a1b383090400f5428b090a0109)) (_J 0 (_J 1 (_V 13 0x9a0802060a34280d201c9008078c28102760a01b04404d0286ce0cf30b090a0109) (_J 1 (_V 14 0x9a080a0348072402230102760a01b04404d028602060a3b3833cc2c1030299090a0109) (_J 1 (_V 14 0x26820045828d0a0348072402f30102760a00057c29101340a1bc03b38300780299090a0109) (_V 14 0x26820280d201c90088c0409d8280491101340a18081828ece0c01160a2c1030299090a0109)))) (_V 13 0x26820081828d0a034807240202760a4db068093c28001340a1b38300f5428b090a0109))))) (_J 18 (_J 0 (_V 13 0x4d02880116019c0a48086813a0280031402680a18103028e481004e90a2c485420602990209) (_C 12 0 (_V 4 0x10d0100010f021c) (_V 13 0x4d02880116019c0a48086813a0293031402680a18103028e481009d10a2c4854206029c0209))) (_J 18 (_V 3 0x10301120107) (_V 3 0x1030112011a))))) (_J 7 (_V 13 0x268209058081828d01390a0c081c28701e60a4c081c29401340a1b383090400b6428b090a0109) (_J 7 (_J 2 (_V 14 0x268208c35200d201f380809d82936c1101340a18078c28e241003690a2c0f18299090a0109) (_J 2 (_V 3 0x20301070102) (_J 2 (_J 1 (_J 0 (_V 13 0x9a0802060a34280d2008078c28102760a01b04404d0286ce0c2410f30b090a0109) (_V 13 0x26820081828d0a03480202760a4c093c2816c1a01340a1b383090400f5428b090a0109)) (_J 1 (_J 0 (_V 14 0x9a080a034802230102760a01b04404d028602060a3b38309043cc2c1030299090a0109) (_Z 0 1)) (_J 1 (_J 0 (_V 14 0x26820045828d0a034802f30102760a00057c29101340a1bc03b383090400780299090a0109) (_Z 26 1)) (_J 0 (_V 14 0x26820280d20088c0409d8280491101340a18081828ece0c241001160a2c1030299090a0109) (_V 13 0x26820081828d0a03480202760a4db068093c28001340a1b383090400f5428b090a0109))))) (_J 1 (_J 0 (_V 13 0x9a0802060a34280d201c9008078c28102760a01b04404d0286ce0cf30b090a0109) (_V 13 0x26820081828d0a034807240202760a4c093c2816c1a01340a1b38300f5428b090a0109)) (_J 1 (_J 0 (_V 14 0x9a080a0348072402230102760a01b04404d028602060a3b3833cc2c1030299090a0109) (_Z 0 1)) (_J 1 (_J 0 (_V 14 0x26820045828d0a0348072402f30102760a00057c29101340a1bc03b38300780299090a0109) (_Z 26 1)) (_J 0 (_V 14 0x26820280d201c90088c0409d8280491101340a18081828ece0c01160a2c1030299090a0109) (_V 13 0x26820081828d0a034807240202760a4db068093c28001340a1b38300f5428b090a0109)))))))) (_J 18 (_J 0 (_V 11 0x26820045f384809d828001340a18081828e241002760a2c245410302990109) (_C 12 0 (_V 4 0x10d0100010f021c) (_V 11 0x26823384809d8293010001340a18081828e241004ec0a2c2454103029c0109))) (_J 18 (_V 3 0x10301120107) (_V 3 0x1030112011a))))))) 25 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E.1,E.2⟩,⟨F.1,F.2⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨⟨L,M⟩,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P.1,⟨P.2,Q⟩⟩,⟨⟨S,U⟩,⟨V,W⟩⟩⟩,⟨⟨⟨d,f⟩,⟨l,o⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB8g (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-32 ∧ 0≤32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private theorem uB8h (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (f:h=32) (T:0≤fund) (O:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨L,p,P,q,G,W,s,Q,n,j,E,t,b⟩:=l
 obtain ⟨d,U,S,N,A,u,y,z,Ua,Ub,Uc,o,M,K,C,Ud,Ue,H⟩:=m
 have B:0≤h-32 ∧ 0≤32-h:=by clear * - f;omega
 have hg:0<g:=by clear * - d f;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L v) (_L h)) (_B 6 (_L k) (_L fund)))) (_B 10 (_B 8 (_L x) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L i) (_L g)) (_B 13 (_L ((r-e)/2)) (_L a))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqbc1_15) (_B 2 (_L (_p (_s _v4 (_n 32)))) (_L (_p (_s (_n 32) _v4))))) (_B 4 (_L (_al (_p (_g _v3)) (_p (_s _v1 (_n 2))))) (_B 5 (_L (_p _v7)) (_L _cqbc1_10)))) (_B 9 (_B 7 (_L _cqbc1_0) (_B 8 (_L _cqbc1_16) (_L (_al (_p (_s _v8 _v11)) (_p (_s (_a _v1 _v10) _v4)))))) (_B 11 (_B 10 (_L (_p _v10)) (_L (_p (_a (_a (_s _v8 _v11) _v1) _v10)))) (_B 12 (_L _cqbc1_6) (_L _cqbc1_1))))) (_B 20 (_B 16 (_B 14 (_L _cqbc1_2) (_B 15 (_L _cqbc1_3) (_L _cqbc1_9))) (_B 18 (_B 17 (_L (_p _v6)) (_L (_p (_s _v0 _v3)))) (_B 19 (_L (_p _v1)) (_L _cqbc1_4)))) (_B 23 (_B 21 (_L _cqbc1_5) (_B 22 (_L _cqbc1_7) (_L (_p _v9)))) (_B 25 (_B 24 (_L (_p _v13)) (_L (_p (_a (_s _v5 _v1) _v2)))) (_B 26 (_L (_p (_s (_s _v1 _v2) _v5))) (_L _0)))))) (_C 12 (-1) (_V 4 0x11201060114021a) (_J 7 (_J 0 (_J 8 (_J 3 (_V 12 0x80102760a0f34200428d002682c0818293240402750a242440103029a0105) (_V 11 0x47c0a182004081c283ce0834009a0b02760a44901009d828909100105)) (_V 12 0x240e02060a18050428101390a233828079828d34009a0b2404d209090c0105)) (_J 0 (_V 3 0x40101070100) (_V 12 0x240e01390a480fb028601a00a04d01f382a6800079829124042509090c0105))) (_J 7 (_J 3 (_J 0 (_V 12 0xcd06080102760a0f3828d002682c04e4293240401a80a24244009c829a0105) (_J 0 (_V 12 0x1120401ce0702760a0e6802682c0818293240402760a242440103029a0105) (_V 12 0x240e016d0a48081828601380a04d01c07982839a0a9a0024045909090c0105))) (_J 15 (_J 8 (_J 0 (_V 11 0x2060a182004081c283ce0802760a34d002682c901013b028909100105) (_J 0 (_V 3 0x4010100010f) (_V 12 0x9038081828601a00a0404e4283ce0a01e60a366800d03c9010082c289090c0105))) (_V 12 0x90380b60286710101390a233828045028d9a0b340fd2112404090c0105)) (_V 11 0x2060a181007381c081c28302760a36682e683c901013b028909100105))) (_J 7 (_V 14 0xc0829603ab0a5c07b428e0bc60a18297c28103ab0a1c101828a02720a640bc828d01a80a441560295b4042d0c0505) (_V 12 0x9a16240e02d80a1b680404e4287ce0a01140a37484408302952404090c0105))))) 26 ⟨⟨⟨⟨A,⟨B.1,B.2⟩⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨⟨L,M⟩,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S⟩⟩,⟨⟨T,U⟩,⟨W,b.1⟩⟩⟩,⟨⟨b.2,⟨d,j⟩⟩,⟨⟨n,o.1⟩,⟨o.2,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uB8i (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase370 i v k r e w g a c x D h)
 (b:h=32) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨H,j,l,m,B,n,o,K,L,O,C,M,p⟩:=d
 obtain ⟨P,q,s,T,t,A,u,y,z,Ua,Ub,E,U,V,N⟩:=f
 have F:0≤h-32 ∧ 0≤32-h:=by clear * - b;omega
 have hg:0<g:=by clear * - P b;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 exact _go 20 (_B 7 (_B 3 (_B 1 (_L e) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L v) (_L h)) (_B 6 (_L k) (_L fund)))) (_B 10 (_B 8 (_L x) (_B 9 (_L D) (_L c))) (_B 12 (_B 11 (_L i) (_L g)) (_B 13 (_L (0:ℤ)) (_L a))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cqbc1_17) (_B 2 (_L _cqbc1_0) (_L (_p _v7)))) (_B 4 (_L (_p (_a (_s (_s _v2 (_m 2 _v11)) _v13) _v1))) (_B 5 (_L (_p (_s (_s (_a (_m 2 _v11) _v13) _v1) _v2))) (_L (_p (_s _v4 (_n 32))))))) (_B 9 (_B 7 (_L (_p (_s (_n 32) _v4))) (_B 8 (_L _cqbc1_10) (_L (_p _v10)))) (_B 10 (_L _cqbc1_3) (_B 11 (_L (_p _v13)) (_L (_p (_a _v8 _v4))))))) (_B 18 (_B 15 (_B 13 (_L (_al (_p (_g _v3)) (_bo (_p (_s _v13 (_n 1))) (_p (_s (_n 1) _v13))))) (_B 14 (_L (_p _v9)) (_L _cqbc1_7))) (_B 16 (_L (_p _v6)) (_B 17 (_L _cqbc1_1) (_L _cqbc1_6)))) (_B 21 (_B 19 (_L (_p (_s (_s (_a (_m 2 _v1) _v10) (_m 4 _v3)) _v2))) (_B 20 (_L _cqbc1_18) (_L (_p _v3)))) (_B 22 (_L _cqbc1_2) (_B 23 (_L _0) (_L _0)))))) (_J 0 (_V 14 0x4dc0a2b60242d5828110bc0a159c4c0b6429204dc0a0c1200280039c0a44135028bd802d60836100607) (_J 0 (_V 14 0xe7028d04dc0a2b60242d5828103900a159c4c0b6429204dc0a0c1350280e40ed802d60836100607) (_J 0 (_C 1 89 (_V 14 0x2683409d828ad20902060a04177828502760a0c069028003b80a3b382c900b4850243c084c2960107) (_J 12 (_V 14 0x39c29342418482810ca40a1818b828ce7039a0001ce0a4409a828b6c02067b0a206c3c12502960307) (_V 14 0x3020a34081c2890a1e0a053014185428c06150a0c10c8295040e0a00189828e04060a2ed00829ac2882d0f0507))) (_V 14 0x2400a34107028a0af60a0413b0285971303b10a48107028301b00a00057029104d40a2f6008065828836100607)))) 22 ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E.1,⟨E.2,F.1⟩⟩⟩,⟨⟨F.2,⟨G,H⟩⟩,⟨K,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,j⟩⟩,⟨l,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uAuF (height:h=32) : uvo.Good72 9 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8f base cur height pos floor
 ·exact uB8g base cur height pos floor
 ·exact uB8h base cur height pos floor
 ·exact uB8i base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row9_94
