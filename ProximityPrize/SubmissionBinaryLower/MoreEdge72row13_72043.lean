import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x9cd964734b15a25839a2c0dab9e05ef0f4139b2c081d1e6074b2106d5e78
private def _h1:=0x35a0589cdb3c4f4e6d3c103a9e06164f0e6c5a0a10e66797362c9cc960a15a4b103c58
private def _h2:=0x1a0703c5f4bbd3c1c689e0f798f10e66794a1c822793de63cdfb39e2a3284b025e478
private def _h3:=0x9cd960bde4fce6c5a17bc3c568962074b6906d5e7b39a2c00734b056858
private def _h4:=0x2251e7881d2c77b162b44b4015d03c0e69618c0b036ae781deb3cabaf9e7bd8b118a58
private def _h5:=0x2cea582142c9de1653e8b19ee5897a2c14c68e350711a393a028059
private def _h6:=0xa98e040cb4b238751c418e408010281613c381e72cbb0
private def _h7:=0x117ee94c1f4bba64aa64f06e692983e9774d0e4e2a60d22bd327fcc78011f2ea6447cb930790fa9a
private def _h8:=0x4d22bd30ff9a788eff9a787fcd3c9ff31e0047cba9911f2e4c1e43ea605fba530927be98
private def _h9:=0x16915f4e3fe69e05fba53c6915e987f1d1ff31e0047cba9911f2e4c3fe69e1ff34f0927be98
private def _ha:=0x1790fb4c3fe69f85fba530a275a9b493df4c9e43ea61fc747fcc78011f2ea6447cb932ff9a79
private def _hb:=0xbc87da605fba53caa66782a993d9e43ea68aa64f07fcc78011f2ea6447cb9347d2ee98
private def _hc:=0x135d8c4c42571e05eaed308f97a99fa8854d145fda1e2fed0f14a036994d1db4c268eda613476d30866dc98
private def _hd:=0x12303d4d955a9e5ff2cfaaa382ab53c0aad1e846079300bfb13cafec1e0aad4f230d3e98
private def _he:=0x1285a94c155a9f9ff2cf0362aa991869f4d2a8e0aad4f02ab47a142d44c02fec4f2bfb07b
private def _hf:=0x5a42e53c556a7a3485c4c08fc5274fa41d3252556a7840103c155a9e05fd8d30bfb078
private def _hg:=0x934d1a607ceb9302fec69b3e9074c97f63a617f60f0690b89a292ab53c20081e0aad4f223f1498
private def _hh:=0x11881e4c0ef9e2609fbed30d0d58c785789a4c8a0fd7ae4dcc49306e6249816d8a4c1b9892608161d30a0dd098
private def _hi:=0x94229e85088f0f1a278130384d0af2ca60220fe698b53a3cad4e9e0a114f02e24298
private def _hj:=0x94229e083f9d30fde344f228447878d13c14221e441fcd3030d3e9815a9d1e56a74f22e24298
private def _hk:=0x255e30981d5ab4c087eca605a9d53452144a114f020668983c683c14229e0ac25d30b53c79
private def _hl:=0x9b601f544a8934d017e9865f1b4e43f61a60444dd5704405a9d530f1dba9816a754c8e911dae5e3b7530fc75a98
private def _hm:=0x123a63f0e28aa6074ea534976649825c194c1cbcfa61a192b8f068042981587f4c89717dae4d0085303cf4298
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_a (_s (_s (_m 2 _v5) _v1) (_m 4 _v3)) (_m 3 _v0)))
private abbrev _q1:=(_p (_s (_s (_n 1) _v0) _v3))
private abbrev _q2:=(_p (_s (_n 1) _v8))
private abbrev _q3:=(_p (_s (_s _v2 _v8) (_m 2 _v11)))
private abbrev _q4:=(_p (_s (_a (_m 2 _v11) _v8) _v2))
private abbrev _q5:=(_p (_a _v7 _v6))
private abbrev _q6:=(_p (_a (_s _v10 _v4) (_m 4 _v6)))
private abbrev _q7:=(_p (_s _v4 (_m 4 _v6)))
private abbrev _q8:=(_p (_s _v6 (_n 128)))
private abbrev _q9:=(_p (_s (_n 128) _v6))
private abbrev _q10:=(_p (_s _v8 _v3))
private abbrev _q11:=(_p (_s _v6 (_n 256)))
private abbrev _q12:=(_al (_p (_g _v3)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v1))))
private abbrev _q13:=(_al (_p _v7) (_al (_p (_s (_s (_s _v2 _v1) _v5) _v6)) (_al (_p (_s (_a (_s _v5 _v2) _v1) (_m 3 _v6))) (_p (_s _v9 (_m 4 _v6))))))
private abbrev _q14:=(_al (_p (_s (_s (_s _v2 _v1) _v5) _v6)) (_al (_p (_s (_a (_s _v5 _v2) _v1) _v6)) (_bo (_p (_a (_s _v5 _v2) _v1)) (_p (_s (_s _v2 _v1) _v5)))))
private abbrev _q15:=(_al (_p _v7) (_al (_p (_s (_s (_s _v2 _v1) _v5) _v6)) (_p (_s (_a (_s _v5 _v2) _v1) _v6))))
private abbrev _q16:=(_p (_s (_a _v2 _v0) _v1))
private abbrev _q17:=(_al (_p _v1) (_p (_a _v5 _v1)))
private abbrev _q18:=(_p (_a _v5 _v0))
private abbrev _q19:=(_al (_p (_s _v4 (_m 8 _v6))) (_al (_p _v7) (_al (_p (_s (_a (_s (_m 5 _v6) _v5) _v2) _v1)) (_p (_s (_a (_s _v5 _v2) _v1) (_m 9 _v6))))))
private abbrev _q20:=(_p (_a (_s (_s _v1 (_m 2 _v4)) _v12) _v2))
private abbrev _q21:=(_p (_s (_s (_a (_m 2 _v4) _v12) _v2) _v1))
private abbrev _q22:=(_p (_s (_s (_a (_m 2 _v2) _v0) (_m 4 _v3)) _v1))
private abbrev _q23:=(_al (_p (_s _v2 (_n 2))) (_al (_p (_g _v2)) (_al (_p (_s _v1 (_n 2))) (_p (_g _v1)))))
private abbrev _q24:=(_al (_p (_s _v4 (_m 12 _v6))) (_al (_p (_s (_m 4 _v6) _v4)) (_p (_s _v10 _v4))))
private abbrev _q25:=(_al (_p (_s _v4 (_m 8 _v6))) (_al (_p (_s _v7 (_m 6 _v6))) (_al (_p (_a (_a (_s (_s (_m 3 _v6) _v12) (_m 2 _v4)) _v1) _v2)) (_p (_a (_a (_s (_m 6 _v6) (_m 2 _v4)) _v2) _v0)))))
private abbrev _q26:=(_p (_a (_s _v5 _v2) _v1))
private abbrev _q27:=(_p (_s (_s _v2 _v1) _v5))
private abbrev _q28:=(_al (_p (_s _v4 (_m 8 _v6))) (_p (_s (_m 4 _v6) _v4)))
private abbrev _q29:=(_p (_a (_a (_s _v7 _v4) _v2) _v0))
private abbrev _q30:=(_p (_s (_a (_a (_s (_a (_m 4 _v4) (_m 4 _v2)) (_m 2 _v8)) (_m 5 _v0)) (_n 2)) (_m 5 _v1)))
private abbrev _q31:=(_al (_p (_g _v3)) (_p (_s _v2 (_n 2))))
private abbrev _q32:=(_al (_p (_s _v7 _v4)) (_p (_s (_a _v2 _v0) _v6)))
private abbrev _q33:=(_p (_s (_n 256) _v6))
private abbrev _q34:=(_al (_p (_s _v4 (_m 8 _v6))) (_al (_p _v7) (_al (_p (_s (_a (_s _v6 _v5) _v2) _v1)) (_p (_s (_a (_s _v5 _v2) _v1) (_m 5 _v6))))))
private abbrev _q35:=(_al (_p (_g _v3)) (_bo (_p (_s _v12 (_n 1))) (_p (_s (_n 1) _v12))))
private abbrev _q36:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 924 _v5) (_m 6077 _v2)) (_m 7000 _v8)) (_m 4155 _v4)) (_m 1847 _v0)) (_m 14000 _v3)) (_m 2770 _v7)) (_m 2078 _v10)) (_m 462 _v9))))
private abbrev _q37:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 _v5) (_m 66 _v2)) (_m 76 _v8)) (_m 45 _v4)) (_m 93 _v0)) (_m 100 _v3)) (_m 30 _v7)) (_m 28 _v10)) (_m 5 _v9))))
private abbrev _q38:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 13 _v5) (_m 83 _v2)) (_m 96 _v8)) (_m 57 _v4)) (_m 13 _v0)) (_m 132 _v3)) (_m 38 _v7)) (_m 23 _v8)) (_m 34 _v10)) (_m 7 _v9))))
private abbrev _q39:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 142 _v5) (_m 929 _v2)) (_m 1071 _v8)) (_m 637 _v4)) (_m 1376 _v0)) (_m 1296 _v3)) (_m 425 _v7)) (_m 2000 _v8)) (_m 319 _v10)) (_m 71 _v9))))
private abbrev _q40:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 32718 _v5) (_m 215216 _v2)) (_m 247934 _v8)) (_m 147038 _v4)) (_m 32718 _v0)) (_m 300000 _v3)) (_m 98026 _v7)) (_m 73519 _v10)) (_m 16359 _v9))))
private abbrev _q41:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 16 _v5) (_m 105 _v2)) (_m 121 _v8)) (_m 72 _v4)) (_m 147 _v0)) (_m 165 _v3)) (_m 48 _v7)) (_m 172 _v8)) (_m 36 _v10)) (_m 8 _v9))))
private abbrev _q42:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10934 _v5) (_m 71711 _v2)) (_m 82645 _v8)) (_m 49074 _v4)) (_m 10934 _v0)) (_m 100000 _v3)) (_m 32716 _v7)) (_m 10934 _v8)) (_m 24537 _v10)) (_m 5467 _v9))))
private abbrev _q43:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10310 _v5) (_m 67572 _v2)) (_m 77881 _v8)) (_m 46395 _v4)) (_m 100000 _v0)) (_m 94498 _v3)) (_m 30930 _v7)) (_m 100000 _v8)) (_m 23198 _v10)) (_m 5155 _v9))))
section ProofsMoreEdge72row13_72043
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvE : EdgeRate70 :=⟨924,6077,-7000,-4155,1847,-14000,2770,0,2078,462⟩
private theorem uDOf (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (o:h=128) : 0<=uvE.value i v k r e g c x D:=by
 obtain ⟨N,p,W,q,M,f,n,b,s,C,P,O,K⟩:=l
 obtain ⟨E,V,d,A,t,u,L,F,G,U⟩:=m
 have B:0<=h-128 /\ 0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 exact _goL 24 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2)] [_q12,_q8,_q9,(_p _v10),(_p _v4),(_p (_g _v4)),_q13,_q14,_q36,_q3,_q4,_q23,_q2,(_p _v0),_q5,(_p _v9),_q15,_q16,_q1,_q0,_q17,(_p _v2),_q18] (_C 11 (-1) (_W 0x21208e1057) (_J 7 (_J 20 (_W 0xa1d01e664f8f0451a7887373d482960d864f3116e7b6876b03ca8931e4a254f2812c79) (_W 0x118f03c099960c77cf439a58ad12c1abd1e06d5cf6017bc3c881d1e6074b39d459)) (_J 7 (_J 6 (_W 0x117bc3d1b579e0e6cb239a593a4a3c0dab9ec073658ad12c081d1e6074b273659) (_J 6 (_W 0x40409) (_J 6 (_C 5 384 (_J 0 (_J 11 (_W _h0) (_J 11 (_W (_x0 _h0 106 0x4dabcdd453c8d1fe93e1f6e8e3b119a210ceb01)) (_J 11 (_W (_x0 _h0 106 0x4a10cddd09c8d1fe93e1f6ba5fb319a21039d01)) (_W (_x0 _h0 106 0x4fd8aa30d1fe93e1f6fa5fb119a210ceb01))))) (_W 0x8023c8500)) (_J 0 (_W 0x9cd960bde4f0fc734b15a2587362c1cd1685ef0f02103a3cc0e962b44b26d5e78) (_C 11 0 (_W 0x211bc209e0) (_W 0x136af3c1cd978dabcf439a58ad12c1ef31ec6d5cf0139b2c081d1e6074b2100)))) (_C 5 128 (_J 0 (_J 11 (_W (_x0 _h0 89 0x76380094b00117afe68b3ff6f41c8c92b)) (_J 11 (_W (_x0 _h0 89 0x9b579ba8a796c07d2e88ed51c762b893f2f41c8c92b)) (_J 11 (_W (_x0 _h0 89 0x94219bba1396c07d3a27edd1c762854bf2f41c8c92b)) (_W (_x0 _h0 89 0x9fb15466c07d2a27ed51c762b893f2f41c8c92b))))) (_W 0x100439400)) (_J 0 (_W 0x9cd960bde4f11eb44b0e6c5839a2d0bde1e0239a58103a3cc0e960e64b26d5e78) (_C 11 0 (_W 0x211bc209e0) (_W 0x136af3c1cd978dabcf75a2583de63d8dab9e00736581cd2c081d1e6074b2100))))))) (_J 16 (_C 5 0 (_C 0 0 (_W 0x121cc3c12b39e4dabcf342059dab2d568960734ba36ae7806d596440e8f303a5b) (_W 0x1357a3d18f09ec4ccb063be79ad12c0e6968998b431e078009996440e8f303a5b)) (_J 0 (_W 0x9cd964bde4fd5a2581cd2cb9b160e68b42f78781081d1e6074b46d5e78) (_C 11 0 (_W 0x211dc209e0) (_W 0xb6af9e1cd0bc06d5b3c8ad19e0e6cb2f78c7b36af3c0439a96481d4f220767b)))) (_J 16 (_W 0x411ca1) (_W 0x207e0ee1)))))) 23 ⟨A,B.1,B.2,C,E.1,E.2,F,G,H,K.1,K.2,L,M,N,O,P,U,V,W,b,d,f,n⟩ (by decide +kernel)
private theorem uDOg (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128) : 0<=uvE.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDOh (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (s:h=128) : 0<=uvE.value i v k r e g c x D:=by
 obtain ⟨S,t,L,u,E,f,y,M,o,j,B,z,P⟩:=p
 obtain ⟨l,b,Q,N,A,Ua,Ub,Uc,Ud,Ue,Uf,G,V,O,H,Ug,Uh,F⟩:=q
 have K:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 exact _goL 25 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2),a] [_q24,(_p _v9),_q36,_q2,_q25,_q26,_q27,_q31,_q8,_q9,_q1,_q0,_q6,_q32,_q3,_q4,_q28,(_p _v0),_q29,_q10,(_p _v2),(_p _v10),_q7,(_p _v12)] (_C 11 (-1) (_W 0x42c80be3) (_J 13 (_J 4 (_J 0 (_C 5 0 (_J 7 (_W _h1) (_W _h2)) (_J 7 (_W _h3) (_C 11 0 (_W 0x2115c0fc63) (_C 1 0 (_W (_x2 _h3 154 0x4e4b86354d0736d69880339 48 0x4fd31273100101)) (_W (_x0 _h2 63 0x681c0f24e620000103a00736c00029b802eb54039a5f7d050bede03c4a1)))))) (_J 0 (_W 0x52c60) (_W 0x1e1e2c15541e2b44bc266587362c8ad39e84ccb05685846003c00734b103a58))) (_J 4 (_C 5 0 (_J 16 (_J 0 (_J 7 (_W _h1) (_W _h2)) (_J 0 (_W 0x103f487e0) (_W 0xbffd1f23604f2977a7912f23e198a1e2c9ecf32f2e7a33143cdfb39e2a3284b071a278))) (_C 0 0 (_W 0x121cc3c12b39e0dabcf74205b81c2c8dab9e6074b1b565ddab2c568964039a59) (_W 0x9abd1e4c784f0fe070b231e07981d2c099960c77cf826658ad12c133160039a59))) (_J 7 (_J 0 (_W _h3) (_J 0 (_W (_xR _h3 8 4 0x966012ddf79c5cf06429b62c73385b3d3)) (_W 0x110d33cc0e1784ccb090259103d3c16ae9e44ccb0568581b573c00734b103a58))) (_C 11 0 (_W 0x2115c0fc63) (_C 1 0 (_J 0 (_W (_x2 _h3 154 0x4e4b86354d0736d69880339 48 0x4fd31273100101)) (_J 0 (_W 0x139b2c1b589f827bca7a1b583cc0e964dab8f873658ad12c80734b103858) (_W 0x181c2c16ae9f44ccb063be79103d3c08699e44ccb0568581b573c00734b103a58))) (_J 0 (_W (_x0 _h2 63 0x681c0f24e620000103a00736c00029b802eb54039a5f7d050bede03c4a1)) (_J 0 (_W 0x681c0f10e8278be87407938d13c1ef31e21cccf6c512794bbd3c3de31e2a3284b0719478) (_W 0x62064f11ce328fc6b9278a7a73cb8d89e06c3cf0a49e7912f23c5fb39e2a3284b071a278))))))) (_J 4 (_W 0x3dec5818843c40e96c4a3cf75a2596302c0ef59e4d4b8f318a59ef62c0dab9e0039a59) (_W 0x12c783c40e96c7224f75a2591332c18ef9e470f4f42665818f03c0dab9e0039a59)))) (_J 4 (_W 0x11c893c568973878b103a581332c0aaa9e4d38b4266582b42c1bf09e0039a59) (_J 4 (_J 16 (_W 0x11c893c568964ad0b5c3c5881d2c0999605554f269c5a1332c9bf09e0039a59) (_W 0x11c893d40e16863c0f103a581332c0aaa9e463c0f426658ad12c1bf09e0039a59)) (_J 4 (_W 0x30f058b882c40e96ab44b02dc67d4062c13499e452e0f28e2598782c0dab9e0039a59) (_W 0x116d43c40e96ab44b039127d1332c18ef9e5a64b426658e1e2c0dab9e0039a59)))))) 24 ⟨A,B,C,E,F,G.1,G.2,H,K.1,K.2,L,M,N,O,P.1,P.2,Q,S,V,b,f,j,l,o⟩ (by decide +kernel)
private theorem uDOi (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (q:h=128) : 0<=uvE.value i v k r e g c x D:=by
 obtain ⟨S,p,E,s,F,t,u,G,P,V,H,O,T⟩:=n
 obtain ⟨U,f,M,Q,y,A,z,Ua,Ub,Uc,K,B,W,Ud,N⟩:=o
 have C:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 exact _goL 26 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2),a] [_q19,_q20,_q21,_q8,_q9,_q1,_q2,_q0,(_p _v9),_q34,_q36,_q28,_q35,_q5,(_p _v12),_q6,(_p _v0),_q3,_q4,_q7,(_p _v10),_q22,_q10,(_p _v3)] (_J 0 (_W 0x115ee3e13119e06164f036b07820753d14ab49615a4b0a40e7836ab3cb87c9e46d60f03cb478) (_J 0 (_W 0x126233c0af71e06164f0c005c1b583d94ab49615a4b0f0567810873c8c019e46d60f040ea78) (_J 0 (_C 2 357 (_W 0x168ab8c2e0948912808) (_C 11 178 (_W 0x420a0be6) (_J 9 (_W _h4) (_J 9 (_W 0xb001648db8f193c58103b3e881d1ec20568cf07365839b2c2d0f1e2410b6207479) (_J 9 (_W 0x303a58db22d09479e7bd8b15a25a0462960734b0c60581b573c0ef59e48cccf3dec59) (_J 12 (_J 11 (_W (_x0 _h4 72 0x21524206eb00213802fe77b03e7044068ff794cbb35c49f96b01)) (_W 0x131e13c3f18f03c1cd162074b35a25831df3c40e1600266581cd2c099960998b28b727c)) (_C 3 0 (_W 0x1108164ced149e1fb68a1e4c2ccf281d67818563cc4d69963d50b06df4782b42c09862a686158f120258) (_C 5 334 (_W 0x168120fc384109890e21) (_C 11 179 (_W 0xa402384069428a400) (_J 11 (_W (_x0 _h4 159 0x14270021380855faf79)) (_W 0x4f7a4f47365b39c2e0f7a1e0e924f103a59ad12cfaa1600736581cd2d19891e15a44f27365a))))))))))) (_W 0x11ef43c7f516c7bacf10dc5814203c103a9e8a55a4b2a40e78283b3c8fa09e45080f15a658)))) 24 ⟨A,B.1,B.2,C.1,C.2,E,F,G,H,K,L,M,N,O,P,Q,S,T.1,T.2,U,V,W,f,p⟩ (by decide +kernel)
theorem uApY (height:h=128) : uvE.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDOf base cur height
 .exact uDOg base cur height
 .exact uDOh base cur height
 .exact uDOi base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row13_72043
section ProofsTEdgeCost14x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMk (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (o:h=256) : 0<=uyI.value i v k r e g c x D:=by
 obtain ⟨S,m,P,p,H,f,n,T,q,E,K,V,N⟩:=j
 obtain ⟨F,b,U,B,s,t,L,M,A,C⟩:=l
 have O:0<=h-256 /\ 0<=256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x):=by clear * - hn;omega
 exact _goL 18 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2)] [_q14,_q12,_q15,(_p _v10),(_p _v4),(_p (_g _v4)),(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 13 _v5) (_m 83 _v2)) (_m 96 _v8)) (_m 57 _v4)) (_m 13 _v0)) (_m 132 _v3)) (_m 38 _v7)) (_m 23 (_n 0))) (_m 34 _v10)) (_m 7 _v9)))),_q2,(_p _v9),_q23,_q13,_q3,_q4,_q11,_q33,_q1,(_p _v0),_q0,_q17,_q5,_q16,(_p _v2),(_p _v3),_q18] (_C 11 (-1) (_W 0x21408e403f) (_J 0 (_J 18 (_W 0x8be96ef47039e589e239e59e01e3301df2c3408e166a47433c58) (_W 0xb88e0414b01c055cb02ae59861e17011f2c14550e59475f038)) (_J 0 (_J 10 (_W 0xa90e039c18e20c721c9c8d42f8e017c589070) (_J 10 (_W 0x21409e0) (_J 10 (_W 0x1a51d8707250638831c8548701c6a03802f8b13) (_W 0xd28ec38392831c418e4a54871541c017c589070)))) (_J 2 (_C 5 0 (_J 1 (_J 9 (_W 0x4383f1052c17011f2c14550e59470e2381572c070) (_J 9 (_W 0x48fcbc1d447cb2840b894550e59470e2381572c070) (_J 9 (_W 0x548757c3c9a3043d821c542f8e017c588392) (_W 0x28448fcbc1d447cb2840b894550e59470e2381572c3b0)))) (_W 0x8031c00)) (_J 1 (_W 0x21c69470fc3a290eaa03802f8b107210639) (_C 11 0 (_W 0x423f90a1) (_W 0xdf8e03857901c418ed7c75520be2c41c8870)))) (_J 2 (_W 0x415c20) (_W 0x20be0ae2)))))) 24 ⟨A,B,C,E,F.1,F.2,G,H,K,L,M,N.1,N.2,O.1,O.2,P,S,T,U,V,b,f,m,n⟩ (by decide +kernel)
private theorem uDMl (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=256) : 0<=uyI.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDMm (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (n:h=256) : 0<=uyI.value i v k r e g c x D:=by
 obtain ⟨T,m,K,o,C,S,p,E,f,U,F,q,V⟩:=j
 obtain ⟨W,O,s,P,B,t,u,y,z,Ua,Ub,G,M,Q,N,Uc,Ud,A⟩:=l
 have L:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 exact _goL 20 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2),a] [_q25,_q24,_q2,_q0,(_p _v9),_q26,_q27,_q38,_q1,_q11,_q33,_q29,_q31,_q10,_q6,_q32,(_p _v2),(_p _v0),(_p _v10),_q3,_q4,_q7,(_p _v12),(_p _v3)] (_C 11 (-1) (_W 0x42c60de2) (_J 15 (_J 0 (_J 1 (_W 0xc98e59471ca39711cc18e1c470521c0b80701c02c471) (_J 1 (_W 0x290fc00) (_W 0xc98eb9472e2391672c388e0a4381700e038058651c470))) (_J 0 (_J 12 (_J 1 (_W 0xc98e59473ca38711cc18e1c470521c0b8070da1c471) (_J 1 (_W 0x11b52e6d0ea18b28e455cb8521c0b8071ee0e238) (_W 0xe00ec448b1dc4434b1dc0a4381700e1b438651c470))) (_C 11 0 (_W 0x21807e09e2) (_J 1 (_W 0xb28e394712638711cc18e1c470521c0b80701c02c471) (_J 1 (_W 0x24165d1052c89616994710d04b0b0521c0b8071ee0e238) (_W 0x22245cc01c77110d2c0ab960a4381700e1b438651c470))))) (_J 0 (_W 0x172020a581ac2d548eaf47a742581052c344c0e598360e05b0b220a58) (_W 0x23a45a651c288e5c47a24e581572c148702e01c3687220a58)))) (_J 0 (_W 0xc98e19470a239711cb18e0414b0521c0b807012c2cc70) (_J 0 (_W 0xe00e19470a239ee36c0414b0521c0b807012c2cc70) (_J 0 (_W 0x64c71903aa91e391bd1c8b3960544b0d09839661ec0648b32638) (_W 0xf70e99470a23d711cf501572c148702e01c368732638)))))) 24 ⟨A,B,C,E,F,G.1,G.2,H,K,L.1,L.2,M,N,O,P,Q,S,T,U,V.1,V.2,W,f,m⟩ (by decide +kernel)
private theorem uDMn (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (s:h=256) : 0<=uyI.value i v k r e g c x D:=by
 obtain ⟨m,d,F,t,B,u,y,N,O,T,C,L,n⟩:=o
 obtain ⟨U,q,P,Q,z,A,Ua,Ub,Uc,Ud,G,H,V,W,S⟩:=p
 have K:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 exact _goL 22 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2),a] [_q19,_q2,(_p _v9),_q38,_q1,_q34,_q20,_q21,_q11,_q33,_q5,_q0,(_p _v12),_q28,_q6,_q35,(_p _v10),_q7,_q22,_q30,(_p _v3),(_p _v0),_q3,_q4,_q10] (_J 0 (_W 0x2942a8762a6591772c6f017b2cb019645dcb22ee58021e40a84b033258) (_J 0 (_W 0xa50aa1c7901532d8bb9637908b9645dcb22ee58021e40a84b02f658) (_J 0 (_C 2 716 (_W 0x16caa8c281091292b08) (_J 5 (_W 0xb90afda391572c480e0424b2fa4591572c10716055cb1513c07f8b18c38) (_J 5 (_W 0x1d11e9701782c95396c98cb1023c2632c17b96098cb05422c70b1259) (_J 5 (_W 0xb907e24058ed1d8ab9624070212592b22c8ab96318702ae58a89e03fc59) (_J 13 (_W 0xb90afda3820e2c0ab9624070212597d22c8ab96455cb1513c07f8b18c38) (_C 5 664 (_W 0x25b8582a82e238176a470e4391092c5e8f0424b05b858686602d859) (_C 5 665 (_C 0 0 (_W 0x25b8582dc2c95417064cbb5238721c884962f47821259686602d859) (_W 0xc80e438290e2bb10364e40424b906380547f1)) (_J 15 (_W 0x5487354d0a7501072d5f14b1c0b416af904090911c5f0) (_C 11 358 (_W 0x1491868498a48100) (_W 0xec8e039b516c1c360f9884f2720260590e21c17c700aa)))))))))) (_W 0x418258e7d8ab15b1cb88e5c072b6395b1c14170c41c3b0)))) 25 ⟨A,B,C,E,F,G,H.1,H.2,K.1,K.2,L,N,O,P,Q,S,T,U,V,W,d,m,n.1,n.2,q⟩ (by decide +kernel)
theorem uB9P (height:h=256) : uyI.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDMk base cur height
 .exact uDMl base cur height
 .exact uDMm base cur height
 .exact uDMn base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxk : EdgeRate70 :=⟨142,929,-1071,-637,1376,-1296,425,2000,319,71⟩
private theorem uDOj (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (m:h=256) : 0<=uxk.value i v k r e g c x D:=by
 obtain ⟨L,n,P,o,E,U,l,V,p,F,N,Q,O⟩:=f
 obtain ⟨G,W,T,A,q,s,t,C,B,M⟩:=j
 have H:0<=h-256 /\ 0<=256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x):=by clear * - hn;omega
 exact _goL 22 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2)] [_q12,_q14,_q13,_q2,(_p _v10),(_p _v4),(_p (_g _v4)),_q11,_q33,(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 142 _v5) (_m 929 _v2)) (_m 1071 _v8)) (_m 637 _v4)) (_m 1376 _v0)) (_m 1296 _v3)) (_m 425 _v7)) (_m 2000 (_n 0))) (_m 319 _v10)) (_m 71 _v9)))),(_p _v0),_q15,(_p _v9),_q3,_q4,_q1,_q5,_q17,(_p _v2),_q0,_q16,_q18] (_C 11 (-1) (_W 0x42c60ae3) (_J 1 (_J 17 (_W 0xc34165900b230ca7884c2c258e8588b4d33ae58c702cb1d16053a8f2244879) (_W 0xc68e6dc0b09f458cf72d6a0e46db4f052bce587762c9de163230b35c459)) (_J 1 (_J 2 (_W 0x634727405a50f2d7b19e12c0634704f85913e2c2171606a0b11a39) (_J 2 (_W 0x43001) (_J 2 (_J 0 (_W 0xba096634763505a3a02c7b14d12c0404f85913e2c468e23472a1e58) (_W 0x6347c3505850f2d7b1a6f2c0404f85913e2c217162347285c58)) (_J 0 (_W 0xba096634763505a3a02d2689602027c2c89f1623471ec23470a1e58) (_W 0x6347c3505850f2e5379602027c2c89f1610b8b1ec2347085c58))))) (_J 11 (_C 5 0 (_W 0x4cf4b30ba5a1432c5a8f10b8b1ec06a0b032658113e1644f8b428659) (_J 0 (_W 0x18d1cba096239d0163d80d416157cb0227c2c89f1623474a1e58) (_C 11 0 (_W 0x2117c15c40) (_W 0x185d2c468e27a879650b8b1ec06a0b14de58113e1644f8b51a39)))) (_J 11 (_W 0x8ca1) (_W 0x20be303f)))))) 22 ⟨A,B,C,E,F,G.1,G.2,H.1,H.2,K,L,M,N,O.1,O.2,P,Q,T,U,V,W,l⟩ (by decide +kernel)
private theorem uDOk (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=256) : 0<=uxk.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDOl (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (l:h=256) : 0<=uxk.value i v k r e g c x D:=by
 obtain ⟨K,j,P,W,Q,S,m,E,b,T,F,n,o⟩:=d
 obtain ⟨U,L,p,O,B,q,s,t,u,y,z,G,M,N,Ua,Ub,Uc,A⟩:=f
 have C:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 exact _goL 24 5 [i,w,r,v,g,k,h,D,e,x,c,(0:ℤ),a] [_q25,_q24,_q11,_q33,_q0,(_p _v9),_q26,_q27,_q39,(_p _v0),_q10,_q29,_q32,_q6,_q1,_q2,(_p _v2),(_p _v10),_q7,(_p _v8),(_p _v12),(_p _v3)] (_C 1 262 (_J 12 (_J 0 (_J 1 (_W _h5) (_J 1 (_W 0x52000) (_W 0xb3a960850b69f458cf72c4bd160a63471a8388d1cd03960ef0b028058))) (_J 0 (_J 1 (_W _h5) (_J 1 (_W 0x6dc0b0428593bc2d67b9639d4b0531a38d41c468e620ee4b09f458) (_W 0xbdb160850b677258cf72c55d960a63471a8388d1cbc2960ef0b028058))) (_J 0 (_W 0x1b702c5e41604af4f0c745c84c2cb2d9632a0b0d0d66591622c25e164a290f36e058) (_W 0x8a329e0ef0b4428594fa2cd71161464b0531a38d41c468e73c4b36e058)))) (_J 0 (_W 0x90a160ef0b0cea584fa2c571161464b0531a38d41c468e4624b228058) (_J 0 (_W 0x2428583bc2c3db160ee4b15c4585192c14c68e350711a39fe228058) (_J 0 (_W 0x15242cb9c966c8cb09f65d6a32c741962a38b0914a3911b2c0b71645b84f2e7258) (_W 0xd37960ef0b44285a4fa2c571161464b0531a38d41c468e4becb2cea58))))) (_W 0x4ce8b0244e80b2d43a221a6391a82d007dcb3ec0508b069e5b)) 22 ⟨A,B,C.1,C.2,E,F,G.1,G.2,H,K,L,M,N,O,P,Q,S,T,U,W,b,j⟩ (by decide +kernel)
private theorem uDOm (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (f:h=256) : 0<=uxk.value i v k r e g c x D:=by
 obtain ⟨B,b,j,K,l,m,n,L,C,N,E,M,T⟩:=V
 obtain ⟨U,d,o,O,p,A,q,s,t,u,y,F,P,Q,z⟩:=W
 have G:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 exact _goL 24 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2),a] [_q19,(_p _v0),(_p _v12),(_p _v9),_q20,_q21,_q11,_q33,_q39,(_p _v8),_q0,_q5,(_p _v10),_q6,_q22,_q30,_q3,_q4,_q7,(_p _v3),_q10] (_J 0 (_W 0x830fc1c09f1646a0b1ec0ed8b015ba2c8bd163d80bd160d58b031658) (_J 0 (_W 0xa60e8187e0e44f8b3ec0ed8b011332c8bd163d80bd160d58b035058) (_J 0 (_C 11 358 (_W 0x24892798272c101b1e04890f8c745884c2c42e965a4cb00f22ca6781622c0b299e0714b1bea58) (_W 0x2215678a7b2dc2a968ef0b29f45812c2c45e160a05d78f43b858d41c0ee163260b15e38)) (_W 0x1f01c5b1960fc8b0e8658ef02c91451e3a78c0b36345827e2c58d1608118f09fa58)))) 21 ⟨A,B,C,E,F.1,F.2,G.1,G.2,H,K,L,M,N,O,P,Q,T.1,T.2,U,b,d⟩ (by decide +kernel)
theorem uBUO (height:h=256) : uxk.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDOj base cur height
 .exact uDOk base cur height
 .exact uDOl base cur height
 .exact uDOm base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost14x70
section ProofsTEdgeCost15x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMo (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase070 i v k r e w g a c x D h)
 (q:256<=h) : 0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨G,s,Q,t,K,b,n,d,u,C,M,O,N⟩:=o
 obtain ⟨E,S,P,B,y,z,H,A,T,L⟩:=p
 have U:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 exact _goL 19 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2)] [_q13,_q12,(_p _v10),(_p _v4),(_p (_g _v4)),_q37,(_p _v0),_q23,_q2,_q15,(_p _v9),_q3,_q4,_q5,_q17,_q1,_q16,_q14,_q11,(_p _v2),_q0,_q18] (_C 7 (-1) (_J 9 (_Z 22 9) (_J 9 (_J 14 (_W 0xc88e1d073663a5a037c58951d1f01492c0bd969a38073163a) (_W 0x8116b1d0819633c70b23a1618a38e31c8fe160a21872a63a)) (_C 11 (-1) (_W 0x42cc3047) (_J 1 (_J 0 (_W 0x3c4008815680209639521c0238a50631c290) (_J 0 (_W 0x1088e08e0) (_J 0 (_J 7 (_W 0x409292694b1c710521c0238a50631c010) (_J 7 (_W 0xcb8f8092914b1c35010521c0238a50631c010) (_J 7 (_W 0x52c74a49a52c71c40780238a50631c010) (_W 0xcb8e27a914b1c350105c1c0238a50631c010)))) (_J 7 (_W 0x4092930209638e20a43804714a0c63868) (_J 7 (_W 0xcb8f8092914b1c811020a43804714a0c63868) (_J 7 (_W 0x52c74a4c08258e3880f004714a0c63868) (_W 0xcb8e27a914b1c811020b83804714a0c63868))))))) (_C 11 0 (_W 0x42338cc1) (_J 0 (_W 0x204408318f1a008258e6d87008e294388290) (_J 0 (_W 0x1088e08e0) (_J 0 (_W 0xcb8e00847631ca914b1c35e00e011c528810) (_W 0xcb8e00847631ca914b1c812c01c0238a5168))))))))) (_C 11 (-1) (_W 0x42cc3047) (_J 17 (_J 14 (_W 0xca8e24470e8391492c0a4965680df16cf88bd969a38073163a) (_W 0xac8e408e28e3147220658cf1d8b1e31c8fe160a21872a63a)) (_J 17 (_W 0x2a4b880100200418c78d29639b61c0238a52) (_C 5 0 (_W 0xef1971c2913e02c4faa58e1ac880238a52) (_J 1 (_W 0x20460c70a42bf1069022b83804714a0c639) (_C 11 0 (_W 0x423b8cc1) (_W 0x1971c0135280458c7696386bc01c0238a52)))))))) 22 ⟨A,B,C,E.1,E.2,F,G,H,K,L,M,N.1,N.2,O,P,Q,S,T,U,b,d,n⟩ (by decide +kernel)
private theorem uDMp (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256<=h) : 0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDMq (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (n:256<=h) : 0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨E,o,V,p,C,M,q,H,m,W,F,s,O⟩:=j
 obtain ⟨b,P,t,Q,A,u,y,z,Ua,Ub,Uc,K,N,Ud,S,Ue,Uf,B⟩:=l
 have L:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 exact _goL 20 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2),a] [_q24,_q25,_q2,(_p _v0),(_p _v9),_q37,_q0,_q26,_q27,_q11,(_p _v2),_q29,_q3,_q4,_q10,_q6,_q31,_q1,(_p _v10),_q7,(_p _v12)] (_C 7 629 (_W 0xba8e7f8298e040cbb9e391232c810020502c04b0b1c63a) (_J 1 (_J 0 (_W _h6) (_J 0 (_W 0x290fc00) (_W 0x8819696470ea381372c810020502c278703ce58760a638))) (_J 1 (_C 11 (-1) (_W 0x2111c407e2) (_J 0 (_W _h6) (_J 0 (_C 5 0 (_W 0xef0971f2524b1c8b23e07c00d0445480f0) (_J 16 (_W 0x408418f58c7094b8b01a17070041480f0) (_C 11 0 (_W 0x210fc40ae2) (_W 0x233e5e1032ca98eb3c7804008140b01fc2c150591c530)))) (_W 0x22065da613838e91c810020502c0724b1c638760a638)))) (_J 1 (_W 0x654719e38be1c458ee6c791638791caa8e1a0f8670e085cb19e39) (_W 0xa51da1c298ec40cb5a4c0801028160fc079cb12239))))) 21 ⟨A,B,C,E,F,G,H,K.1,K.2,L,M,N,O.1,O.2,P,Q,S,V,W,b,m⟩ (by decide +kernel)
private theorem uDMr (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase370 i v k r e w g a c x D h)
 (W:256<=h) : 0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨B,b,V,d,C,f,j,L,E,M,F,N,l⟩:=T
 obtain ⟨Q,m,n,S,o,A,p,q,s,t,u,G,O,P,y⟩:=U
 have H:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 exact _goL 21 5 [i,w,r,v,g,k,h,D,e,x,c,(0:ℤ),a] [_q19,(_p _v0),_q2,(_p _v12),(_p _v9),_q20,_q21,_q11,_q37,_q0,(_p _v10),_q5,_q22,_q30,_q7,_q6,_q1] (_J 0 (_W 0x1fb1c82cc7021a598e1d08f259e51c470e51c154960810b025c58) (_J 0 (_W 0x69802cc73f6388e1d19639e51c470e51c154960810b021a58) (_J 0 (_W 0x33639be1d4a8e22c70aa386849cf1c1f0cf1c0bd9605a8b0f238) (_W 0x7b8830e01c086962d873d020e59bd1c470bd1c14a9608b0b0b238)))) 17 ⟨A,B,C,E,F,G.1,G.2,H,K,L,M,N,O,P,Q,S,V⟩ (by decide +kernel)
theorem uB9Q (height:256<=h) : uyJ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDMo base cur height
 .exact uDMp base cur height
 .exact uDMq base cur height
 .exact uDMr base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxl : EdgeRate70 :=⟨32718,215216,-247934,-147038,32718,-300000,98026,0,73519,16359⟩
private theorem uDOn (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase070 i v k r e w g a c x D h)
 (s:256<=h) : 0<=uxl.value i v k r e g c x D:=by
 obtain ⟨U,q,P,t,C,d,n,S,u,E,H,V,N⟩:=o
 obtain ⟨F,W,Q,A,y,z,T,B,K,L⟩:=p
 have M:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 exact _goL 31 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2)] [_q12,_q13,_q2,(_p _v10),(_p _v4),(_p (_g _v4)),_q40,(_p _v9),_q14,_q15,_q11,_q3,_q4,_q1,_q17,_q0,_q23,(_p _v0),_q5,_q16,(_p _v2),_q18,(_p _v3)] (_C 7 (-1) (_J 9 (_Z 23 9) (_J 9 (_J 14 (_W 0x882a0aae9dea45342965e9811b69f5c08db4faea3c3753020d6deb913f824c3459beaa6566fa93025d4eaba) (_W _h7)) (_C 11 (-1) (_W 0x21607e09e2) (_J 0 (_J 1 (_W _h8) (_J 1 (_W 0x21007e1) (_J 1 (_W _h9) (_W (_x2 _h9 143 0x2402b01 38 0x402b))))) (_C 11 0 (_W 0x211bc13c20) (_J 1 (_W (_x2 _h8 225 0xbfe69c3b5a94b16ea82dd 13 0x7db7)) (_J 1 (_W 0x21007e1) (_J 1 (_W _ha) (_W (_x2 _ha 89 0x2402b01 9 0x402b)))))))))) (_C 11 (-1) (_W 0x21607e09e2) (_J 8 (_J 14 (_W 0xbbd48a644150557a2965e9811b69f5c08db4fae841adbd7220d6deb813f824c3459beaa6566fa93025d4eaba) (_W (_x2 _h7 287 0x5 117 0xa05a8020000001))) (_J 8 (_W (_x0 _h7 117 0x8b7cbd2a928ff8f65cde24e7da9352ef24921b8e67f46ec4e1)) (_C 5 0 (_J 0 (_J 16 (_W 0x45fba53c6e692982a993f154c9e0ff98f0023e5d4c88f97260f21f5327d2ee98) (_J 16 (_W _hb) (_J 16 (_W (_x0 _h7 119 0x22fdd28b76383842a38382d650c0ad8b320202dfb00b322081)) (_W (_x2 _hb 282 0x554ccf 128 0x1555))))) (_W 0x4011e07e0)) (_J 0 (_W 0xbfe69e5a457d302fdd29d7fcd3e9a457a6cff98f0023e5d4c88f97261ff34f2927be98) (_C 11 0 (_W 0x211fc13c20) (_W (_x2 _ha 114 0x5bc40ed51f22b3adfe99d857c548e977924f5c10260b2e621 0 0x255fc03))))))))) 23 ⟨A,B,C,E,F.1,F.2,G,H,K,L,M,N.1,N.2,P,Q,S,T,U,V,W,d,n,q⟩ (by decide +kernel)
private theorem uDOo (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256<=h) : 0<=uxl.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDOp (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase270 i v k r e w g a c x D h)
 (t:256<=h) : 0<=uxl.value i v k r e g c x D:=by
 obtain ⟨W,b,O,u,E,d,y,F,p,l,G,z,N⟩:=q
 obtain ⟨m,o,S,P,A,Ua,Ub,Uc,Ud,Ue,Uf,H,f,Q,B,Ug,Uh,K⟩:=s
 have C:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 .linarith only[U,N,E,d]
 .obtain Q|Q:=Q
  .obtain K|K|K|K:=K
   .obtain A|A|A:=A
    .obtain n|n:=lt_or_ge k 1
     .obtain B|B:=B
      .obtain M|M:=lt_or_ge e 1
       .linarith only[L,M,G,P,A,H,Q,B,C,d,F]
       .obtain T|T:=lt_or_ge i 1
        .linarith only[U,n,M,T,b,N,H,F]
        .obtain V|V:=lt_or_ge k 0
         .linarith only[U,M,V,b,N,O,H,F]
         .linarith only[L,U,T,V,G,N,P,A,Q,B,C,E]
      .linarith only[L,n,G,P,A,O,H,Q,B,C,E,F]
     .obtain B|B:=B
      .linarith only[L,U,n,W,G,N,P,A,Q,B,C,E]
      .obtain M|M:=lt_or_ge ((r-e)/2) 1
       .linarith only[M,N,B,E]
       .linarith only[L,M,W,G,N,P,A,O,H,Q,C,E,F]
    .linarith only[A,K,C]
    .linarith only[L,W,G,A,O,H,f,K,C,E,d,F]
   .obtain j|j:=lt_or_ge k 1
    .obtain S|S:=S
     .obtain A|A|A:=A
      .obtain M|M:=lt_or_ge e 1
       .linarith only[L,M,G,o,P,A,H,Q,C,d,F]
       .obtain T|T:=lt_or_ge i 1
        .linarith only[U,j,M,T,b,N,H,F]
        .obtain V|V:=lt_or_ge k 0
         .linarith only[U,M,V,b,N,O,H,F]
         .linarith only[L,U,T,V,G,N,P,A,O,Q,C,E]
      .linarith only[S,A,C]
      .linarith only[L,j,G,S,A,O,H,f,C,E,d,F]
     .obtain B|B:=B
      .obtain M|M:=lt_or_ge e 1
       .linarith only[L,M,G,S,P,H,B,K,C,d,F]
       .obtain T|T:=lt_or_ge i 1
        .linarith only[U,j,M,T,b,N,H,F]
        .obtain V|V:=lt_or_ge k 0
         .linarith only[U,M,V,b,N,O,H,F]
         .linarith only[L,U,T,V,G,N,S,P,B,K,C,E]
      .linarith only[L,j,G,S,P,O,H,B,K,C,E,F]
    .obtain S|S:=S
     .obtain A|A|A:=A
      .obtain B|B:=B
       .linarith only[L,U,j,W,G,N,P,A,Q,B,C,E]
       .obtain T|T:=lt_or_ge ((r-e)/2) 1
        .linarith only[T,N,B,E]
        .linarith only[L,T,W,G,N,P,A,O,H,Q,C,E,F]
      .linarith only[S,A,C]
      .linarith only[L,W,G,S,A,O,H,f,C,E,d,F]
     .obtain B|B:=B
      .linarith only[L,U,j,W,G,N,S,P,B,K,C,E]
      .obtain M|M:=lt_or_ge ((r-e)/2) 1
       .linarith only[M,N,B,E]
       .linarith only[L,M,W,G,N,S,P,O,H,K,C,E,F]
   .clear * - b G m O H Q K C E F p l L; omega
   .linarith only[L,W,G,m,O,H,Q,K,C,E,F,l]
  .obtain K|K|K|K:=K
   .linarith only[L,G,o,P,O,H,f,Q,K,C,E,F]
   .linarith only[L,G,o,P,O,H,f,Q,K,C,E,F]
   .linarith only[L,b,G,m,O,H,f,K,C,E,F,p,l]
   .linarith only[L,W,G,m,O,H,f,K,C,E,F,l]
private theorem uDOq (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase370 i v k r e w g a c x D h)
 (d:256<=h) : 0<=uxl.value i v k r e g c x D:=by
 obtain ⟨f,O,B,j,F,l,m,G,C,L,H,P,n⟩:=W
 obtain ⟨M,o,p,V,q,A,s,t,u,y,z,E,Q,S,Ua⟩:=b
 have N:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 exact _goL 31 5 [i,w,r,v,g,k,h,D,e,x,c,(0:ℤ),a] [_q19,_q1,(_p _v12),_q20,_q21,_q2,_q0,(_p _v9),_q40,(_p _v10),_q7,_q11,(_p _v3),_q5,_q22,_q30,_q6] (_J 0 (_W _hc) (_J 0 (_W (_x2 _hc 204 0x12d922704982c46d3f0ce3952b8e1cf50901 9 0x4fd3)) (_J 0 (_C 2 716 (_W 0x16ca812116228282808) (_C 7 (-257) (_W 0x11d2b3e3cbdea6125eb5332f7ca9859bea4c3409fc12611212d3025d4eab9a59dd4c52ceea629677530c232298) (_W 0x1a78654c1e5ef27047551331719e987da484c540dfa82614f1c13034f6e2b9c36b04c61b582630dac130df47e98))) (_W 0xae756a60c5ce131847a098166fb55c8add99ae6c1449302c0efa21326521deb9141adb5c0a0d6dae0506b6d70efa2298)))) 17 ⟨A,B,C,E.1,E.2,F,G,H,K,L,M,N,O,P,Q,S,V⟩ (by decide +kernel)
theorem uBUP (height:256<=h) : uxl.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDOn base cur height
 .exact uDOo base cur height
 .exact uDOp base cur height
 .exact uDOq base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost15x70
section ProofsTEdgeCost12x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMc (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=128) : 0<=uyG.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,d,m,f,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have S:0<=h-128 /\ 0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x):=by clear * - hn;omega
 exact _goL 18 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2)] [_q12,_q13,(_p _v10),(_p _v4),(_p (_g _v4)),_q23,_q14,(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 16 _v5) (_m 105 _v2)) (_m 121 _v8)) (_m 72 _v4)) (_m 147 _v0)) (_m 165 _v3)) (_m 48 _v7)) (_m 172 (_n 0))) (_m 36 _v10)) (_m 8 _v9)))),(_p _v0),_q3,_q4,_q2,_q5,(_p _v9),_q8,_q9,_q15,_q16,_q1,_q17,(_p _v2),_q0,_q18] (_C 11 (-1) (_W 0x21408e0057) (_J 6 (_J 19 (_W 0xef0e2f87259658ce6238587a1de3825c2db410616459cb3663a) (_W 0x8d114a2c0d716ea8707423c702d45a3372c1409d1675c72d63a)) (_J 6 (_J 1 (_W 0xb40e690703486864bc0e849cb001a3f45a84d1) (_J 1 (_W 0x210fc81) (_J 1 (_C 5 384 (_J 0 (_J 5 (_W 0x11a791341e07504380b40e3e8b501a14838) (_J 5 (_W 0xf88f469e44d2781c410e02343e8b501a14838) (_J 5 (_W 0x1781de44d0781d2100b40e3e8b501a14838) (_W 0xf88e27e44d2781c490e02343e8b501a14838)))) (_W 0x4009e519c00)) (_J 0 (_W 0x468688e1fcd1c89a0345a071243817d16a34838) (_C 11 0 (_W 0x211dc009e0) (_W 0x1f11c0d6a41e644d2781c09b9605f45a80d1)))) (_C 5 128 (_J 0 (_J 5 (_W 0x11a9341e075043800d0681c7d16a1914838) (_J 5 (_W 0xf88f46a4d2781c410e00340687d16a1914838) (_J 5 (_W 0x1781e4d0781d21000d0681c7d16a1914838) (_W 0xf88e2bcd2781c490e00340687d16a1914838)))) (_W 0x8013c0fca0)) (_J 0 (_W 0x468688e1f8d29a0345a071243817d16a1914838) (_C 11 0 (_W 0x211dc009e0) (_W 0x1f11c0d6a41ecd2781c09b9600347e8b50c9))))))) (_J 16 (_C 5 0 (_W 0x235c593c72cd20e190777e3a5a63c6585c1c24520e447cb31e3a) (_J 0 (_W 0x11a3a23e9a592345a071243817d16a34838) (_C 11 0 (_W 0x211fc009e0) (_W 0xf88e0683fa41ccd2cb781c09b9600347e8b52)))) (_J 16 (_W 0x4207e6) (_W 0x207e1077)))))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K,L.1,L.2,M,N,O,S.1,S.2,U,V,W,b,d,f,m⟩ (by decide +kernel)
private theorem uDMd (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128) : 0<=uyG.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDMe (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (o:h=128) : 0<=uyG.value i v k r e g c x D:=by
 obtain ⟨K,p,M,n,f,Q,q,C,j,S,E,s,b⟩:=l
 obtain ⟨U,F,t,P,B,u,y,z,Ua,Ub,Uc,G,N,O,T,Ud,Ue,A⟩:=m
 have L:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 exact _goL 20 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2),a] [_q25,_q24,_q0,(_p _v9),_q10,_q26,_q27,_q41,(_p _v0),_q8,_q9,_q1,_q29,_q32,_q6,(_p _v2),(_p _v10),_q31,_q7,_q3,_q4,_q2,(_p _v12),(_p _v8)] (_C 2 198 (_C 1 131 (_J 13 (_J 0 (_J 1 (_J 17 (_W 0x4454b374386b1cc78efe07052342607074068351) (_W 0x4528b4d6388f1c88a968a78b052342607074068351)) (_J 1 (_W 0x290fc00) (_W 0xdd0ea3c7022a5911f2c107160a4684c0e0e80d06b1c350))) (_J 0 (_C 11 (-1) (_W 0x4300407f) (_J 1 (_W 0x24565e1152e358e168715cc54cb0523406b8b074068351) (_J 1 (_W 0x915978454b75c1ac7a31058291a035c583a0341ac711e38) (_W 0xef0e9ac7022a59d71c119160a4684c0e0e80d06b1c350)))) (_J 0 (_W 0x114a2d90e966cc75de3932292c581592c34608e7f870f42207229458) (_W 0x88a968934b2d63a8f1d8ba96348148d01ae2c1d01a229458)))) (_J 0 (_W 0x2d638ba1c478e0454b30c054cb052342607074068b50) (_J 0 (_W 0x5ac71bc386b1c08a966a054cb052342607074068b50) (_J 0 (_W 0x40118447688e0) (_W 0x22a65d3d52cb58ee3c7022a592fd2c948d0981c1d01a241c58))))) (_W 0xdd0e5507c74668af8e0b85f8e821c4723c0687f2)) (_W 0x1ba1c3f6a3f463c7022a5811f2c907160a4684c0e0e80d2)) 24 ⟨A,B,C,E,F,G.1,G.2,H,K,L.1,L.2,M,N,O,P,Q,S,T,U,b.1,b.2,f,j,n⟩ (by decide +kernel)
private theorem uDMf (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (n:h=128) : 0<=uyG.value i v k r e g c x D:=by
 obtain ⟨K,f,S,T,o,p,q,E,F,U,G,L,s⟩:=j
 obtain ⟨Q,M,O,P,t,A,u,y,z,Ua,Ub,B,V,m,N⟩:=l
 have C:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 exact _goL 20 5 [i,w,r,v,g,k,h,D,e,x,c,(0:ℤ),a] [_q19,_q20,_q21,_q8,_q9,_q0,(_p _v12),(_p _v9),_q41,(_p _v0),_q5,_q10,_q35,_q28,_q6,_q7,_q1,(_p _v8),(_p _v10),_q22,(_p _v3),_q30] (_J 0 (_W 0x580731a3a6b1d0308f1c087960a0e83c0e0e88f7965e0710a38) (_J 0 (_W 0x1601c358e2347284c18887960a0e83c0e0e8b38e5e0711e38) (_J 0 (_C 2 357 (_W 0xb4d59444472808912808) (_C 0 0 (_C 2 358 (_W 0xb4152644472808912808) (_J 12 (_J 13 (_W 0x1b31c0f0960c87f0e3bc7028658687a029458881cbc2964528b18238) (_W 0x1601c4f6a054144714c2683d0e0191919021e5ac9)) (_W 0xd98e4c8096968528b1fc38ef1c0ac961a1e8c40e028528b18238))) (_W 0x4880b1e03dcd1cb58ea60711e39283a16418815196ac8150))) (_W 0x35c5730b068e587952d0e396dafcb1baa586a023e584952d32f965254b047e58)))) 22 ⟨A,B.1,B.2,C.1,C.2,E,F,G,H,K,L,M,N,O,P,Q,S,T,U,V,f,m⟩ (by decide +kernel)
theorem uB9N (height:h=128) : uyG.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDMc base cur height
 .exact uDMd base cur height
 .exact uDMe base cur height
 .exact uDMf base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvD : EdgeRate70 :=⟨10934,71711,-82645,-49074,10934,-100000,32716,10934,24537,5467⟩
private theorem uDOX (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (p:h=128) : 0<=uvD.value i v k r e g c x D:=by
 obtain ⟨U,n,P,q,C,j,o,Q,s,E,L,V,H⟩:=l
 obtain ⟨F,d,W,A,t,u,O,M,B,K⟩:=m
 have N:0<=h-128 /\ 0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x):=by clear * - hn;omega
 exact _goL 27 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2)] [_q12,_q14,_q2,(_p _v10),(_p _v4),(_p (_g _v4)),(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10934 _v5) (_m 71711 _v2)) (_m 82645 _v8)) (_m 49074 _v4)) (_m 10934 _v0)) (_m 100000 _v3)) (_m 32716 _v7)) (_m 10934 (_n 0))) (_m 24537 _v10)) (_m 5467 _v9)))),_q3,_q4,_q15,(_p _v9),_q13,_q8,_q9,_q23,_q1,_q0,(_p _v0),_q5,_q17,_q16,(_p _v2),(_p _v3),_q18] (_C 11 (-1) (_W 0x42819ca2) (_J 1 (_J 19 (_W 0xab89326d79c6d304fdf6996e803c2f38da68be67932d58c7b683be794c8ef9e261938a130af13499) (_W 0x9b9892605fd8d307d20e982ab53c1f483a68723e13280207b2823f154c88fc5260f21f930690b899)) (_J 1 (_J 11 (_W 0x11181e4c155a9e861a7d3230d3e9a2ab53c3fe59e05568f60bfb13cafec1e050b5130556a79) (_J 11 (_W 0x21009e1) (_J 11 (_J 0 (_W _hd) (_C 11 0 (_W 0x42479420) (_W _he))) (_J 0 (_W (_x0 _hd 29 0x1ff780c136f6723bc78bcf034805d5b400000001)) (_C 11 0 (_W 0x42479420) (_W (_x0 _he 1 0x7fde03017779ca394e2f3c0d200756d01))))))) (_J 9 (_C 5 0 (_J 0 (_J 14 (_W 0x2556a79373124da0081e05fd8d345047e2a9911f8a4c1e43f260aad4f07d20e98) (_J 14 (_W 0x2f21fa987e556a79556b3da0081e05fd8d32790fc982823f154c88fc5264aad4f07d20e98) (_J 14 (_W 0x48c0f534ae24c9d142d44c1b989260dcc4936556a78ff973d040bfb1a66fec4f050b529a) (_W 0x555acf2f21fa987e556a79556b3da0081e05fd8d32790fc982823f154c88fc52660084f07d20e98)))) (_W 0x8031c00)) (_J 0 (_W (_x0 _hd 138 0x48c0d060f2f84942842bf0118ffbc00d52203)) (_C 11 0 (_W 0x424f9420) (_W 0x5b9895315cfa41d30556a783e9074e20081e05fd8d326e624982823f154c88fc526155acf0556a79)))) (_J 9 (_W 0x4407e1) (_W 0x20ce204f)))))) 24 ⟨A,B,C,E,F.1,F.2,G,H.1,H.2,K,L,M,N.1,N.2,O,P,Q,U,V,W,d,j,n,o⟩ (by decide +kernel)
private theorem uDOY (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128) : 0<=uvD.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDOZ (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (q:h=128) : 0<=uvD.value i v k r e g c x D:=by
 obtain ⟨U,o,O,s,L,T,t,C,p,d,E,u,Q⟩:=m
 obtain ⟨l,V,H,P,A,y,z,Ua,Ub,Uc,Ud,F,S,B,K,Ue,Uf,M⟩:=n
 have N:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 exact _goL 27 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2),a] [_q24,_q32,_q0,(_p _v9),_q26,_q27,_q42,_q28,_q31,_q2,_q25,_q8,_q9,_q1,_q6,_q3,_q4,_q29,(_p _v2),(_p _v0),_q10,(_p _v10),_q7,(_p _v3),(_p _v12)] (_C 11 (-1) (_W 0x4382604f) (_C 1 133 (_J 10 (_J 1 (_J 0 (_J 8 (_W _hf) (_C 11 0 (_W 0x2115cc0047) (_W (_x0 _hf 137 0x2f1e5db7dc3b27301da700000000020aeac03)))) (_J 0 (_W 0x29009e0) (_W _hg))) (_W (_x2 _hg 121 0x49fbf03f7c8b0f1b6e9be95ef1b342e2a35c00000000f60d 0 0x21d84801))) (_J 10 (_J 8 (_J 7 (_J 1 (_J 0 (_W _hf) (_J 0 (_W 0x52cc0) (_W (_x0 _hg 113 0xe6834001199a03000000108be00006da6c00f28411b178471)))) (_W 0x8bfb1a6847e29306e62499744a3c9a42e261d7d0f0bfb078292ab53c20081e0aad4f03e75c99)) (_W (_xL _hf 4 1 0xc52cc80017bac1fcafcd3800e7e24df6c49fdd736fd))) (_C 11 0 (_W 0x2115cc0047) (_J 7 (_J 1 (_J 0 (_W (_x0 _hf 137 0x5b98953e877d51d94e47081da7000000000a0aeac07)) (_J 0 (_W 0x52cc0) (_W (_x0 _hg 113 0x21199a03296640108be00006da6c0081c5b1b178471)))) (_W 0xbafa1e85fd8d3423f1498373124cba251e4ef94532bfb078292ab53c20081e0aad4f03e75c99)) (_W 0xb7312a78aad4f077ca29b373124c08fc5260ef945342fec69a11f8a4c14955a9e10040f0556a7a)))) (_J 10 (_W 0x22700796bbc3ccbc99e17f60f6ff967bd8073c88d8c261aef0f02303c9a0164a9e45568f0574a7a) (_W 0x993d5a6047e2932ebe87917f634d9f483a67a254f03e75c983485c4d14955a9e10040f0556a7a)))) (_W 0x8f9d7268bc8a9327fca7bff973d3fe59e0bcd19303fe5e9a2303d4d0409852a64aad4f186107a))) 25 ⟨A,B,C,E,F.1,F.2,G,H,K,L,M,N.1,N.2,O,P,Q.1,Q.2,S,T,U,V,d,l,o,p⟩ (by decide +kernel)
private theorem uDOa (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (q:h=128) : 0<=uvD.value i v k r e g c x D:=by
 obtain ⟨p,P,C,s,K,t,u,E,F,Q,L,N,b⟩:=n
 obtain ⟨S,y,U,O,z,B,Ua,Ub,Uc,Ud,A,G,V,W,Ue⟩:=o
 have H:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 exact _goL 30 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2),a] [_q34,_q19,_q1,_q0,(_p _v12),_q20,_q21,_q8,_q9,_q2,(_p _v9),_q42,_q5,_q6,(_p _v3),(_p _v10),_q7,_q28,_q22,_q30,_q3,_q4,(_p _v0)] (_J 1 (_W 0x158743c7e141f08fc55305fd8e988880213c2efe7a6699b3d3266d2698336934c40109e0cda4d305987a99) (_J 1 (_W 0x158743c7e141e6349cf047e2a9b8880213c2efe7a648d27d3266d2698336934c40109e0cda4d305fd8e99) (_J 1 (_C 11 179 (_C 2 358 (_C 0 0 (_W 0x94343f894e1225050109) (_J 0 (_W _hh) (_J 0 (_W 0x158743c7e141e6349cf047e2a9b8880213c2efe7a648d27d3266d2698336934c40109e0cda4d325fd8e98) (_J 0 (_W 0x1327ab4c0ef9e26062079324fdf698686ac63c2bc4d266068ad326e62498373124c0b6c5260dcc493240b0e98) (_C 1 666 (_C 11 178 (_W 0x8156c89ac69122505002809) (_W 0x3181ee981ff5a4c362aba62a6a8f68c0f69c129a14caae09e07fcbd3090aad67c154824c0aa41265869fd3355ae78)) (_W 0x94844fad02802809)))))) (_J 0 (_W _hh) (_J 0 (_W 0xa3499f046e0f0bfa07abfb13d84155a9e08332d37c64678e3233c155a9e38c8cf3ff2e78) (_J 0 (_W 0x8c40f261f94a18a60a7bb9346fd2698a8957c3c3d46c26526a05327d20e983e9074c0d8aaa60fa41d3246f6298) (_C 3 0 (_J 17 (_W 0x1506e84d0c40f26077cf1304fdf698686ac63c2bc4d264507ebd726e62498373124c0b6c5260dcc493040b0e99) (_W 0x4fa41d306e6249e11f8a4d88fc52605fd8d30508020783485c4c4d316a70aad4f4556a78)) (_W 0xd48116c8e69122505002809)))))) (_W 0x341ba298533204ca83742788fc55305fd8e988880213c0c4e8263839f53423f149811f8a4c5aa21e194aad30d48a79)) (_W 0xd7f31e0acb11344e0829914e374c27efba60086ac69e26459d3299a46994772b4c23b95a651dcad303563699)))) 23 ⟨A,B,C,E,F,G.1,G.2,H.1,H.2,K,L,M,N,O,P,Q,S,U,V,W,b.1,b.2,p⟩ (by decide +kernel)
theorem uApX (height:h=128) : uvD.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDOX base cur height
 .exact uDOY base cur height
 .exact uDOZ base cur height
 .exact uDOa base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxj : EdgeRate70 :=⟨10310,67572,-77881,-46395,100000,-94498,30930,100000,23198,5155⟩
private theorem uDOb (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=128) : 0<=uxj.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,U,b,A,s,t,F,B,G,V⟩:=l
 have S:0<=h-128 /\ 0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x):=by clear * - hn;omega
 exact _goL 27 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2)] [_q12,_q13,(_p _v10),(_p _v4),(_p (_g _v4)),_q23,_q14,(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 10310 _v5) (_m 67572 _v2)) (_m 77881 _v8)) (_m 46395 _v4)) (_m 100000 _v0)) (_m 94498 _v3)) (_m 30930 _v7)) (_m 100000 (_n 0))) (_m 23198 _v10)) (_m 5155 _v9)))),(_p _v0),_q3,_q4,_q2,_q5,(_p _v9),_q8,_q9,_q16,_q15,_q1,_q17,_q0,(_p _v2),_q18] (_C 11 (-1) (_W 0x21209e0057) (_J 6 (_J 19 (_W 0x93108a6471e1d30dde969817893d965d4a6192b8f04b832985f11c4db4293e1a64e28993238a2a9a) (_W 0x94229e0d0085307649a9b1ad654c1e341e05a9d530721549a7cd5b4c1418beda6487ec13221fb29a)) (_J 6 (_J 1 (_W 0x1107f34d0b890a64a114f2508a7814223c8981c268b3ded30028453cda9d1e56a74f0f1a279) (_J 1 (_W 0x210fc81) (_J 1 (_C 5 384 (_J 0 (_J 5 (_W _hi) (_J 5 (_W (_x0 _hi 109 0x93038a32b05bb6ac03fff5c2fd919de4e52ef363102fb77)) (_J 5 (_W (_x0 _hi 143 0x3b46a9dab00fffd70bf2467793b083c7)) (_W (_x0 _hi 109 0x97a29e8c6ac03fff5c2fd919de4e518c2a3102fb77))))) (_W 0x4009e519c00)) (_J 0 (_W _hj) (_C 11 0 (_W 0x211dc009e0) (_W 0x1260714c14229f85c4853828447878d13d0981c260bdf05302b53a3cad4e9e0a114f00)))) (_C 5 128 (_J 0 (_J 5 (_W (_x2 _hi 133 0x2d9e6006bd2b8d92eeece57c6d979 38 0x3c67)) (_J 5 (_W (_x2 _hi 109 0x93038a32b05bb475e5fd9e104458b30a237935ba692fb77 38 0x3c67)) (_J 5 (_W (_x2 _hi 133 0xed1aa7475e5ff9e10444aaf0f657c6d979 38 0x3c67)) (_W (_x2 _hi 109 0x97a29e8c475e5fd9e104458df69a37935ba692fb77 38 0x3c67))))) (_W 0x8013c0fca0)) (_J 0 (_W (_x0 _hj 29 0xa128036cf300284a804e0ec2123f3571993369defbe9c029d7e01)) (_C 11 0 (_W 0x211dc009e0) (_W 0x1260714c14229f85c4853af1a27a130384c17be0a600508a79b53a3cad4e9e05088f00))))))) (_J 17 (_C 5 0 (_W 0x8ec932653038d32d00c78b8903d78d19eca114f64c0e298e38c3c045c481e45a9d5336a767a) (_J 0 (_W (_x0 _hj 167 0x128453c11577f5d6bb9b391b3cc06d9e601)) (_C 11 0 (_W 0x211fc009e0) (_W 0xa6071a614220fa12e23f4c78d19eca114f64c0e2985ef7c4c0428449e45a9d5336a767a)))) (_J 17 (_W 0x4407e6) (_W 0x4c2077)))))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K,L.1,L.2,M,N,O,S.1,S.2,U,V,W,b,d,f,m⟩ (by decide +kernel)
private theorem uDOc (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128) : 0<=uxj.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDOd (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (l:h=128) : 0<=uxj.value i v k r e g c x D:=by
 obtain ⟨C,m,N,n,b,Q,o,E,d,T,F,p,W⟩:=f
 obtain ⟨U,G,q,P,B,s,t,u,y,z,Ua,H,O,M,S,Ub,Uc,A⟩:=j
 have K:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 exact _goL 29 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2),a] [_q25,_q24,(_p _v0),_q0,(_p _v9),_q10,_q26,_q27,_q8,_q9,_q43,_q32,_q1,_q29,_q6,(_p _v2),_q31,(_p _v10),_q7,_q3,_q4,_q2,(_p _v12)] (_J 11 (_J 0 (_J 1 (_J 16 (_W _hk) (_W (_x2 _hk 178 0xf79c804369c80274182000000001 34 0x47ab1))) (_J 1 (_W 0x53800) (_W 0x9578c274756ad322d4ea9a292d4f74c94229e0ec9353078d07828453c1584ba6043f6530b53c78))) (_J 0 (_C 11 (-1) (_W 0x4240407f) (_J 1 (_W (_x2 _hk 113 0x2abc63b1db75440a524aa21b273f16632e2000000000002b179 34 0x13a93)) (_J 1 (_W 0xaaf18a6cabc613722107810fd94d9594229e0ec9353078d07828453c20d86a6043f59302d4ea98) (_W 0x9182526443f593055e30992921fb94c94229e040cd13078d07828453c2dd27a6043f6530b53c78)))) (_J 0 (_W 0x1340214daa91b2607145538474c7825c194c34dc43aa6079e8532360049864ae3c0ac3fa60eed19326804298) (_W 0xae58426043f653855e309816a754c149d5aba64a114f020668983c683c14229e0e2811326804298)))) (_J 0 (_W (_x2 _hk 161 0x443e4fc1a98e4357091c736b9d772e0c0e7c5 0 0x4ea4c02000001)) (_J 0 (_W (_x2 _hk 161 0x443e4fc1a53a2357091c7374b27f2e0de0e05 0 0x4ea4c02000001)) (_J 0 (_W 0x11d5ab4d93ea526071455364b83298206ee4cb4a3a13a63d7f4f2360049864ae3c6fd69e12b3a9323ab5698) (_W 0x97b0e26043f65362d4ea982af184c94eb359e4a114f020668983c683c14229e0e2811323ab5698))))) 23 ⟨A,B,C,E,F,G,H.1,H.2,K.1,K.2,L,M,N,O,P,Q,S,T,U,W.1,W.2,b,d⟩ (by decide +kernel)
private theorem uDOe (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (s:h=128) : 0<=uxj.value i v k r e g c x D:=by
 obtain ⟨K,f,j,T,l,t,u,E,F,O,G,L,m⟩:=p
 obtain ⟨P,Q,U,S,y,A,z,Ua,Ub,Uc,M,B,W,n,V⟩:=q
 have C:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 exact _goL 30 5 [i,w,r,v,g,k,h,D,e,x,c,((r-e)/2),a] [_q19,_q20,_q21,_q8,_q9,_q0,(_p _v12),(_p _v9),_q43,(_p _v0),_q5,_q34,(_p _v10),_q7,_q10,_q6,(_p _v8),_q28,_q35,_q22,(_p _v3),_q1,_q2,_q3,_q4,_q30] (_J 0 (_W _hl) (_J 0 (_W (_x0 (_xR _hl 4 219 0x4fb71404e21d801) 0 0x3e0327cbbd8c262001f331)) (_J 0 (_C 2 357 (_W 0x16c28ae8e2808912808) (_C 0 0 (_C 2 358 (_W 0x1682e4e8e2808912808) (_J 11 (_W _hm) (_J 11 (_W 0x475131311c47e8138819a69831d4d4c21fb3a616a75d3353c5c980a1e346785ce084c11847a6d73821304fbae98) (_J 11 (_W 0x91d31e1f8e9d4a60bd8713038a2a981e7a14c12e0ca60e5e7d30d0c95c78340214c0ac3fa65e52dd326804299) (_C 11 179 (_J 17 (_W (_x0 _hm 191 0x557e270080b5e00942cc006000000002cd9)) (_J 18 (_W 0x1206694c221ab26c40cd13a7649a9810fd64c887eca6ca114f02d4ea9841b0d4c141e341e4a114f123fb69c) (_W 0x23a7529ce9d43c9e831ec764993848fae98b53b3cf8d19e38e30f010508a79b8903c94566a6476499302412a98))) (_W 0x32ecca9d4bb324f63ba1e087ecd30bf44e9b2d4eb4c3932226221e344f021fac98ab283c6a590a6843f5930c95a78)))))) (_C 5 331 (_W 0x12946d4c8c89da7471c6536206689aed8e3c087eca645a9d5325078d0781869f4c0c34fa6492f153230d3e99) (_W 0x1105c64c2a15aa6295c4f846aea9eaccd3cda9d9e7c68cf210508a78b53a3ca3de526ad4e8f16a7478)))) (_W 0xc3a61f59f46134e43ae98241fd4d20e8ea661fb0d3024ab4ab82202d4ea9864cad4d3fac7a65932b5305a9d698)))) 26 ⟨A,B.1,B.2,C.1,C.2,E,F,G,H,K,L,M,O,P,Q,S,T,U,V,W,f,j,l,m.1,m.2,n⟩ (by decide +kernel)
theorem uBUN (height:h=128) : uxj.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDOb base cur height
 .exact uDOc base cur height
 .exact uDOd base cur height
 .exact uDOe base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost12x70
