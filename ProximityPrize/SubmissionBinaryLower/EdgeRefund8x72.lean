import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _h0:=0x9700a4308520040f803205964810c8
private def _h1:=0x4b8050022308520040f8032059091c9
private def _h2:=0xc140a004425c948010480640b28908c8
private def _h3:=0x1a2c23e0a4024d8832059812
private def _h4:=0xd109e23e210a42b8832059812
private def _h5:=0x1d31c2e1168934b1115cdd470732595c22c6301d72c1ba168dd0b4b8458
private def _h6:=0x475cb249a58ab1c1ba16218f58e10e4b18c1d471d6381a36038
private def _h7:=0x4934b156383742c4315872c21c963183a8e3ac70342c0703ae58
private def _h8:=0x11612c90916875cb25fc5a24d2c084164c8ae1160b14b18c1d471d6386e042459
private def _h9:=0x475cb2b845a24d2c378e5289269614a4b18c1d471d6385606e859
private def _ha:=0x48d8b028387819af3cfe8e9c5ccf24036781f2f3c1fb9621a4b066a591f2f3c3359608dcb03e1278
private def _hb:=0x8500265c04a40081f00640b28908c8
private def _hc:=0x1e11eb5128c8881c4b8e5c0701400dc12474746889d0
private def _hd:=0x1e11eb50a2051911038971cb80e02801b8248e8c89d2
private def _he:=0xf08f5a85102a162e0380a006e0923a89c8881c1d0
private def _hf:=0x2d41fd1029ac1c4b8e9f07006e0923a89c8941c1d0
private def _hg:=0x1f91e15e4388e9f07206e0923ba232e39
private def _hh:=0xfc8e1f95e40849625c72f8390370491dd13
private def _hi:=0x3644e885a4258e3484b001306e4344f80d0
private def _hj:=0x3644e81f00b484b1c6909600260dc8d88d1
private def _hk:=0x16b1e9d03e0136492c71912c004c1b954a40d0
private def _hl:=0x5ec7819a412c70957c004c1b99f2
private def _hm:=0xbd8e1f86691484b1cc20e004c1b99f2
private def _hn:=0x14602cc43161708b035e58ac32c358e318758e0088eb963924b233858
private def _ho:=0x12cdd3e17797633cb2230c7801779634dcb42cdc7869b2c1779605dcb036ae78
private def _hp:=0x5eb64f15d191cf87ad8787adc3c09e99e8bbcb25de581a6f3c2ef960a119cb0d3658
private def _hq:=0x917e1e069bcf08c8e7934df3c34d96981b0f65de592ef2ca1a61e0a119cb027a678
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s (_n 1) _v10))
private abbrev _q1:=(_p (_s (_s (_n 1) _v6) _v7))
private abbrev _q2:=(_p (_a (_s (_s (_m 2 _v3) _v2) (_m 4 _v7)) (_m 3 _v6)))
private abbrev _q3:=(_p (_s (_s _v1 _v10) (_m 2 _v11)))
private abbrev _q4:=(_p (_s (_a (_m 2 _v11) _v10) _v1))
private abbrev _q5:=(_p (_s _v4 (_n 32)))
private abbrev _q6:=(_p (_s (_n 32) _v4))
private abbrev _q7:=(_le (_s (_s (_s (_m 8 _v3) (_m 4 _v2)) (_n 34)) (_m 31 _v6)) _v12)
private abbrev _q8:=(_p (_a _v5 _v4))
private abbrev _q9:=(_p (_a (_s _v8 _v9) (_m 4 _v4)))
private abbrev _q10:=(_p (_s _v9 (_m 4 _v4)))
private abbrev _q11:=(_p (_s _v10 _v7))
private abbrev _q12:=(_al (_p (_s (_s (_s _v1 _v2) _v3) _v4)) (_al (_p (_s (_a (_s _v3 _v1) _v2) _v4)) (_bo (_p (_a (_s _v3 _v1) _v2)) (_p (_s (_s _v1 _v2) _v3)))))
private abbrev _q13:=(_al (_p _v5) (_al (_p (_s (_s (_s _v1 _v2) _v3) _v4)) (_al (_p (_s (_a (_s _v3 _v1) _v2) (_m 3 _v4))) (_p (_s _v0 (_m 4 _v4))))))
private abbrev _q14:=(_al (_p _v5) (_al (_p (_s (_s (_s _v1 _v2) _v3) _v4)) (_p (_s (_a (_s _v3 _v1) _v2) _v4))))
private abbrev _q15:=(_al (_p (_g _v7)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v2))))
private abbrev _q16:=(_p (_s (_a _v1 _v6) _v2))
private abbrev _q17:=(_al (_p _v2) (_p (_a _v3 _v2)))
private abbrev _q18:=(_al (_p (_s _v9 (_m 12 _v4))) (_al (_p (_s (_m 4 _v4) _v9)) (_p (_s _v8 _v9))))
private abbrev _q19:=(_al (_p (_s _v9 (_m 8 _v4))) (_al (_p (_s _v5 (_m 6 _v4))) (_al (_p (_a (_a (_s (_s (_m 3 _v4) _v13) (_m 2 _v9)) _v2) _v1)) (_p (_a (_a (_s (_m 6 _v4) (_m 2 _v9)) _v1) _v6)))))
private abbrev _q20:=(_p (_a (_a (_s _v5 _v9) _v1) _v6))
private abbrev _q21:=(_p (_a (_s _v3 _v1) _v2))
private abbrev _q22:=(_p (_s (_s _v1 _v2) _v3))
private abbrev _q23:=(_al (_p (_s _v9 (_m 8 _v4))) (_al (_p _v5) (_al (_p (_s (_a (_s (_m 5 _v4) _v3) _v1) _v2)) (_p (_s (_a (_s _v3 _v1) _v2) (_m 9 _v4))))))
private abbrev _q24:=(_p (_a (_s (_s _v2 (_m 2 _v9)) _v13) _v1))
private abbrev _q25:=(_p (_s (_s (_a (_m 2 _v9) _v13) _v1) _v2))
private abbrev _q26:=(_p (_s (_s (_a (_m 2 _v1) _v6) (_m 4 _v7)) _v2))
private abbrev _q27:=(_p (_s _v4 (_n 64)))
private abbrev _q28:=(_p (_s (_n 64) _v4))
private abbrev _q29:=(_al (_p (_g _v7)) (_p (_s _v1 (_n 2))))
private abbrev _q30:=(_al (_p (_g _v7)) (_bo (_p (_s _v13 (_n 1))) (_p (_s (_n 1) _v13))))
private abbrev _q31:=(_p (_s (_a (_a (_s (_a (_m 4 _v9) (_m 4 _v1)) (_m 2 _v10)) (_m 5 _v6)) (_n 2)) (_m 5 _v2)))
private abbrev _q32:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 _v1) (_m 25 _v10)) (_m 15 _v9)) (_m 23 _v6)) (_m 30 _v7)) (_m 10 _v5)) (_m 21 _v10)) (_m 8 _v8)) (_m 2 _v0)) (_m 1 _v12))))
private abbrev _q33:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 125 _v1) (_m 125 _v10)) (_m 74 _v9)) (_m 114 _v6)) (_m 152 _v7)) (_m 50 _v5)) (_m 37 _v8)) (_m 8 _v0)) (_m 3 _v12))))
private abbrev _q34:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 _v3) (_m 66 _v1)) (_m 75 _v10)) (_m 44 _v9)) (_m 96 _v6)) (_m 150 _v7)) (_m 30 _v5)) (_m 22 _v8)) (_m 5 _v0))))
private abbrev _q35:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 62 _v1) (_m 62 _v10)) (_m 37 _v9)) (_m 57 _v6)) (_m 76 _v7)) (_m 25 _v5)) (_m 19 _v8)) (_m 4 _v0)) (_m 2 _v12))))
private abbrev _q36:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 752 _v3) (_m 4991 _v1)) (_m 5743 _v10)) (_m 3384 _v9)) (_m 5239 _v6)) (_m 7000 _v7)) (_m 2256 _v5)) (_m 1692 _v8)) (_m 376 _v0))))
private abbrev _q37:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 _v1) (_m 25 _v10)) (_m 15 _v9)) (_m 23 _v6)) (_m 30 _v7)) (_m 10 _v5)) (_m 21 (_n 0))) (_m 8 _v8)) (_m 2 _v0)) (_m 1 _v12))))
private abbrev _q38:=(_al (_p (_s _v1 (_n 2))) (_al (_p (_g _v1)) (_al (_p (_s _v2 (_n 2))) (_p (_g _v2)))))
private abbrev _q39:=(_al (_p (_s _v9 (_m 8 _v4))) (_p (_s (_m 4 _v4) _v9)))
section ProofsEdgeRefund8x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyY : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB99 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=32) (T:0<=fund) (Q:8*k-4*w-34-31*i<=fund) : 0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,b,n,j,q,G,N,U,P⟩:=l
 obtain ⟨F,V,d,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-32 /\ 0<=32-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 18 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),fund] [_q12,_q13,_q14,_q5,_q6,(_p _v9),(_p (_g _v9)),(_p _v8),_q37,_q0,(_p _v6),_q1,(_p _v0),_q15,_q3,_q4,_q7,(_p _v12),_q8,_q16,(_p _v1),_q17,_q2,(_p (_a _v3 _v6))] (_C 11 (-1) (_W 0x42c8504f) (_J 21 (_J 0 (_W 0xf704a1303aa20d8041c8be0e1a1e8250e92874f838) (_J 0 (_J 1 (_W _h0) (_J 1 (_W 0x42400) (_J 1 (_W _h1) (_W _h2)))) (_J 2 (_J 13 (_W _h3) (_C 11 0 (_W 0x2117c2304f) (_W _h4))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W _h5) (_J 0 (_J 1 (_W _h0) (_J 1 (_W 0x42400) (_J 1 (_W _h1) (_W _h2)))) (_J 2 (_J 13 (_W _h3) (_C 11 0 (_W 0x2117c2304f) (_W _h4))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P.1,P.2,Q,T,U,V,b,d,j,n⟩ (by decide +kernel)
private theorem uCAA (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund) : 0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-32 /\ 0<=32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uCAB (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=32) (C:0<=fund) (L:8*k-4*w-34-31*i<=fund) : 0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0<=h-32 /\ 0<=32-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 18 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),fund,a] [_q18,_q19,(_p _v12),_q0,(_p _v0),_q32,_q1,_q5,_q6,_q7,(_p _v1),_q2,_q20,_q29,_q9,_q10,(_p _v6),(_p _v8),_q3,_q4,(_p _v13),_q21,_q22] (_C 11 (-1) (_W 0x42c11cc3) (_J 1 (_J 0 (_W _h6) (_J 0 (_W 0x53400) (_W _h7))) (_J 1 (_J 0 (_W _h6) (_J 0 (_J 13 (_W 0x73124d8e42922e80090010a8) (_W 0x6b8e41f6520008480010a8)) (_W (_x2 _h7 107 0x1e88007000ea2001403440003 43 0x5)))) (_J 1 (_W _h8) (_W _h9))))) 23 ⟨A,B,C,E,F,G,H,K.1,K.2,L,M,N,O,P,Q,S,V,W,b.1,b.2,j,l.1,l.2⟩ (by decide +kernel)
private theorem uCAC (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (W:h=32) (B:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨b,l,d,m,G,n,o,H,K,Q,C,L,p⟩:=f
 obtain ⟨O,q,s,S,t,A,u,y,z,Ua,Ub,E,T,U,M⟩:=j
 have N:0<=h-32 /\ 0<=32-h:=by clear * - W;omega
 have hg:0<g:=by clear * - O W;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 23 5 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),fund,a] [_q23,(_p _v12),(_p _v0),_q24,_q25,_q32,_q0,_q2,(_p _v13),_q8,_q30,_q5,_q6,_q10,_q7,(_p _v8),_q9,_q26,_q31,(_p _v6),_q1,(_p _v7),(_p _v10)] (_J 0 (_W _ha) (_J 0 (_W (_x2 _ha 181 0x262a9d955dffc41ae79cb33e85420357c01 10 0x1f89)) (_J 0 (_C 1 89 (_W 0x5e8869d15c1cb78e548770360140a7b84414490) (_J 10 (_W 0x2e43b741d4d31412ccb8e328170a83a1125c02844090) (_W 0x810227922c858011684808b0080010))) (_W 0x16bd2c92099e5778b0b4389ff2c890968743cf38fe58101d3d09f9644074f04fe5852121e58)))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K,L,M,N.1,N.2,O,P,Q,S,T,U,b,d,l,m⟩ (by decide +kernel)
theorem uB98 (height:h=32) : uyY.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uB99 base cur height pos floor
 .exact uCAA base cur height pos floor
 .exact uCAB base cur height pos floor
 .exact uCAC base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund8x72
section ProofsEdgeRefund10x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyR : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9a (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=64) (U:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-64 /\ 0<=64-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 19 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),fund] [_q12,_q13,_q14,_q27,_q28,(_p _v9),(_p (_g _v9)),(_p _v8),_q37,_q0,(_p _v6),_q1,(_p _v0),_q15,_q7,(_p _v1),_q3,_q4,(_p _v12),_q8,_q16,_q17,_q2,(_p (_a _v3 _v6))] (_C 11 (-1) (_W 0x4382504f) (_J 21 (_J 0 (_W 0xf704a13039a20da041c8be0e1a1e8250e92874f838) (_J 0 (_J 1 (_W (_x0 _h0 93 0x921221)) (_J 1 (_W 0x42400) (_J 1 (_W (_x0 _h1 85 0x480219611)) (_W _hb)))) (_J 2 (_J 13 (_W (_x0 _h3 66 0x18c01)) (_C 11 0 (_W 0x2113c6304f) (_W (_x0 _h4 66 0x40c01)))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W (_x0 _h5 155 0x18000000c01)) (_J 0 (_J 1 (_W (_x0 _h0 93 0x921221)) (_J 1 (_W 0x42400) (_J 1 (_W (_x0 _h1 85 0x480219611)) (_W _hb)))) (_J 2 (_J 13 (_W (_x0 _h3 66 0x18c01)) (_C 11 0 (_W 0x2113c6304f) (_W (_x0 _h4 66 0x40c01)))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P,Q,S.1,S.2,U,V,W,b,j,n⟩ (by decide +kernel)
private theorem uB9b (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund) : 0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-64 /\ 0<=64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uB9c (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=64) (C:0<=fund) (L:8*k-4*w-34-31*i<=fund) : 0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0<=h-64 /\ 0<=64-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 19 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),fund,a] [_q18,_q19,(_p _v12),_q0,(_p _v0),_q32,_q1,_q27,_q28,_q7,(_p _v1),_q2,_q20,_q29,_q9,_q10,(_p _v6),(_p _v8),_q3,_q4,(_p _v13),_q21,_q22] (_C 11 (-1) (_W 0x42c11cc3) (_J 1 (_J 0 (_W _h6) (_J 0 (_W 0x53400) (_W _h7))) (_J 1 (_J 0 (_W _h6) (_J 0 (_J 13 (_W 0x73124d8e42922e80090010a8) (_W 0x6b8e41f6520008480010a8)) (_W (_x2 _h7 107 0x1e88007000ea2001403440003 43 0x5)))) (_J 1 (_W _h8) (_W _h9))))) 23 ⟨A,B,C,E,F,G,H,K.1,K.2,L,M,N,O,P,Q,S,V,W,b.1,b.2,j,l.1,l.2⟩ (by decide +kernel)
private theorem uB9d (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (W:h=64) (E:0<=fund) (O:8*k-4*w-34-31*i<=fund) : 0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨l,m,P,n,L,p,q,F,B,b,G,M,d⟩:=f
 obtain ⟨N,o,s,Q,t,A,u,y,z,Ua,Ub,C,S,T,Uc⟩:=j
 have H:0<=h-64 /\ 0<=64-h:=by clear * - W;omega
 have hg:0<g:=by clear * - N W;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 23 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),fund,a] [_q23,(_p _v13),_q24,_q25,(_p _v12),_q2,(_p _v0),_q27,_q28,_q32,_q0,_q8,_q10,_q7,_q1,_q9,_q26,_q31,(_p _v8),_q3,_q4,(_p _v6),(_p _v7),(_p _v10),_q11] (_J 0 (_W (_x0 _ha 30 0x3516800d344feca80e12989deedbede23f6ca00ece931d9d181)) (_J 0 (_W 0x466bcf046c58141c3d7e8e1564b30d2583352c8ab39e19acb07ee582372c8f979e07cbcf0403678) (_J 0 (_C 11 89 (_C 6 0 (_W 0x4a00924b43f896a1222282808) (_W 0x4883fcb0222c008240821a022c058010)) (_W 0x79470b43ab11cb90ee68672ca310282590a151125c0b8090)) (_W 0x16bd2eaef16168713fe5824133c0909671fcb227e591d0f3c13f96548880e9e04074f121e58)))) 25 ⟨A,B,C.1,C.2,E,F,G,H.1,H.2,K,L,M,N,O,P,Q,S,T,b,d.1,d.2,l,m,n,o⟩ (by decide +kernel)
theorem uB9Z (height:h=64) : uyR.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uB9a base cur height pos floor
 .exact uB9b base cur height pos floor
 .exact uB9c base cur height pos floor
 .exact uB9d base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund10x72
section ProofsEdgeRefund9x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyZ : EdgeRate70 :=⟨0,125,-125,-74,114,-152,50,0,37,8⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uCAE (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=32) (W:0<=fund) (S:8*k-4*w-34-31*i<=fund) : 0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨O,o,N,p,L,m,n,f,q,H,P,T,M⟩:=j
 obtain ⟨G,V,b,B,s,t,u,C,A,E⟩:=l
 have F:0<=h-32 /\ 0<=32-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - G d;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 exact _goL 17 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),fund] [_q12,_q15,_q13,_q14,_q5,_q6,(_p _v9),(_p (_g _v9)),(_p _v8),_q33,_q0,_q3,_q4,_q1,(_p _v6),(_p _v0),_q7,_q8,_q16,(_p _v12),_q17,_q2,(_p _v1),(_p (_a _v3 _v6))] (_C 11 (-1) (_W 0x21209e1057) (_J 20 (_J 0 (_W 0x11562cc60e0bf4b02c7e472f470c744e05868b81c0b89685d8b64e058) (_J 0 (_J 2 (_W _hc) (_J 2 (_W 0x42420) (_J 2 (_W _hd) (_J 1 (_W _he) (_W _hf))))) (_J 3 (_J 1 (_W _hg) (_C 11 0 (_W 0x211dc208e1) (_W _hh))) (_J 3 (_W 0x8040) (_W 0x429c03))))) (_J 0 (_W 0x2141f075440a3216070ce3a7c1c01b8248e92876f838) (_J 0 (_J 2 (_W _hc) (_J 2 (_W 0x42420) (_J 2 (_W _hd) (_J 1 (_W _he) (_W _hf))))) (_J 3 (_J 1 (_W _hg) (_C 11 0 (_W 0x211dc208e1) (_W _hh))) (_J 3 (_W 0x8040) (_W 0x429c03))))))) 24 ⟨A,B,C,E,F.1,F.2,G.1,G.2,H,K,L,M.1,M.2,N,O,P,S,T,V,W,b,f,m,n⟩ (by decide +kernel)
private theorem uCAF (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund) : 0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-32 /\ 0<=32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uCAG (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (b:h=32) (K:0<=fund) (M:8*k-4*w-34-31*i<=fund) : 0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨N,n,T,o,E,V,p,O,l,d,F,q,U⟩:=f
 obtain ⟨W,P,s,Q,A,t,u,y,z,Ua,Ub,m,L,Uc,H,Ud,Ue,B⟩:=j
 have C:0<=h-32 /\ 0<=32-h:=by clear * - b;omega
 have hg:0<g:=by clear * - W b;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 exact _goL 21 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),fund,a] [_q18,_q19,_q5,_q6,_q0,(_p _v0),_q33,_q29,(_p _v12),_q20,_q7,(_p _v6),_q2,_q11,_q9,_q1,_q3,_q4,(_p _v1),_q10,(_p _v8),(_p _v13),_q21,_q22] (_C 11 (-1) (_W 0x43400ce4) (_J 1 (_J 0 (_W 0x1951c3f4a1cb70971ced1a20520c8c91ce4870) (_J 0 (_W 0x52000) (_W 0x52875bc5d805128a240c8a31cb38e038370))) (_J 1 (_J 7 (_J 0 (_W 0x65470fd2872dcb68d1028971c032288e4870) (_J 0 (_W 0x3f2387ef8396e4e23a28971c03292288370) (_W 0x1ec72e8999653070c6c58aa0296e788602ae5814fe3ce8c9608b8b0c6c58))) (_J 0 (_W 0x16e12e39da3440a128700c81142ce4870) (_J 0 (_W 0x5b84b8e5c47450f83806408a1652288370) (_W 0x6a8d500a250dc55c700c8b01ca68e038370)))) (_J 1 (_W 0x5ba4b34bc588862c79a96f90cb4a60596e1c5c296388e301d72c0e671e476e8f14bc59) (_W 0x18862c0e849ec68dcf4466598c1c5c2961a8e301d72c0e671e71c4b0229079))))) 24 ⟨A,B,C.1,C.2,E,F,G,H,K,L,M,N,O,P,Q,T,U.1,U.2,V,W,d,l,m.1,m.2⟩ (by decide +kernel)
private theorem uCAH (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase370 i v k r e w g a c x D h)
 (U:h=32) (K:0<=fund) (Q:8*k-4*w-34-31*i<=fund) : 0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨V,l,f,m,B,n,o,L,M,N,C,O,p⟩:=b
 obtain ⟨P,j,q,W,s,A,t,u,y,z,Ua,E,S,T,F⟩:=d
 have G:0<=h-32 /\ 0<=32-h:=by clear * - U;omega
 have hg:0<g:=by clear * - P U;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 exact _goL 24 5 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),fund,a] [_q23,_q0,(_p _v0),_q24,_q25,_q30,_q5,_q6,_q33,(_p _v12),_q2,(_p _v13),(_p _v8),_q8,_q10,_q7,_q26,_q31,(_p _v6),_q9,_q1,_q11] (_J 0 (_W 0x4ed98f2a7858332d3c13a1654114f29abc789d32c12d960668b222a6a9a4d5e3c66b962f8d0f094c478) (_J 0 (_W 0x54f0b0665a782742c77d964ed98f09abc789d32c12d960668b277de7a4d5e3c66b962f8d0f0a08a78) (_J 0 (_J 5 (_W 0xbb34b1c5106e094383e050148aa29438c87c1c510) (_W 0xd527669638a20dc4f814052128729438c8b01c510)) (_W 0x4fdcb02a659ca1c09d96238976963587062c5a1628d25a3162c3b8e16f0b02ce58)))) 22 ⟨A,B,C,E.1,E.2,F,G.1,G.2,H,K,L,M,N,O,P,Q,S,T,V,W,f,j⟩ (by decide +kernel)
theorem uCAD (height:h=32) : uyZ.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uCAE base cur height pos floor
 .exact uCAF base cur height pos floor
 .exact uCAG base cur height pos floor
 .exact uCAH base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund9x72
section ProofsMoreEdge72row9_72316
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvJ : EdgeRate70 :=⟨10,66,-75,-44,96,-150,30,0,22,5⟩
private theorem uDPZ (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32) : 0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,l,m,b,q,E,O,N,L⟩:=f
 obtain ⟨F,U,d,A,s,t,G,B,C,V⟩:=j
 have T:0<=h-32 /\ 0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 exact _goL 15 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2)] [_q15,_q13,_q12,(_p _v8),(_p _v9),(_p (_g _v9)),_q38,_q34,(_p _v6),_q3,_q4,_q0,_q8,(_p _v0),_q5,_q6,_q16,_q14,_q1,_q2,_q17,(_p _v1),(_p (_a _v3 _v6))] (_C 11 (-1) (_W 0x21209e0057) (_J 2 (_J 20 (_W 0x1c9631c310126d41a148250ec3144c8712) (_W 0x39e380203325b6b1c0b0591c700e8a6cb0530639e218a3a)) (_J 2 (_J 1 (_W 0x3063c951c811020d3d3c43ac7018a264008291) (_J 1 (_W 0x2117c01) (_J 1 (_C 3 96 (_J 0 (_J 6 (_W 0x409342904a1d2a8e01c42289910212a38) (_J 6 (_W 0x1951f012685249438551c03a2289910212a38) (_J 6 (_W 0x52c74d0a4128745401c42289910212a38) (_W 0x6547c26852494385e1c03a2289910212a38)))) (_W 0x4009e519c00)) (_J 0 (_W 0x20420c70fd48b4290e9e20be380c513252a38) (_C 11 0 (_W 0x211dc009e0) (_W 0x32a3802d2a3c685249438f51c06289910200)))) (_C 3 32 (_J 0 (_J 6 (_W 0x409a904a1d2a8e01c4228990020d12a38) (_J 6 (_W 0x1951f0135249438551c03a228990020d12a38) (_J 6 (_W 0x52c76a4128745401c4228990020d12a38) (_W 0x6547c352494385e1c03a228990020d12a38)))) (_W 0x8013c17c20)) (_J 0 (_W 0x20420c70fc09290e9e20be380c51322d12a38) (_C 11 0 (_W 0x211dc009e0) (_W 0x32a3802d2a3d5249438f51c0628990020d00))))))) (_J 17 (_C 2 0 (_J 0 (_W 0x23c44acb61ca604e5471783809571cc5022224e58) (_C 11 0 (_W 0x211fc009e0) (_W 0x2256591ea01272c6530272a381e42c04ab8e628112))) (_W 0x2536581a52c278efd471c434476cc4790b2f46a44ccb3323b)) (_J 17 (_W 0x440be2) (_W 0x4c2077)))))) 23 ⟨A,B,C,E,F.1,F.2,G,H,K,L.1,L.2,M,N,O,T.1,T.2,U,V,W,b,d,l,m⟩ (by decide +kernel)
private theorem uDPa (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPb (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (l:h=32) : 0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨F,m,P,n,C,b,o,G,d,T,H,p,U⟩:=f
 obtain ⟨V,W,q,Q,B,s,t,u,y,z,Ua,K,O,M,N,Ub,Uc,A⟩:=j
 have E:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 exact _goL 17 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),(0:ℤ),a] [_q19,_q18,_q0,_q5,_q6,(_p _v6),_q2,(_p _v0),_q21,_q22,_q34,(_al (_p (_s _v5 _v9)) (_p (_s (_a _v1 _v6) _v4))),_q29,_q20,_q1,_q9,(_p _v8),_q3,_q4,_q10,_q11,(_p _v1),(_p _v13)] (_C 11 (-1) (_W 0x42440fe2) (_J 11 (_J 0 (_J 1 (_W 0x119f2d0cc96b3c73c4d647052040580101012c9d01aa2c1d1) (_J 1 (_W 0x52400) (_W 0x2ea381992f2c8e8a4080b00214e39bf1c13d163881d0))) (_J 0 (_J 12 (_J 1 (_W 0x1eb1eba8e788ac8e0664b25204058010a71c9d06a1c1d1) (_J 1 (_W 0x467cbb9e39e2433259290202c008080964280f0e20b238) (_W 0x63470ff880cc964a4080b00217e398f1c700e3881d0))) (_J 1 (_W 0xf101992ce78e16470520405801029b2c9d0e01c1d1) (_J 1 (_W 0xf101992ce78e4a4080b0020536590a1c038e20b238) (_W 0x8cc96388468e4a4080b00204b2598f1c700e3881d0)))) (_J 0 (_W 0x73c742b25a6d1c8ca96a5470d0f2393e0aa382732c97b9605d8b39e38) (_W 0x8ba96b888cc969647052040580101cb2cfb8e380739e38)))) (_J 0 (_W 0x23325ce22b239751c1481016004288c9027a2c9d0) (_J 0 (_W 0x8cc97388f118d1c148101600428899027a2c9d0) (_J 0 (_W 0x5d4754a3a6d1c9069625474d1a44f85d02af2c89a9605d8b2ea38) (_W 0x3823ae2233258591d1481016004072cb3d438072ea38)))))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K.1,K.2,L,M,N,O,P,Q,T,U.1,U.2,V,W,b,d⟩ (by decide +kernel)
private theorem uDPc (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase370 i v k r e w g a c x D h)
 (b:h=32) : 0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨B,d,P,f,C,j,l,L,M,N,E,O,m⟩:=U
 obtain ⟨Q,W,n,T,o,A,p,q,s,t,u,F,S,y,G⟩:=V
 have H:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 exact _goL 16 5 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),(0:ℤ),a] [_q23,(_p _v6),_q0,(_p _v0),_q24,_q25,_q30,_q5,_q6,_q34,_q2,(_p _v13),(_p _v8),_q8,_q1,_q10,_q26,_q9,_q11] (_J 0 (_W 0x1e219c64470b2394b1c0b02914d2d258e058700e051cb0aa38) (_J 0 (_W 0x644739c0a97104b1c0b0294f1d258e0580b9162d470b238) (_J 0 (_J 6 (_W 0x1c31cca8e1b4719e38551c349d01952ce78e0f80bb1637470f238) (_W 0x1c31c0ca9625470da39551c349d0cf1ce78e0f80bb1609ccb0f238)) (_W 0x12a0aa39691c2c8e2485d129631d5d0161c0381332c290)))) 19 ⟨A,B,C,E,F.1,F.2,G,H.1,H.2,K,L,M,N,O,P,Q,S,T,W⟩ (by decide +kernel)
theorem uApd (height:h=32) : uvJ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDPZ base cur height
 .exact uDPa base cur height
 .exact uDPb base cur height
 .exact uDPc base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72316
section ProofsEdgeRefund11x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyS : EdgeRate70 :=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9f (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=64) (W:0<=fund) (Q:8*k-4*w-34-31*i<=fund) : 0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨K,o,M,p,L,b,n,j,q,G,N,T,P⟩:=l
 obtain ⟨F,U,d,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-64 /\ 0<=64-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _goL 16 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),fund] [_q12,_q13,_q14,_q27,_q28,(_p _v9),(_p (_g _v9)),(_p _v8),_q35,(_p _v6),_q0,_q1,(_p _v0),_q15,_q3,_q4,_q7,_q8,_q16,(_p _v12),(_p _v1),_q17,_q2,(_p (_a _v3 _v6))] (_C 11 (-1) (_W 0x42c84057) (_J 21 (_J 0 (_W 0x69c71ec05f0b2045f0785417c7026a59685e1c5c0eae07426a58) (_J 0 (_J 1 (_W _hi) (_J 1 (_W 0x42400) (_J 1 (_W _hj) (_W _hk)))) (_J 2 (_J 13 (_W _hl) (_C 11 0 (_W 0x2117c22057) (_W _hm))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W 0x1c8d267c02d22286901600260dc9b9690) (_J 0 (_J 1 (_W _hi) (_J 1 (_W 0x42400) (_J 1 (_W _hj) (_W _hk)))) (_J 2 (_J 13 (_W _hl) (_C 11 0 (_W 0x2117c22057) (_W _hm))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P.1,P.2,Q,T,U,W,b,d,j,n⟩ (by decide +kernel)
private theorem uB9g (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund) : 0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-64 /\ 0<=64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uB9h (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase270 i v k r e w g a c x D h)
 (T:h=64) (F:0<=fund) (K:8*k-4*w-34-31*i<=fund) : 0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨d,m,L,n,C,O,o,M,f,U,G,p,V⟩:=W
 obtain ⟨P,j,q,Q,A,s,t,u,y,z,Ua,l,N,Ub,Uc,Ud,Ue,B⟩:=b
 have E:0<=h-64 /\ 0<=64-h:=by clear * - T;omega
 have hg:0<g:=by clear * - P T;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _goL 23 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),fund,a] [_q18,_q19,_q0,_q27,_q28,(_p _v12),(_p _v0),_q35,_q7,_q1,_q2,_q20,(_p _v1),_q10,_q9,(_p _v8),_q3,_q4,(_p _v6),(_p _v13),_q11,_q21,_q22] (_C 11 (-1) (_W 0x434809e2) (_J 1 (_J 0 (_W _hn) (_J 0 (_W 0x52400) (_W 0x18862c2e11606bcb1586586b1c630eb1c011ce72c724960670b08c058))) (_J 1 (_J 0 (_W _hn) (_J 0 (_W 0xbd8e92c737c7489360240484258e0f8110) (_W 0x3446584252c0e596294cb0e438c61d638299ad2c724960670b08c058))) (_J 1 (_W 0x44434f433287b15e43c92aa9e47338f19d45823e73c08c160498b0936581342ca44c1e11dc4f0332879) (_W 0x5180b3c92595c22c08d96344cb1ec318758e258afe963924b110c59))))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K,L,M,N,O,P,Q,U,V.1,V.2,d,f,j,l.1,l.2⟩ (by decide +kernel)
private theorem uB9i (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (n:h=64) (H:0<=fund) (Q:8*k-4*w-34-31*i<=fund) : 0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t,o,b,y,C,z,Ua,L,K,S,E,M,p⟩:=q
 obtain ⟨N,u,U,T,Ub,A,Uc,Ud,Ue,Uf,O,F,d,j,V⟩:=s
 have B:0<=h-64 /\ 0<=64-h:=by clear * - n;omega
 have hg:0<g:=by clear * - N n;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _goL 25 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),fund,a] [_q23,_q27,_q28,_q0,(_p _v0),_q24,_q25,_q35,(_p _v12),(_p _v13),_q2,_q8,_q10,(_al (_p (_s _v9 (_m 8 _v4))) (_al (_p _v5) (_al (_p (_s (_a (_s _v4 _v3) _v1) _v2)) (_p (_s (_a (_s _v3 _v1) _v2) (_m 5 _v4)))))),_q7,(_p _v8),_q9,_q39,_q30,_q1,_q26,_q31,(_p _v7),_q3,_q4,(_p _v6),_q11] (_J 0 (_W 0x4a28b033187b1e803c89e168a088f09e65826433c0fc160668b24c867866b2c2f399e62620f04aea78) (_J 0 (_W 0x4a28b033187c1e803c09e165bd0b29e65826433c0fc160668b24c867866b2c2f399e46f4cf0504478) (_J 0 (_C 3 166 (_C 8 0 (_J 18 (_J 13 (_W 0x20be205f49) (_J 13 (_W 0x11542e142960c81a8960b54b2260583df2c4906227be58871c41d964b74b036258) (_J 13 (_W 0x7fecb62bc878e61c0e499e0ac60f0399c7811e53c156e9e0598b024c592add3c24d9611dc4f2e60079) (_C 6 0 (_W 0x312d9911c0121031871) (_C 2 333 (_W 0x1d217c2ba58e8992b0e0f8e90080e9048d2228459) (_W 0x2b83922aa63a6a4dd0f82b1081246901e22ce90)))))) (_W 0xaf08ea03a724ae38a20e452025407190f639561c430)) (_W 0xb905e1dd5c71441c8280e12025407190f639561c430)) (_C 1 179 (_W 0x8403b850c6500) (_J 17 (_W 0x7fecb281fa7815e43cf30e87338f023ca782add3c0b3160498b255ba7849b2c23b89e4412a130392678) (_C 11 89 (_W 0x420614e3) (_W 0x17b1d258e2f8e952204d0f90409212c71583a))))) (_W 0x1621c43024b2d548e0a8152f91c89496408894961e80d29647f4b13e38)))) 27 ⟨A,B.1,B.2,C,E,F.1,F.2,G,H,K,L,M,N,O,Q,S,T,U,V,b,d,j,o,p.1,p.2,t,u⟩ (by decide +kernel)
theorem uB9e (height:h=64) : uyS.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uB9f base cur height pos floor
 .exact uB9g base cur height pos floor
 .exact uB9h base cur height pos floor
 .exact uB9i base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund11x72
section ProofsMoreEdge72row9_72378
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvK : EdgeRate70 :=⟨752,4991,-5743,-3384,5239,-7000,2256,0,1692,376⟩
private theorem uDPd (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32) : 0<=uvK.value i v k r e g c x D:=by
 obtain ⟨L,o,V,p,M,l,m,d,q,E,P,N,F⟩:=f
 obtain ⟨G,W,b,A,s,t,H,B,C,U⟩:=j
 have T:0<=h-32 /\ 0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 exact _goL 22 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2)] [_q15,_q13,_q12,(_p _v8),_q3,_q4,(_p _v9),(_p (_g _v9)),_q38,_q36,(_p _v6),_q0,_q8,(_p _v0),_q5,_q6,_q14,_q1,_q16,_q17,_q2,(_p _v1),(_p (_a _v3 _v6))] (_C 11 (-1) (_W 0x42413ca5) (_J 2 (_J 19 (_W 0x9eb51e4657cf0f5b47923373d1ab51e1d5cb0581e78702a3cb4a10b9ec842cf0c2f47a) (_W 0x977960f5b0f28c8e7a200c3c23396069bcf08698787adc3c1493d39ec4f4cf074f87a)) (_J 2 (_J 1 (_W 0x24dfa7c2ef2c0dab9e8bbcb02ee592ef2c166f1e03a6e5a137e3c34d960bbcb119e59) (_J 1 (_W 0x2117c01) (_J 1 (_C 3 96 (_J 0 (_J 8 (_W 0x9779705dcb119e58166e3c08c31e0026fc78d372db4d964bbcb036ae78) (_J 8 (_W 0x12cdd3e1779705dcb119e5911863c00bbcb1a6e5a166e3c34d964bbcb036ae78) (_J 8 (_W 0x13ef2e0a3b1f05dcb119e5814763c804618f1a6e5a1f72c34d964bbcb036ae78) (_W 0x4b374f13c5dcb119e5914763c00bbcb1a6e5a166e3c34d964bbcb036ae78)))) (_W 0x4009e519c00)) (_J 0 (_W 0x9779609bf4f0fe33cb22ee588cf2c17796051d8f01d372d09bf1e1a6cb436ae78) (_C 11 0 (_W 0x423b9480) (_W 0x4b374f05de587e36ae7b1772c467964bf38f01d372d0b371e1a6cb25de59)))) (_C 3 32 (_J 0 (_J 8 (_W 0x97797633cb02cdc7811863c004df8f1a6e5b69b2c1779605dcb036ae78) (_J 8 (_W _ho) (_J 8 (_W (_x0 _ho 93 0x917ef5a64400000105f00080fdd3ebc8bfb7991)) (_W (_x0 _ho 173 0x966cc6b1c4140000005f))))) (_W 0x8013c17c20)) (_J 0 (_W 0x9779609bf4f0fcbbcb519e582ef2c0a3b1e03a6e5a137e3c34d9645dcb036ae78) (_C 11 0 (_W 0x423b9480) (_W 0x4b374f05de587e36ae7c8cf2c97e71e03a6e5a166e3c34d960bbcb02ee59))))))) (_J 16 (_C 2 0 (_J 0 (_W 0x977964b374fd19e5a1772d0a3b1e03a6e5a166e3c34d960bbcb236ae78) (_C 11 0 (_W 0x423f9480) (_W 0x4b374f25de587e36ae788cf2d0bb968bf38f01d372d0b371e1a6cb05de5a))) (_W 0x2f5b8784b0d3c3d6a9e8bf38f5140f6bcf548e595f9d3cd4ae439e8f5a8f05c867b)) (_J 16 (_W 0x420be2) (_W 0x207e1077)))))) 23 ⟨A,B,C,E,F.1,F.2,G.1,G.2,H,K,L,M,N,P,T.1,T.2,U,V,W,b,d,l,m⟩ (by decide +kernel)
private theorem uDPe (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0<=uvK.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPf (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (t:h=32) : 0<=uvK.value i v k r e g c x D:=by
 obtain ⟨N,u,S,y,E,W,z,H,s,f,B,Ua,O⟩:=p
 obtain ⟨o,j,L,M,A,Ub,Uc,Ud,Ue,Uf,Ug,G,T,F,K,Uh,Ui,P⟩:=q
 have Q:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0<=-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 exact _goL 24 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),(0:ℤ),a] [_q18,(_p _v0),_q36,_q0,(_al (_p (_s _v5 _v9)) (_p (_s (_a _v1 _v6) _v4))),_q21,_q22,_q2,_q29,_q39,_q9,(_p _v6),_q3,_q4,_q19,_q5,_q6,_q1,_q20,(_p _v1),(_p _v8),_q11,_q10,(_p _v13)] (_C 11 (-1) (_W 0x430a09e3) (_C 1 52 (_J 14 (_J 0 (_J 4 (_C 10 0 (_W 0x62650f88c8e7922fc3c0d379f86890f027a67a2ef2c977968a119cb0d3658) (_C 3 0 (_W 0x2f5b8781b3e3c8b847a7a2a5c239e4b90cf45f9c792fce3c1ed79e6a291cb1ed658) (_J 8 (_W 0x4bbcb44dfa78be26fc7814763c34d9646d5cf719e582ef2c005dcb046658) (_C 11 0 (_W 0x423b9083) (_W _hp))))) (_W 0x8d379e1191cf245f87b3d6f3c09e99e8bbcb25de5822fc3c21a61e0a119cb0d3658)) (_J 0 (_W 0x2900de0) (_W _hq))) (_J 14 (_J 8 (_J 9 (_J 4 (_J 0 (_C 2 0 (_W 0x4bbcb259ba78be2cdc7814763c34d9646d5cf45de588cf2c805dcb046658) (_W 0x134943c9a5e9e2f8d2f1e44f4cf314051d8f0403a791a6f3c14769e0a119cb0d3658)) (_J 0 (_W 0x29a08e0) (_W (_x0 _hq 121 0x2729801177d804000044c5603)))) (_W 0x8d379e235cb31185c13d33c34d960f5bcf05de592ef2c117e1e10d30f0508ce59)) (_C 3 0 (_W 0x269287986993e5d317069bcf286987913d33c09e99e2280a3b1e451d8f4508ce59) (_W 0x4bbcb24dfa789f19e59137e3c0a3b1e1a6cb0d36581b573e17796002ee59))) (_C 11 0 (_W 0x42339083) (_J 9 (_J 4 (_J 0 (_W (_x0 _hp 242 0x1)) (_J 0 (_W 0x29a08e0) (_W (_x0 _hq 121 0xe24c00b850017298012a5980400004852003)))) (_W 0x9eb79e869bcf11ae5988c2e09e99e1a6cb25de592ef2c117e1e202f0f0508ce59)) (_W 0x5eb64f11d191cf434de793d6c3c3d6e1e04f4cf027a6792ef2c97796577cb0508ce59)))) (_J 14 (_W 0x14f113cb0361e28804f25c86793daf3c11b59e459b0130c0d87e26fe3c1cb69ea7420f15148e59) (_W 0x9eb79eace84f227a6791a6f3c23239e62fe4f0c0d87e2ef2c9779650d30f0508ce59)))) (_W 0x917e1ed191cf0d36591a6f3c9a6f9f06890f1a6e5a2ef2c9779662650f0508ce59))) 24 ⟨A,B,C,E,F,G.1,G.2,H,K,L,M,N,O.1,O.2,P,Q.1,Q.2,S,T,W,f,j,o,s⟩ (by decide +kernel)
private theorem uDPg (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (d:h=32) : 0<=uvK.value i v k r e g c x D:=by
 obtain ⟨K,f,b,j,B,l,m,L,M,O,C,N,n⟩:=V
 obtain ⟨P,o,p,Q,q,A,s,t,u,y,z,E,S,T,F⟩:=W
 have G:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 exact _goL 24 5 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),(0:ℤ),a] [_q23,_q0,(_p _v0),_q24,_q25,_q30,_q5,_q6,_q36,(_p _v6),_q2,(_p _v13),_q8,(_p _v8),_q10,_q9,_q26,_q31,_q1] (_J 0 (_W 0x11ec2c18269e0edecf49e9e7847263c69b9615a5cf1d22375e9a47263c69b9631830f0963a78) (_J 0 (_W 0x11ec2c18269e7e84b076f67947263c69b9615a5cf1d27d0e7a47263c69b9631830f09e9e78) (_J 0 (_J 5 (_C 1 89 (_W 0x468d4f883027813d33c0d379e0d250f028ec79294b013c45134943c2339610d30f0403a78) (_W 0x12ce63d89e99e869bcf13d25863d2c15551e0a1f06cf2721e799e92c2339610d30f075658)) (_W 0x2e165bb592c34d96233cb2a2458c492c06247189059c482c0bb96059b8f0e6a58)) (_W 0x119e2c0a409e1a24b3a92581a6f3c09e61e4831cf052356e7a13cc3c2339610038f119e58)))) 19 ⟨A,B,C,E.1,E.2,F,G.1,G.2,H,K,L,M,N,O,P,Q,S,T,b⟩ (by decide +kernel)
theorem uApe (height:h=32) : uvK.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDPd base cur height
 .exact uDPe base cur height
 .exact uDPf base cur height
 .exact uDPg base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72378
