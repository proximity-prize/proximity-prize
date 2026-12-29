import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s (_s (_n 1) _v6) _v8))
private abbrev _q1:=(_p (_a (_s (_s (_m 2 _v1) _v3) (_m 4 _v8)) (_m 3 _v6)))
private abbrev _q2:=(_p (_s (_n 1) _v5))
private abbrev _q3:=(_p (_s (_s _v2 _v5) (_m 2 _v11)))
private abbrev _q4:=(_p (_s (_a (_m 2 _v11) _v5) _v2))
private abbrev _q5:=(_le (_s (_s (_s (_m 8 _v1) (_m 4 _v3)) (_n 34)) (_m 31 _v6)) _v12)
private abbrev _q6:=(_p (_a _v4 _v0))
private abbrev _q7:=(_p (_a (_s _v10 _v9) (_m 4 _v0)))
private abbrev _q8:=(_p (_s _v9 (_m 4 _v0)))
private abbrev _q9:=(_al (_p _v4) (_al (_p (_s (_s (_s _v2 _v3) _v1) _v0)) (_p (_s (_a (_s _v1 _v2) _v3) _v0))))
private abbrev _q10:=(_al (_p _v4) (_al (_p (_s (_s (_s _v2 _v3) _v1) _v0)) (_al (_p (_s (_a (_s _v1 _v2) _v3) (_m 3 _v0))) (_p (_s _v7 (_m 4 _v0))))))
private abbrev _q11:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 176 _v2) (_m 175 _v5)) (_m 105 _v9)) (_m 213 _v6)) (_m 213 _v8)) (_m 70 _v4)) (_m 53 _v10)) (_m 12 _v7)) (_m 3 _v12))))
private abbrev _q12:=(_al (_p (_g _v8)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v3))))
private abbrev _q13:=(_al (_p _v3) (_p (_a _v1 _v3)))
private abbrev _q14:=(_al (_p (_s _v9 (_m 12 _v0))) (_al (_p (_s (_m 4 _v0) _v9)) (_p (_s _v10 _v9))))
private abbrev _q15:=(_al (_p (_s _v9 (_m 8 _v0))) (_al (_p (_s _v4 (_m 6 _v0))) (_al (_p (_a (_a (_s (_s (_m 3 _v0) _v13) (_m 2 _v9)) _v3) _v2)) (_p (_a (_a (_s (_m 6 _v0) (_m 2 _v9)) _v2) _v6)))))
private abbrev _q16:=(_p (_a (_a (_s _v4 _v9) _v2) _v6))
private abbrev _q17:=(_al (_p (_s _v9 (_m 8 _v0))) (_al (_p _v4) (_al (_p (_s (_a (_s (_m 5 _v0) _v1) _v2) _v3)) (_p (_s (_a (_s _v1 _v2) _v3) (_m 9 _v0))))))
private abbrev _q18:=(_p (_a (_s (_s _v3 (_m 2 _v9)) _v13) _v2))
private abbrev _q19:=(_p (_s (_s (_a (_m 2 _v9) _v13) _v2) _v3))
private abbrev _q20:=(_p (_s (_s (_a (_m 2 _v2) _v6) (_m 4 _v8)) _v3))
private abbrev _q21:=(_p (_s (_a (_a (_s (_a (_m 4 _v9) (_m 4 _v2)) (_m 2 _v5)) (_m 5 _v6)) (_n 2)) (_m 5 _v3)))
private abbrev _q22:=(_al (_p (_s (_s (_s _v2 _v3) _v1) _v0)) (_al (_p (_s (_a (_s _v1 _v2) _v3) _v0)) (_bo (_p (_a (_s _v1 _v2) _v3)) (_p (_s (_s _v2 _v3) _v1)))))
private abbrev _q23:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 _v2) (_m 45 _v5)) (_m 27 _v9)) (_m 55 _v6)) (_m 55 _v8)) (_m 18 _v4)) (_m 55 _v5)) (_m 14 _v10)) (_m 3 _v7)) (_m 1 _v12))))
private abbrev _q24:=(_al (_p (_g _v8)) (_bo (_p (_s _v13 (_n 1))) (_p (_s (_n 1) _v13))))
private abbrev _q25:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 20 _v1) (_m 67 _v2)) (_m 87 _v5)) (_m 53 _v9)) (_m 103 _v6)) (_m 103 _v8)) (_m 36 _v4)) (_m 51 _v5)) (_m 26 _v10)) (_m 4 _v7))))
private abbrev _q26:=(_al (_p (_s _v9 (_m 8 _v0))) (_p (_s (_m 4 _v0) _v9)))
section
section ProofsEdge73row15_93
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyA : EdgeRate70 :=⟨0,176,-175,-105,213,-213,70,0,53,12⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8O (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:256<=h) (V:0<=fund) (Q:8*k-4*w-34-31*i<=fund) : 0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨H,o,K,p,E,O,n,j,q,F,L,S,T⟩:=l
 obtain ⟨C,W,P,M,s,t,u,B,y,A⟩:=m
 have N:0<=h-256:=by clear * - f;omega
 have hg:¬0<g:=by clear * - C f;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 exact _goL 17 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),fund] [_q9,_q10,(_p _v9),(_p (_g _v9)),_q2,(_p _v10),_q11,(_p _v6),_q0,(_p _v7),_q12,(_p (_s _v0 (_n 256))),(_p _v2),_q13,_q5,_q6,_q3,_q4,(_p _v12),(_p (_s (_a _v2 _v6) _v3)),_q1,(_p (_a _v1 _v6))] (_C 4 (-1) (_J 0 (_Z 22 0) (_J 0 (_J 13 (_W 0x52c71444abc8f08e5a4721403882b8570e1a0755e38) (_W 0x10a9e40a2bc72d2390a14838f81c02b8570e1a0755e38)) (_J 1 (_W 0x16a85346383a21435070250580570ae1c340e7c81d0) (_J 1 (_W 0x2113c00) (_J 1 (_W 0x2d4fc814d18e024286a0e04a0b00ae15c38681c9d1) (_W 0x2d4fc814d18e02b5070250580570ae1c340e4281d0)))))) (_C 11 (-1) (_W 0x434807e4) (_J 10 (_W 0x115d2c79329ae1d87507014750700ae2d03b) (_C 11 0 (_W 0x421f98a4) (_W 0x115d2d79329ae1e80286a0e06a4b00ae2d03b))))) 22 ⟨A,B,C.1,C.2,E,F,G,H,K,L,M,N,O,P,Q,S,T.1,T.2,V,W,j,n⟩ (by decide +kernel)
private theorem uB8P (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:256<=h) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund) : 0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-256:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private theorem uB8Q (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (b:256<=h) (d:0<=fund) (K:8*k-4*w-34-31*i<=fund) : 0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨C,o,U,p,E,S,q,L,m,f,F,s,M⟩:=j
 obtain ⟨V,O,t,T,A,u,y,z,Ua,Ub,Uc,n,N,Ud,P,Ue,Uf,B⟩:=l
 have H:0<=h-256:=by clear * - b;omega
 have hg:0<g:=by clear * - V b;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 exact _goL 20 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),fund,a] [_q14,_q15,(_p _v6),_q2,(_p _v7),_q11,(_p (_s _v0 (_n 256))),_q5,_q1,_q3,_q4,_q16,(_p (_s _v5 _v8)),(_al (_p (_g _v8)) (_p (_s _v2 (_n 2)))),(_p _v2),_q7,_q0,_q8,(_p _v12),(_p _v10),(_p _v13),(_p (_a (_s _v1 _v2) _v3)),(_p (_s (_s _v2 _v3) _v1))] (_C 11 (-1) (_W 0x42238cc3) (_J 1 (_J 0 (_W 0x74c70feb9520e3c8b48e02814240028748e048910) (_J 0 (_W 0x53000) (_W 0xb48e69071e482814478e0014054cb024088570))) (_J 1 (_J 0 (_W 0x74c70feb9520e3c8b48e02814240028748e048910) (_J 0 (_J 13 (_W 0x4574b8555c01a83bae1d8028ea0e3c8550) (_C 11 0 (_W 0x422b88c3) (_W 0x457cba53a638ae42af1d80288d4163c8550))) (_W 0xbd8e690715482814358e0014054cb0b4088570))) (_J 1 (_W 0x3a63913d2c084164730b03205c15d2d528e0581bc961a3281b5162607027a59) (_W 0xd71b01c520f3c905028fa000a15c38fe0d239))))) 23 ⟨A,B,C,E,F,G,H,K,L,M.1,M.2,N,O,P,S,T,U,V,d,f,m,n.1,n.2⟩ (by decide +kernel)
private theorem uB8R (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (T:256<=h) (d:0<=fund) (B:8*k-4*w-34-31*i<=fund) : 0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨C,f,b,j,E,l,m,M,F,N,G,O,n⟩:=V
 obtain ⟨P,o,p,U,q,A,s,t,u,y,z,H,Q,S,Ua⟩:=W
 have K:0<=h-256:=by clear * - T;omega
 have hg:0<g:=by clear * - P T;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 exact _goL 24 5 [h,k,r,w,D,e,i,x,v,g,c,(0:ℤ),fund,a] [_q17,_q5,(_p _v6),_q2,(_p _v13),(_p _v7),_q18,_q19,(_p (_s _v0 (_n 256))),_q11,_q1,(_p _v10),_q6,_q8,_q20,_q21,_q7,_q0] (_J 0 (_W 0x17732c680e1730b33ae591af2c35021d73ccf09606bcb13c25816f93c0f6961ac7125e58) (_J 0 (_W 0x1d01c2e61606ecb2ee6581af2c3506ef2ccf09606bcb13c25816f93c0f6961ac713ae58) (_J 0 (_W 0x2f03b2122c0ae960420b1d6386812241e58ca041e5836a2c0701602be58) (_W 0x12c32c098161df0b33ae584af2cb509772cc309606bcb10c25816393c1b6961ac706be58)))) 18 ⟨A,B,C,E,F,G,H.1,H.2,K,L,M,N,O,P,Q,S,U,b⟩ (by decide +kernel)
theorem uB8N (height:256<=h) : uyA.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uB8O base cur height pos floor
 .exact uB8P base cur height pos floor
 .exact uB8Q base cur height pos floor
 .exact uB8R base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row15_93
section ProofsEdge73row12_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux9 : EdgeRate70 :=⟨0,45,-45,-27,55,-55,18,55,14,3⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8J (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=128) (W:0<=fund) (Q:8*k-4*w-34-31*i<=fund) : 0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨K,o,M,p,L,b,n,j,q,G,N,T,P⟩:=l
 obtain ⟨F,U,d,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-128 /\ 0<=128-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund):=by clear * - hn;omega
 exact _goL 14 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),fund] [_q22,_q10,_q9,(_p (_s _v0 (_n 128))),(_p (_s (_n 128) _v0)),(_p _v9),(_p (_g _v9)),(_p _v10),(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 _v2) (_m 45 _v5)) (_m 27 _v9)) (_m 55 _v6)) (_m 55 _v8)) (_m 18 _v4)) (_m 55 (_n 0))) (_m 14 _v10)) (_m 3 _v7)) (_m 1 _v12)))),(_p _v6),_q2,_q0,(_p _v7),_q12,_q3,_q4,_q5,_q6,(_p (_s (_a _v2 _v6) _v3)),(_p _v12),(_p _v2),_q13,_q1,(_p (_a _v1 _v6))] (_C 11 (-1) (_W 0x42c84057) (_J 21 (_J 0 (_W 0x24c038611091428288e201208c919470) (_J 0 (_J 1 (_W 0x5f88511945b08e1cc002411964910c8) (_J 1 (_W 0x42400) (_J 1 (_W 0x5f8850220328b611c398004823289c9) (_W 0x1511e85022017e56c1239800482320928c8)))) (_J 2 (_J 13 (_W 0x2b23c2470b60556c0024119912) (_C 11 0 (_W 0x2117c22057) (_W 0x56470fc91c4a2d8b68e0024119912))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W 0x2911cc880ca1d8470a6001208c919470) (_J 0 (_J 1 (_W 0x5f88511945b08e1cc002411964910c8) (_J 1 (_W 0x42400) (_J 1 (_W 0x5f8850220328b611c398004823289c9) (_W 0x1511e85022017e56c1239800482320928c8)))) (_J 2 (_J 13 (_W 0x2b23c2470b60556c0024119912) (_C 11 0 (_W 0x2117c22057) (_W 0x56470fc91c4a2d8b68e0024119912))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P.1,P.2,Q,T,U,W,b,d,j,n⟩ (by decide +kernel)
private theorem uB8K (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund) : 0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨G,U,H,V,W,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-128 /\ 0<=128-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 linarith only[S,F,G,M,N,B,O,H,P,Q,K,L]
private theorem uB8L (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (W:h=128) (P:0<=fund) (M:8*k-4*w-34-31*i<=fund) : 0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨K,n,L,o,j,N,p,O,l,T,C,q,b⟩:=d
 obtain ⟨U,E,s,Q,A,t,u,y,z,Ua,Ub,m,H,Uc,Ud,Ue,Uf,B⟩:=f
 have F:0<=h-128 /\ 0<=128-h:=by clear * - W;omega
 have hg:0<g:=by clear * - U W;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 exact _goL 23 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),fund,a] [_q14,_q15,(_p _v7),(_p (_s _v5 _v8)),(_p (_s _v0 (_n 128))),(_p (_s (_n 128) _v0)),_q23,_q16,(_p _v6),_q0,_q5,(_p _v2),_q1,(_p _v12),_q7,(_p _v10),_q8,_q3,_q4,_q2,(_p _v13),(_p (_a (_s _v1 _v2) _v3)),(_p (_s (_s _v2 _v3) _v1))] (_C 2 172 (_J 1 (_J 0 (_W 0x1122908c009c0d81100a40102968) (_J 0 (_W 0x52800) (_W 0xa423002703604402f40081434090))) (_J 1 (_C 11 (-1) (_W 0x4300605f) (_J 0 (_W 0x1122908c009c0d81100a40102968) (_J 0 (_W 0x2b23e8e424096c456c0a088070) (_W 0xa42d002704a01c02a40081434090)))) (_J 1 (_W 0x1d262c53e967ef0b6363a786c72cb70e15c8b21ca2dcb0f6393d403c26b9605ccb1f7859) (_W 0x1b6d343812238e24402fe3802050a239)))) (_W 0x28c1fb4740e38288e08801a88102a)) 23 ⟨A,B,C,E,F.1,F.2,G,H,K,L,M,N,O,P,Q,T,U,b.1,b.2,j,l,m.1,m.2⟩ (by decide +kernel)
private theorem uB8M (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (U:h=128) (G:0<=fund) (O:8*k-4*w-34-31*i<=fund) : 0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,l,W,P,m,n,o,H,K,L,B,M,p⟩:=f
 obtain ⟨N,b,q,d,s,A,t,u,y,z,Ua,C,Q,S,E⟩:=j
 have T:0<=h-128 /\ 0<=128-h:=by clear * - U;omega
 have hg:0<g:=by clear * - N U;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 exact _goL 25 5 [h,k,r,w,D,e,i,x,v,g,c,(0:ℤ),fund,a] [_q17,(_p _v7),_q18,_q19,_q24,_q23,(_p _v12),_q1,(_p _v13),(_p _v10),_q6,_q8,_q5,(_p _v5),_q20,_q21,(_p (_s _v0 (_n 128))),(_p (_s (_n 128) _v0)),(_p _v6),_q0,(_p (_s _v5 _v8)),_q7] (_J 0 (_W 0x477dcf9096e783562c0b0b1e07054f03aa5926873c93649e1d5cb09a382232d13649e19acb048c678) (_J 0 (_W 0x466bcf06ac5816163c0e0a9e0754b0cd6591df73c13649e1d5cb09a382232d13649e19acb04d0e78) (_J 0 (_J 4 (_W 0x408a5646044048230e8003a51814110) (_W 0x4087437646044048f40008c51814110)) (_W 0x1721cd7215d2c450c01c768e0588869617871d03a165d0388e0ee38)))) 22 ⟨A,B,C.1,C.2,E,F,G,H,K,L,M,N,O,P,Q,S,T.1,T.2,V,W,b,d⟩ (by decide +kernel)
theorem uB8I (height:h=128) : ux9.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uB8J base cur height pos floor
 .exact uB8K base cur height pos floor
 .exact uB8L base cur height pos floor
 .exact uB8M base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row12_94
end
section
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux7 : EdgeRate70 :=⟨20,67,-87,-53,103,-103,36,51,26,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB75 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (l:h=4) (q:0<=fund) (s:8*k-4*w-34-31*i<=fund) : 0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨H,t,P,u,K,m,p,b,y,F,M,N,O⟩:=n
 obtain ⟨E,d,W,A,V,z,Q,B,C,S⟩:=o
 have L:0<=h-4 /\ 0<=4-h:=by clear * - l;omega
 have hg:¬0<g:=by clear * - E l;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x):=by clear * - hn;omega
 exact _goL 15 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2)] [_q12,_q10,_q22,(_p _v9),(_p (_g _v9)),(_p _v10),(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 20 _v1) (_m 67 _v2)) (_m 87 _v5)) (_m 53 _v9)) (_m 103 _v6)) (_m 103 _v8)) (_m 36 _v4)) (_m 51 (_n 0))) (_m 26 _v10)) (_m 4 _v7)))),(_p _v6),_q2,(_p (_s _v0 (_n 4))),(_p (_s (_n 4) _v0)),(_p _v7),_q6,_q3,_q4,_q0,(_al (_p (_s _v2 (_n 2))) (_al (_p (_g _v2)) (_al (_p (_s _v3 (_n 2))) (_p (_g _v3))))),_q9,(_al (_p (_g _v8)) (_al (_p _v3) (_p (_s (_a _v1 _v3) (_n 1))))),_q13,_q1,(_p (_s (_a _v2 _v6) _v3)),(_p _v2),(_p (_a _v1 _v6))] (_C 11 (-1) (_W 0x21207e5047) (_J 2 (_J 19 (_W 0xe20e9d87038a5b76566382a334381b22cb4408e0420b229c5a) (_J 18 (_W 0x950dc1c720f5ac70145707020858f81c14268e27873903a) (_J 18 (_W 0x2cc388d1c720f63c70345ec702b658661c24338e34c722165a) (_W 0x951dc1d720e9ac701457070208581dd2c14268e27873903a)))) (_J 2 (_C 1 8 (_J 1 (_J 0 (_W 0xc28e8a83fe6292540a8290e00842b89506a0cc38) (_W 0x4a857661da4950561c668e00842b89506a0ac38)) (_J 1 (_W 0x43801) (_J 1 (_W 0x6e4710a3acd1eb30e798350492452c1510210ae59a39) (_J 0 (_J 16 (_W 0x4aa7336a6ac38521c01085712a090cc38) (_J 16 (_W 0xd68e8aa152561c354521c01085712a090cc38) (_J 16 (_W 0x55879ccda9ab0e06801085712a090cc38) (_W 0xd68e1f952561c354661c01085712a090cc38)))) (_C 11 0 (_W 0x2119ca07e0) (_W 0xd68e0a857661cab0e1aa668e00842b895049)))))) (_J 0 (_W 0x12a10a38afcc1a8243512a0cc380210ae6cc38) (_J 1 (_W 0x4a84f661da52b0e3347004215c9a8730) (_J 1 (_W 0x43801) (_J 1 (_W 0x4a857661d350493a0ac38cd1c01085722a0ac38) (_W 0x25427b30e9a8951561c668e00842b924730)))))) (_J 17 (_C 1 0 (_W 0xf20e4adcb26c598751e3b15b2c8d3661c24338e34c72cc3a) (_J 0 (_W 0x4a8c28f9a9f314a2a0cc380210ae6cc38) (_C 11 0 (_W 0x211bca07e0) (_W 0xd68e0a84f6a2cc39561ca5e68e00842b8952)))) (_J 17 (_W 0x40fcc2) (_W 0x103f03f04f)))))) 24 ⟨A,B,C,E.1,E.2,F,G,H,K,L.1,L.2,M,N,O.1,O.2,P,Q,S,V,W,b,d,m,p⟩ (by decide +kernel)
private theorem uB76 (N:EdgeCore70 i v k r e w g a c x D h) (O:EdgeCase170 i v k r e w g a c x D h)
 (C:h=4) (V:0<=fund) (W:8*k-4*w-34-31*i<=fund) : 0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨E,b,P,d,F,f,Q,S,j,G,H,K,l⟩:=N
 obtain ⟨B,T,m,n,o,p,q,s,t,u,y,U,A,z,Ua,Ub⟩:=O
 have L:0<=h-4 /\ 0<=4-h:=by clear * - C;omega
 have hg:0<g:=by clear * - B C;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain A|A:=A
 .linarith only[M,E,H,K,B,T,U,A,L,F,S,G]
 .linarith only[M,E,H,K,B,P,A,L,F,Q,G]
private theorem uB77 (u:EdgeCore70 i v k r e w g a c x D h) (y:EdgeCase270 i v k r e w g a c x D h)
 (s:h=4) (z:0<=fund) (Ua:8*k-4*w-34-31*i<=fund) : 0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨G,t,N,Ub,M,o,Uc,K,n,b,E,Ud,L⟩:=u
 obtain ⟨U,V,d,P,A,Ue,Uf,Ug,Uh,Ui,Uj,H,O,S,W,Uk,f,B⟩:=y
 have C:0<=h-4 /\ 0<=4-h:=by clear * - s;omega
 have hg:0<g:=by clear * - U s;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 exact _goL 16 6 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),(0:ℤ),a] [_q14,_q15,(_p (_s _v0 (_n 4))),(_p (_s (_n 4) _v0)),(_p _v7),_q25,(_p _v6),(_p (_a (_s _v1 _v2) _v3)),(_p (_s (_s _v2 _v3) _v1)),_q1,_q3,_q4,_q2,_q0,_q16,_q7,(_al (_p (_s _v4 _v9)) (_p (_s (_a _v2 _v6) _v0))),_q8,(_p (_s _v5 _v8)),(_al (_p (_g _v8)) (_p (_s _v2 (_n 2)))),(_p _v10),_q26,(_al (_p (_s _v9 (_m 8 _v0))) (_p (_s _v4 (_m 2 _v0)))),(_p _v13),(_p _v2),(_p _v8)] (_C 11 (-1) (_W 0x2120be005f) (_J 16 (_J 1 (_J 0 (_J 19 (_W 0x3ae396ce41da68e1ac76d6382a254230705014428a30) (_W 0x3b83a6b1c268e79070d63a2a2540774b05014428a30)) (_J 0 (_W 0x52000) (_W 0xf08e1ff20edac73be39701c1512a11838280a3ae384609a38))) (_J 1 (_J 19 (_J 0 (_W 0x3ae396ce41da68e1ac76d6382a254230705014428a30) (_J 0 (_W 0x1d71cb80f390769a3c6b1c1512a1f038280a2141ac70a038) (_W 0x75c72b539078a03b6b1c1512a14e38280a342384609a38))) (_J 0 (_W 0x3b83a6b1c268e79070d63a2a2540774b05014428a30) (_J 0 (_W 0xee0ed3473c8386b1d1512a03ba58280a2141ac70a038) (_W 0xee0e94075c8386b1d1512a03ba58280a342384609a38)))) (_J 1 (_W 0x77075023a1642c598e95871663a6a1c388e4460b0d0544bf0b1b839) (_W 0x29a3a1862c358eb9070d63a2a2540400b050147b471b839)))) (_C 11 1 (_J 1 (_J 0 (_W 0x900962b8b89613470d638e41c0b6160400b2544a89405117d2ca30) (_J 0 (_W 0x52000) (_W 0xb80e5ac71c8386b1d1512a020058280a2290584609a38))) (_J 1 (_J 0 (_W 0x900962b8b89613470d638e41c0b6160400b2544a89405117d2ca30) (_J 0 (_W 0xf20e770709a3a1502d1512a0940a028f40e1ac70a038) (_W 0xc58e54071c8386b1d1512a020058280a225a584609a38))) (_J 1 (_W 0x25825b1712d5a8e89b0b5f6387e04b8581602cd48e31c7550945574b02e259) (_W 0x8481f8580008e101)))) (_C 3 5 (_J 22 (_J 0 (_W 0x1e11c476a4d1c358e37c74e0382a25405b0b05014428a30) (_J 0 (_W 0x213e920) (_W 0xf08f119b5b58e37c74e0382a25405b0b0501475c729a38))) (_C 1 4 (_C 8 0 (_J 1 (_W 0x79075ae38aed09a386b1db58e0a8950871c140505a1ca31) (_J 1 (_J 21 (_W 0xf20eb5c7a8d1a13470d63b6b1c1512a10e38280a0b43b) (_W 0x79075ae3d501e380e13478d6382a25421c7050145f070d639)) (_J 1 (_W 0x5587db838b31cc08eac079663a6a1c388e70470d0544650b1b839) (_W 0x59872541fa12541d3516a854068012588531)))) (_C 10 7 (_C 11 3 (_J 1 (_W 0x20fe0ce901) (_J 1 (_W 0xa80ec6e4b11dc0753c39731d6e0e0a895016c2c140510a0d639) (_J 1 (_W 0x5587a2e45811f2ce78e84f4b823e5acd1c520e7347190b44b78b02e459) (_W 0x848338580008e101)))) (_W 0x42720a2b90a80103f)) (_J 0 (_W 0x3c2388fc83a4d1c358e77c72e0382a254230705014428a30) (_J 0 (_W 0x53477c2388ed6d638df1d380e0a895016c2c14050cb1d530) (_W 0x784711da119358e37c74e0382a25405b0b050145ac729a38))))) (_C 8 0 (_J 1 (_W 0x59870547485f420d45a559f300242d1e9) (_J 1 (_W 0x59870547e857484208cda9fd0024491e9) (_J 1 (_W 0x5587db838b31cc08eac079663a6a1c388e70470d0544650b1b839) (_W 0x598705423a128e4d45aab5002444ab1)))) (_C 11 3 (_J 1 (_J 0 (_W 0x2547485f420d419870d2acea47004949e8) (_J 0 (_W 0x52000) (_W 0x784711dadac71be3a701c1512a02d858280a3ae384609a38))) (_J 1 (_J 0 (_W 0x2547485f420d419870d2acea47004949e8) (_J 0 (_W 0x951851c47564847e9733ae1c012521a8230) (_W 0x222e588eb4d4071883a8b1c1512a02d858280a342384609a38))) (_J 1 (_W 0x6b470ff90711e39671d7a8f39870ac39661c3e8e5987090344920b1c839) (_W 0x840338580008e101)))) (_J 21 (_W 0xf08e27a32e41d268e1ac73be39701c1512a11838280a0be3b) (_W 0x30a392acd41192b2423f4b99d70e0091163b)))))) (_W 0x5c0743d08a310fa04c3e9530d2411910e3b))))) 26 ⟨A,B,C.1,C.2,E,F,G,H.1,H.2,K,L.1,L.2,M,N,O,P,S,U,V,W,b,d,f,n,o,t⟩ (by decide +kernel)
private theorem uB78 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (l:h=4) (q:0<=fund) (s:8*k-4*w-34-31*i<=fund) : 0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨N,m,U,t,H,u,y,K,L,S,E,M,j⟩:=n
 obtain ⟨O,p,V,T,z,B,Ua,Ub,Uc,Ud,A,F,b,f,d⟩:=o
 have C:0<=h-4 /\ 0<=4-h:=by clear * - l;omega
 have hg:0<g:=by clear * - O l;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 exact _goL 18 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),(0:ℤ),a] [(_al (_p (_s _v9 (_m 8 _v0))) (_al (_p _v4) (_al (_p (_s (_a (_s _v0 _v1) _v2) _v3)) (_p (_s (_a (_s _v1 _v2) _v3) (_m 5 _v0)))))),_q17,(_p (_s _v0 (_n 4))),(_p (_s (_n 4) _v0)),(_p _v7),_q18,_q19,_q25,_q2,_q1,(_p _v13),_q6,(_p _v6),_q8,(_p _v10),_q7,_q0,_q26,_q20,_q24,_q21,_q3,_q4,(_p _v8),(_p (_s _v5 _v8))] (_J 1 (_W 0x871bc1d09b9689b4b035e581752c3b8e0654b01445d4b134543cb02e659) (_J 1 (_W 0x21c6f07626e58ca04da591752c3b8e0654b01445d4b1347bc7035e59) (_J 1 (_C 2 11 (_C 6 0 (_W 0x9434a44f8a2819509009) (_J 0 (_W 0x2cc38561c4f671dc78e39070cc388f1c24f20e068b24961f4702ba58) (_J 0 (_W 0x24da5d0e3783b1372c6521752c3b8e0654b01445d4b1347bc7235e58) (_J 0 (_W 0x2cc38561c57671c7a8e63c71c838661c478e1279070344b24b2fa38) (_C 3 21 (_W 0xb50e334713d9872841e072d415872d402ac38492232c950) (_W 0x12909ae2e281109)))))) (_J 0 (_W 0x55871023a1182c598e37070d438b31c34ee0e0a8a50961c47026458) (_J 0 (_W 0x2adb19b38e0086e0e5b8711423c7092dc381a5911e38) (_J 0 (_W 0x558730238b01c08c162cc71b8386a1c598e1a77070544674b2e238) (_J 17 (_W 0x44c8b0ac38811d08c162cc71b8386a1c598e1a77070545284b0e239) (_C 11 5 (_W 0x210206f047) (_J 19 (_W 0x75c70e03b6b1cf20e540729a3af81c358e4a8950502832d150) (_W 0x25435473ec9a877cc168212861c3530151481332d150)))))))) (_W 0xbb0e4e78b4616589b1cc4496143cb0642594212c3513212c478e603cb059e59)))) 25 ⟨A,B,C.1,C.2,E,F.1,F.2,G,H,K,L,M,N,O,S,T,U,V,b,d,f,j.1,j.2,m,p⟩ (by decide +kernel)
theorem uB74 (height:h=4) : ux7.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uB75 base cur height pos floor
 .exact uB76 base cur height pos floor
 .exact uB77 base cur height pos floor
 .exact uB78 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end
