import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.P8Pay74x1
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _h0:=0x274ec804a4258e3484b001306e4344f80d0
private def _h1:=0x2740f959009484b1c6909600260dc8d88d1
private def _h2:=0x4e81f2b20149638d212c004c1b954a40d0
private def _h3:=0x5ec7617a492c70957c004c1b99f2
private def _h4:=0x17b1f05e93484b1cc20e004c1b99f2
private def _h5:=0x14602cc43161708b004318758e06bcb1586586b1c8eb963924b233858
private def _h6:=0xf704a13039a20da041c8be0e1a1e8250e92874f838
private def _h7:=0x8542e0108520040f803205964810c8
private def _h8:=0x4280132e0108520040f8032059091c9
private def _h9:=0x8500265c04a40081f00640b28908c8
private def _ha:=0x1a2a13e4a4024d8832059812
private def _hb:=0xd108e13e610a42b8832059812
private def _hc:=0x1d31c2e1164934b1175c5d470732595c22c6301d72c1ba168dd0b4b8458
private def _hd:=0x475cb249a58ab1c1ba16218f58e10e4b18c1d471d6381a36038
private def _he:=0x4934b156383742c4315872c21c963183a8e3ac70342c0703ae58
private def _hf:=0x11612c90916875cb25fc5a24d2c084164c8ae1160b14b18c1d471d6386e042459
private def _hg:=0x475cb2b845a24d2c378e5289269614a4b18c1d471d6385606e859
private def _hh:=0x48d8b028387819af3cfe8e9c5ccf24036781f2f3c1fb9621a4b066a591f2f3c3359608dcb03e1278
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s (_n 1) _v10))
private abbrev _q1:=(_p (_s (_s (_n 1) _v6) _v7))
private abbrev _q2:=(_p (_a (_s (_s (_m 2 _v3) _v2) (_m 4 _v7)) (_m 3 _v6)))
private abbrev _q3:=(_p (_s (_s _v1 _v10) (_m 2 _v11)))
private abbrev _q4:=(_p (_s (_a (_m 2 _v11) _v10) _v1))
private abbrev _q5:=(_p (_a _v5 _v4))
private abbrev _q6:=(_p (_s _v9 (_m 4 _v4)))
private abbrev _q7:=(_p (_a (_s _v8 _v9) (_m 4 _v4)))
private abbrev _q8:=(_p (_s _v4 (_n 128)))
private abbrev _q9:=(_p (_s (_n 128) _v4))
private abbrev _q10:=(_le (_s (_s (_s (_m 8 _v3) (_m 4 _v2)) (_n 34)) (_m 31 _v6)) _v13)
private abbrev _q11:=(_p (_s _v4 (_n 256)))
private abbrev _q12:=(_al (_p (_s (_s (_s _v1 _v2) _v3) _v4)) (_al (_p (_s (_a (_s _v3 _v1) _v2) _v4)) (_bo (_p (_a (_s _v3 _v1) _v2)) (_p (_s (_s _v1 _v2) _v3)))))
private abbrev _q13:=(_al (_p _v5) (_al (_p (_s (_s (_s _v1 _v2) _v3) _v4)) (_al (_p (_s (_a (_s _v3 _v1) _v2) (_m 3 _v4))) (_p (_s _v0 (_m 4 _v4))))))
private abbrev _q14:=(_al (_p _v5) (_al (_p (_s (_s (_s _v1 _v2) _v3) _v4)) (_p (_s (_a (_s _v3 _v1) _v2) _v4))))
private abbrev _q15:=(_al (_p (_g _v7)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v2))))
private abbrev _q16:=(_p (_s (_a _v1 _v6) _v2))
private abbrev _q17:=(_al (_p _v2) (_p (_a _v3 _v2)))
private abbrev _q18:=(_al (_p (_s _v9 (_m 8 _v4))) (_al (_p (_s _v5 (_m 6 _v4))) (_al (_p (_a (_a (_s (_s (_m 3 _v4) _v12) (_m 2 _v9)) _v2) _v1)) (_p (_a (_a (_s (_m 6 _v4) (_m 2 _v9)) _v1) _v6)))))
private abbrev _q19:=(_p (_a (_a (_s _v5 _v9) _v1) _v6))
private abbrev _q20:=(_p (_a (_s _v3 _v1) _v2))
private abbrev _q21:=(_p (_s (_s _v1 _v2) _v3))
private abbrev _q22:=(_al (_p (_s _v9 (_m 8 _v4))) (_al (_p _v5) (_al (_p (_s (_a (_s (_m 5 _v4) _v3) _v1) _v2)) (_p (_s (_a (_s _v3 _v1) _v2) (_m 9 _v4))))))
private abbrev _q23:=(_p (_a (_s (_s _v2 (_m 2 _v9)) _v12) _v1))
private abbrev _q24:=(_p (_s (_s (_a (_m 2 _v9) _v12) _v1) _v2))
private abbrev _q25:=(_p (_s (_s (_a (_m 2 _v1) _v6) (_m 4 _v7)) _v2))
private abbrev _q26:=(_al (_p (_s _v9 (_m 12 _v4))) (_al (_p (_s (_m 4 _v4) _v9)) (_p (_s _v8 _v9))))
private abbrev _q27:=(_al (_p (_g _v7)) (_bo (_p (_s _v12 (_n 1))) (_p (_s (_n 1) _v12))))
private abbrev _q28:=(_p (_s (_a (_a (_s (_a (_m 4 _v9) (_m 4 _v1)) (_m 2 _v10)) (_m 5 _v6)) (_n 2)) (_m 5 _v2)))
private abbrev _q29:=(_al (_p (_g _v7)) (_p (_s _v1 (_n 2))))
private abbrev _q30:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 _v1) (_m 25 _v10)) (_m 15 _v9)) (_m 23 _v6)) (_m 30 _v7)) (_m 10 _v5)) (_m 21 _v10)) (_m 8 _v8)) (_m 2 _v0)) (_m 1 _v13))))
private abbrev _q31:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 62 _v1) (_m 62 _v10)) (_m 37 _v9)) (_m 57 _v6)) (_m 76 _v7)) (_m 25 _v5)) (_m 19 _v8)) (_m 4 _v0)) (_m 2 _v13))))
private abbrev _q32:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 _v3) (_m 66 _v1)) (_m 76 _v10)) (_m 45 _v9)) (_m 91 _v6)) (_m 100 _v7)) (_m 30 _v5)) (_m 31 _v8)) (_m 5 _v0))))
private abbrev _q33:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 6 _v3) (_m 35 _v1)) (_m 40 _v10)) (_m 24 _v9)) (_m 52 _v6)) (_m 80 _v7)) (_m 16 _v5)) (_m 12 _v8)) (_m 3 _v0))))
private abbrev _q34:=(_al (_p (_s _v9 (_m 8 _v4))) (_p (_s (_m 4 _v4) _v9)))
private abbrev _q35:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 _v1) (_m 25 _v10)) (_m 15 _v9)) (_m 23 _v6)) (_m 30 _v7)) (_m 10 _v5)) (_m 21 (_n 0))) (_m 8 _v8)) (_m 2 _v0)) (_m 1 _v13))))
section ProofsMoreEdge72row15_72275
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxm : EdgeRate70 :=⟨758,4986,-5744,-3410,5183,-7000,2274,0,1705,379⟩
private theorem uDOr (Q:EdgeCore70 i v k r e w g a c x D h) (S:EdgeCase070 i v k r e w g a c x D h)
 (W:256<=h) : 0<=uxm.value i v k r e g c x D:=by
 obtain ⟨N,b,F,d,G,T,U,O,f,H,K,P,j⟩:=Q
 obtain ⟨L,V,C,l,m,n,o,B,p,A⟩:=S
 have E:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain A|A|A:=A
 .omega
 .obtain C|C:=C
  .linarith only[M,K,P,L,C,F,A,E,G,U,O,H]
  .linarith only[M,N,K,P,L,C,F,A,E,G,O,H]
 .obtain B|B|B|B:=B
  .linarith only[M,N,K,L,V,F,B,A,E,G,T,H]
  .linarith only[B,A,E]
  .omega
  .omega
private theorem uDOs (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256<=h) : 0<=uxm.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDOt (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase270 i v k r e w g a c x D h)
 (b:256<=h) : 0<=uxm.value i v k r e g c x D:=by
 obtain ⟨N,d,O,f,E,V,j,F,W,P,G,l,m⟩:=T
 obtain ⟨Q,S,H,n,B,o,p,q,s,t,u,K,L,y,z,Ua,Ub,A⟩:=U
 have C:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 .obtain B|B|B:=B
  .omega
  .linarith only[B,A,C]
  .linarith only[M,N,G,S,B,K,L,A,C,E,V,F]
 .obtain H|H:=H
  .omega
  .omega
 .linarith only[M,N,G,Q,O,K,L,A,C,E,F,W,P]
 .linarith only[M,G,Q,S,O,K,L,A,C,E,F,P]
private theorem uDOu (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase370 i v k r e w g a c x D h)
 (f:256<=h) : 0<=uxm.value i v k r e g c x D:=by
 obtain ⟨H,T,d,j,B,l,m,N,O,K,C,L,U⟩:=W
 obtain ⟨P,n,o,V,p,A,q,s,t,u,y,M,Q,S,E⟩:=b
 have F:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 .linarith only[G,H,C,L,V,A,M,Q,S,F,B,N,O]
 .linarith only[G,H,C,P,A,M,Q,S,F,B,N,O,K]
 .obtain E|E:=E
  .have hr:6*g-10*h<=5*r+3*i:=by clear * - N A M O T;omega
   have hk:2*g-r<=2*k+3*i:=by clear * - N M O T;omega
   rcases le_or_gt (1:ℤ) i with lo|lo
   .linarith only[lo,hr,hk,G,C,L,P,E,F,B,K]
   rcases le_or_gt e (0:ℤ) with low|low
   .linarith only[low,hr,hk,G,H,C,L,P,E,F,K]
   have rplus:6*g-10*h+1<=5*r:=by clear * - hr lo low B U;omega
   have kplus:2*g-r+1<=2*k:=by clear * - hk lo low B U;omega
   linarith only[rplus,kplus,G,H,C,L,P,E,F,B,K]
  .linarith only[G,H,C,L,P,A,d,M,E,F,B,N,K]
 .linarith only[G,H,C,L,V,A,M,Q,S,F,B,O,K]
theorem uBUQ (height:256<=h) : uxm.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDOr base cur height
 .exact uDOs base cur height
 .exact uDOt base cur height
 .exact uDOu base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_72275
section ProofsEdgeRefund13x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyU : EdgeRate70 :=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9p (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=128) (W:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨K,o,M,p,L,Q,n,j,q,G,N,U,S⟩:=l
 obtain ⟨F,V,b,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-128 /\ 0<=128-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _goL 17 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),(0:ℤ),fund] [_q12,_q13,_q14,_q8,_q9,(_p _v9),(_p (_g _v9)),(_p _v8),_q31,(_p _v6),_q0,_q1,(_p _v0),_q15,_q10,(_p _v1),_q3,_q4,_q5,_q16,(_p _v13),_q17,_q2,(_p (_a _v3 _v6))] (_C 11 (-1) (_W 0x43824057) (_J 21 (_J 0 (_W 0x69c71ec05f0b0045f07a5417c7026a59685e1c5c0eae07426a58) (_J 0 (_J 1 (_W _h0) (_J 1 (_W 0x42400) (_J 1 (_W _h1) (_W _h2)))) (_J 2 (_J 13 (_W _h3) (_C 11 0 (_W 0x2113c62057) (_W _h4))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W 0x1c8d247cc2522286901600260dc9b9690) (_J 0 (_J 1 (_W _h0) (_J 1 (_W 0x42400) (_J 1 (_W _h1) (_W _h2)))) (_J 2 (_J 13 (_W _h3) (_C 11 0 (_W 0x2113c62057) (_W _h4))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P,Q,S.1,S.2,U,V,W,b,j,n⟩ (by decide +kernel)
private theorem uB9q (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund) : 0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-128 /\ 0<=128-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uB9r (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase270 i v k r e w g a c x D h)
 (T:h=128) (M:0<=fund) (F:8*k-4*w-34-31*i<=fund) : 0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨l,m,G,n,C,O,o,H,d,U,K,p,V⟩:=W
 obtain ⟨P,f,q,Q,A,s,t,u,y,z,Ua,j,N,Ub,Uc,Ud,Ue,B⟩:=b
 have E:0<=h-128 /\ 0<=128-h:=by clear * - T;omega
 have hg:0<g:=by clear * - P T;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _goL 24 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a,fund] [_q26,_q18,_q0,_q8,_q9,_q10,_q1,_q2,(_p _v0),_q31,(_p _v13),_q19,(_p _v1),_q6,_q7,(_p _v8),_q3,_q4,(_p _v12),(_p (_s _v10 _v7)),_q20,_q21] (_C 11 (-1) (_W 0x430809e2) (_J 1 (_J 0 (_W _h5) (_J 0 (_W 0x52400) (_W 0x18862c2e116008630eb1c0d7962b0cb0d639ce72c724960670b08c058))) (_J 1 (_J 0 (_W _h5) (_J 0 (_W 0xbd8e859691268048c84e012102c0f8110) (_W 0x3446584252c14630eb1c0e596294cb0e4399ad2c724960670b08c058))) (_J 1 (_W 0x44434f433287a15e43c92aa9e47338f0268581262c24d9633a8b047ce781182ca44c1e11dc4f0332879) (_W 0x5180b3c92595c22c4b0c61d63811b2c689963d8afe963924b110c59))))) 22 ⟨A,B,C,E.1,E.2,F,G,H,K,L,M,N,O,P,Q,U,V.1,V.2,d,f,j.1,j.2⟩ (by decide +kernel)
private theorem uB9s (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase370 i v k r e w g a c x D h)
 (U:h=128) (K:0<=fund) (Q:8*k-4*w-34-31*i<=fund) : 0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨V,l,f,m,B,n,o,L,M,N,C,O,p⟩:=b
 obtain ⟨P,j,q,W,s,A,t,u,y,z,Ua,E,S,T,F⟩:=d
 have G:0<=h-128 /\ 0<=128-h:=by clear * - U;omega
 have hg:0<g:=by clear * - P U;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _goL 25 5 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),a,fund] [_q22,_q0,(_p _v0),_q23,_q24,_q27,_q8,_q9,_q31,(_p _v13),_q2,(_p _v12),(_p _v8),_q5,_q6,_q10,_q25,_q28,(_p _v6),_q7,_q1,(_p (_s _v10 _v7))] (_J 0 (_W 0x47a00f251458198c3c09e164a088f24c86784f32c0fc160668b313107a26433c33596179ccf04aea78) (_J 0 (_W 0x4a28b033187813c2c37a1647a00f04c86784f32c0fc160668b237a67a26433c33596179ccf0504478) (_J 0 (_J 5 (_W 0x5887774387c1c2f0e2e471a40083494418e6e4705404d4b0f638) (_W 0x60c74c43bba1c3e0e17873a400834945c8e6e4705406e4b0f638)) (_W 0x124b2c548e588710c0a8fc8e0a8094968088fe9684a4b0f40694b13e38)))) 22 ⟨A,B,C,E.1,E.2,F,G.1,G.2,H,K,L,M,N,O,P,Q,S,T,V,W,f,j⟩ (by decide +kernel)
theorem uB9o (height:h=128) : uyU.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uB9p base cur height pos floor
 .exact uB9q base cur height pos floor
 .exact uB9r base cur height pos floor
 .exact uB9s base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund13x72
section ProofsTEdgeCost13x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMg (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=128) : 0<=uyH.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,d,m,f,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have S:0<=h-128 /\ 0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 exact _goL 16 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2)] [_q15,_q13,(_p _v8),(_p _v9),(_p (_g _v9)),(_al (_p (_s _v1 (_n 2))) (_al (_p (_g _v1)) (_al (_p (_s _v2 (_n 2))) (_p (_g _v2))))),_q12,_q32,(_p _v6),_q3,_q4,_q0,_q5,(_p _v0),_q8,_q9,_q14,_q16,_q1,_q17,(_p _v1),_q2,(_p (_a _v3 _v6))] (_C 11 (-1) (_W 0x21408e0057) (_J 6 (_J 19 (_W 0x15206c5607196d41a148258ec1c4638ab2) (_W 0x811cf1c08196dac702c16471c63a1f62c14628e61872b83a)) (_J 6 (_J 1 (_W 0x3c458c700480834a58ead07000231c558291) (_J 1 (_W 0x210fc81) (_J 1 (_C 3 384 (_J 0 (_J 5 (_W 0x409b42904b1d280e03c4238ab0020c638) (_J 5 (_W 0xcb8f409b42924b1c280e0204238ab0020c638) (_J 5 (_W 0x52c76d0a412c742c03c4238ab0020c638) (_W 0xcb8e27b42924b1c2d0e0204238ab0020c638)))) (_W 0x4009e519c00)) (_J 0 (_W 0x102106387ea45a148011e20b4381471562c638) (_C 11 0 (_W 0x211dc009e0) (_W 0x1971c016631e342924b1c5f0e051c558011)))) (_C 3 128 (_J 0 (_J 5 (_W 0x40a2904b1d280e0004388471560d0c638) (_J 5 (_W 0xcb8f40a2924b1c280e0004008471560d0c638) (_J 5 (_W 0x52c78a412c742c0004388471560d0c638) (_W 0xcb8e2ba924b1c2d0e0004008471560d0c638)))) (_W 0x8013c0fca0)) (_J 0 (_W 0x102106387e04948011e20b4381471560d0c638) (_C 11 0 (_W 0x211dc009e0) (_W 0x1971c016631ea924b1c5f0e0004638ab069))))))) (_J 16 (_C 3 0 (_W 0xef1971c9f0166a49ad2c7034007c638ab2) (_J 0 (_W 0x408c18f94934811e20b4381471562c638) (_C 11 0 (_W 0x211fc009e0) (_W 0xcb8e0083f631ca926b4b1c5f0e0004638ab2)))) (_J 16 (_W 0x4207e6) (_W 0x207e1077)))))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K,L.1,L.2,M,N,O,S.1,S.2,U,V,W,b,d,f,m⟩ (by decide +kernel)
private theorem uDMh (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128) : 0<=uyH.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDMi (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (m:h=128) : 0<=uyH.value i v k r e g c x D:=by
 obtain ⟨G,n,V,o,C,Q,p,H,l,b,E,q,M⟩:=f
 obtain ⟨d,W,A,L,s,t,u,y,z,Ua,Ub,K,N,Uc,O,Ud,Ue,B⟩:=j
 have P:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 exact _goL 18 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a] [_q34,_q18,_q0,(_p _v0),_q32,(_p _v6),_q2,_q20,_q21,_q7,_q3,_q4,_q19,_q29,_q8,_q9,(_p _v1),_q1,(_p (_s _v10 _v7)),(_p _v8),_q6,(_p _v12)] (_J 1 (_W 0x220659751c851591d2e0e408010981c140b01e72c4d1) (_J 1 (_C 11 (-1) (_W 0x434808e2) (_C 3 0 (_J 0 (_W 0xe35c8c6292a49589b03620684b1c8d0) (_W 0xef0971e8b54b1c2b13e07c06801a548090)) (_J 13 (_J 0 (_W 0x2ea390a020658591d2e0e408010981c140b0e31ccd0) (_W 0x20420c711d8c75c4159ad0e00d004148090)) (_C 11 0 (_W 0x2115c208e2) (_J 0 (_W 0x7ac7c2065a0a2b239751c2e0e40801019c2c140b06d1ccd0) (_W 0x233e5e1032f678e17072040080fb160a058150591c410)))))) (_J 1 (_W 0x5d47140389a1c08996c484b32a3bd237422070d07c0a3cb0ea39) (_W 0x37c385c1c08196ee8ac8f008010660502c079cb0ea39)))) 22 ⟨A,B,C,E,F,G,H,K.1,K.2,L,M.1,M.2,N,O,P.1,P.2,Q,V,W,b,d,l⟩ (by decide +kernel)
private theorem uDMj (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase370 i v k r e w g a c x D h)
 (b:h=128) : 0<=uyH.value i v k r e g c x D:=by
 obtain ⟨B,d,W,f,C,j,l,L,M,N,E,O,m⟩:=U
 obtain ⟨P,n,o,T,p,A,q,s,t,u,y,F,Q,S,G⟩:=V
 have H:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 exact _goL 20 5 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),a] [_q22,(_p _v6),_q0,(_p _v0),_q23,_q24,_q27,_q8,_q9,_q32,_q2,(_p _v12),(_p _v8),_q5,_q6,_q25,_q28,_q7,_q1] (_J 0 (_W 0x11162c02cc7221a59e51c470e94e52d728e2381549607c8b029258) (_J 0 (_W 0x416638a6222c58e51c470e9cb1d728e2381549607c8b021a58) (_J 0 (_J 6 (_W 0x37c38951c4d0e33c70aa3869489b1ce78e0f80bd9631070f238) (_W 0x3363bbe1c4a8e26872aa386948cf1ce78e0f80bd960580b0f238)) (_W 0x7b8030e01c88696344717a39e91072d5e8e23814a960868b0b238)))) 19 ⟨A,B,C,E,F.1,F.2,G,H.1,H.2,K,L,M,N,O,P,Q,S,T,W⟩ (by decide +kernel)
theorem uB9O (height:h=128) : uyH.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDMg base cur height
 .exact uDMh base cur height
 .exact uDMi base cur height
 .exact uDMj base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost13x70
section ProofsEdgeRefund12x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyT : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9k (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=128) (U:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-128 /\ 0<=128-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 19 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),(0:ℤ),fund] [_q12,_q13,_q14,_q8,_q9,(_p _v9),(_p (_g _v9)),(_p _v8),_q35,_q0,(_p _v6),_q1,(_p _v0),_q15,_q10,(_p _v1),_q3,_q4,(_p _v13),_q5,_q16,_q17,_q2,(_p (_a _v3 _v6))] (_C 11 (-1) (_W 0x4382504f) (_J 21 (_J 0 (_W _h6) (_J 0 (_J 1 (_W _h7) (_J 1 (_W 0x42400) (_J 1 (_W _h8) (_W _h9)))) (_J 2 (_J 13 (_W _ha) (_C 11 0 (_W 0x2113c6304f) (_W _hb))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W _hc) (_J 0 (_J 1 (_W _h7) (_J 1 (_W 0x42400) (_J 1 (_W _h8) (_W _h9)))) (_J 2 (_J 13 (_W _ha) (_C 11 0 (_W 0x2113c6304f) (_W _hb))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P,Q,S.1,S.2,U,V,W,b,j,n⟩ (by decide +kernel)
private theorem uB9l (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund) : 0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-128 /\ 0<=128-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uB9m (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=128) (C:0<=fund) (L:8*k-4*w-34-31*i<=fund) : 0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0<=h-128 /\ 0<=128-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 20 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a,fund] [_q26,_q18,(_p _v13),_q0,(_p _v0),_q30,_q1,_q8,_q9,_q10,(_p _v1),_q2,_q19,_q29,_q7,_q6,(_p _v6),(_p _v8),_q3,_q4,(_p _v12),_q20,_q21] (_C 11 (-1) (_W 0x42c11cc3) (_J 1 (_J 0 (_W _hd) (_J 0 (_W 0x53400) (_W _he))) (_J 1 (_J 0 (_W _hd) (_J 0 (_J 13 (_W 0x73124d8e42922e80090010a8) (_W 0x6b8e41f6520008480010a8)) (_W (_x2 _he 107 0x1e88007000ea2001403440003 43 0x5)))) (_J 1 (_W _hf) (_W _hg))))) 23 ⟨A,B,C,E,F,G,H,K.1,K.2,L,M,N,O,P,Q,S,V,W,b.1,b.2,j,l.1,l.2⟩ (by decide +kernel)
private theorem uB9n (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (W:h=128) (B:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨b,l,d,m,G,n,o,H,K,Q,C,L,p⟩:=f
 obtain ⟨O,q,s,S,t,A,u,y,z,Ua,Ub,E,T,U,M⟩:=j
 have N:0<=h-128 /\ 0<=128-h:=by clear * - W;omega
 have hg:0<g:=by clear * - O W;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 24 5 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),a,fund] [_q22,(_p _v13),(_p _v0),_q23,_q24,_q30,_q0,_q2,(_p _v12),_q5,_q27,_q8,_q9,_q6,_q10,(_p _v8),_q7,_q25,_q28,(_p _v6),_q1,(_p _v7),(_p _v10)] (_J 0 (_W _hh) (_J 0 (_W (_x2 _hh 181 0x262a9d955dffc41ae79cb33e85420357c01 10 0x1f89)) (_J 0 (_C 1 358 (_W 0x5e8869d15c1cb78e548770360140a7b84414490) (_J 10 (_W 0x2e43b741d4d31412ccb8e328170a83a1125c02844090) (_W 0x810227922c858011684808b0080010))) (_W 0x16bd2c92099e5778b0b4389ff2c890968743cf38fe58101d3d09f9644074f04fe5852121e58)))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K,L,M,N.1,N.2,O,P,Q,S,T,U,b,d,l,m⟩ (by decide +kernel)
theorem uB9j (height:h=128) : uyT.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uB9k base cur height pos floor
 .exact uB9l base cur height pos floor
 .exact uB9m base cur height pos floor
 .exact uB9n base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund12x72
section ProofsEdgeRefund14x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyV : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9u (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=256) (U:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-256 /\ 0<=256-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 20 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),(0:ℤ),fund] [_q12,_q13,_q14,_q11,(_p (_s (_n 256) _v4)),(_p _v9),(_p (_g _v9)),(_p _v8),_q35,_q0,(_p _v6),_q1,(_p _v0),_q15,_q10,(_p _v1),_q3,_q4,(_p _v13),_q5,_q16,_q17,_q2,(_p (_a _v3 _v6))] (_C 11 (-1) (_W 0x4382504f) (_J 21 (_J 0 (_W _h6) (_J 0 (_J 1 (_W _h7) (_J 1 (_W 0x42400) (_J 1 (_W _h8) (_W _h9)))) (_J 2 (_J 13 (_W _ha) (_C 11 0 (_W 0x2113c6304f) (_W _hb))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W _hc) (_J 0 (_J 1 (_W _h7) (_J 1 (_W 0x42400) (_J 1 (_W _h8) (_W _h9)))) (_J 2 (_J 13 (_W _ha) (_C 11 0 (_W 0x2113c6304f) (_W _hb))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P,Q,S.1,S.2,U,V,W,b,j,n⟩ (by decide +kernel)
private theorem uB9v (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund) : 0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-256 /\ 0<=256-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uB9w (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=256) (C:0<=fund) (L:8*k-4*w-34-31*i<=fund) : 0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0<=h-256 /\ 0<=256-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 21 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a,fund] [_q26,_q18,(_p _v13),_q0,(_p _v0),_q30,_q1,_q11,(_p (_s (_n 256) _v4)),_q10,(_p _v1),_q2,_q19,_q29,_q7,_q6,(_p _v6),(_p _v8),_q3,_q4,(_p _v12),_q20,_q21] (_C 11 (-1) (_W 0x42c11cc3) (_J 1 (_J 0 (_W _hd) (_J 0 (_W 0x53400) (_W _he))) (_J 1 (_J 0 (_W _hd) (_J 0 (_J 13 (_W 0x73124d8e42922e80090010a8) (_W 0x6b8e41f6520008480010a8)) (_W (_x2 _he 107 0x1e88007000ea2001403440003 43 0x5)))) (_J 1 (_W _hf) (_W _hg))))) 23 ⟨A,B,C,E,F,G,H,K.1,K.2,L,M,N,O,P,Q,S,V,W,b.1,b.2,j,l.1,l.2⟩ (by decide +kernel)
private theorem uB9x (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (f:h=256) (C:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨Q,n,S,o,O,q,s,E,F,T,G,K,j⟩:=l
 obtain ⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0<=h-256 /\ 0<=256-h:=by clear * - f;omega
 have hg:0<g:=by clear * - L f;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _goL 25 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a,fund] [_q22,_q23,_q24,(_p _v13),_q2,(_p _v12),(_p _v0),_q30,_q5,_q6,_q27,_q11,(_p (_s (_n 256) _v4)),_q0,_q10,(_p _v6),_q1,(_p _v8),_q7,_q25,_q28,_q3,_q4,(_p _v7),(_p _v10),(_p (_s _v10 _v7))] (_J 0 (_W (_x0 _hh 30 0x40002f7e1f71b947687a73f614bdeedbece0d0848177f4a33c9d181)) (_J 0 (_W 0x48d8b028387919af3d7e8e21a4b22ace795592c99a9619acb03e5e783f72c11b9647cbcf0403678) (_J 0 (_C 10 0 (_W 0x4480107f939a2c008002058340458010) (_C 11 357 (_W 0x813a86d2a69123165022808) (_J 10 (_W 0x1e51c2d0f1c875349d07428259971ce50880a05c2a224b8090) (_W 0xe4010222942c058010004b40458010)))) (_W 0x16bd2daef16168713fe5924133c890968743cf58fe5813f2c13f9604074f2a444074f121e58)))) 26 ⟨A,B.1,B.2,C,E,F,G,H,K,L,M,N.1,N.2,O,P,Q,S,T,U,V,W,j.1,j.2,n,o,p⟩ (by decide +kernel)
theorem uB9t (height:h=256) : uyV.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uB9u base cur height pos floor
 .exact uB9v base cur height pos floor
 .exact uB9w base cur height pos floor
 .exact uB9x base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund14x72
section ProofsMoreEdge72row15_75231
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxn : EdgeRate70 :=⟨6,35,-40,-24,52,-80,16,0,12,3⟩
private theorem uDOv (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (n:256<=h) : 0<=uxn.value i v k r e g c x D:=by
 obtain ⟨O,o,F,p,A,S,j,Q,q,B,G,V,T⟩:=l
 obtain ⟨C,W,H,U,s,t,u,M,K,L⟩:=m
 have N:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have E:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 exact _goL 18 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2)] [_q0,(_p _v8),(_p _v9),(_p (_g _v9)),_q33,_q1,(_p _v0),_q17,_q12,_q14,_q13,_q11,(_p _v6),_q2,(_p _v1),_q3,_q4,_q15,_q5,_q16,(_p (_a _v3 _v6))] (_C 5 (-1) (_J 9 (_Z 21 9) (_J 9 (_J 7 (_W 0x9b14f1e2d0e578735c391092c0b06a0d0ee39ca18e38) (_W 0x46a043a8e098b316e051f400744283d0)) (_J 10 (_W 0x63198be8e220684514278e00744283d0) (_J 10 (_W 0x210004f) (_J 10 (_W 0x62069b317d1c044594278e00744283d0) (_W 0x62069b317d1c041445a78e00744283d0)))))) (_C 11 (-1) (_W 0x43420de0) (_J 8 (_J 7 (_W 0xa78e0db2d0e6b8755c381092c0b06a0d0ee39ca18e38) (_W 0x2341f843a8e1993306e051f400744283d0)) (_J 8 (_W 0x468c63317d1c454494278e00744283d0) (_C 2 0 (_J 17 (_W 0x3d33e385a736394f1c8190760462422689d1) (_C 11 0 (_W 0x2111c00fe0) (_W 0x33e39ea5aa9e39008016c08c44d8e022689d1))) (_W 0x8b09637471241bc7a6c60c7c5c16854538e54c7020058)))))) 21 ⟨A,B,C.1,C.2,E,F,G,H,K,L,M,N,O,Q,S,T.1,T.2,U,V,W,j⟩ (by decide +kernel)
private theorem uDOw (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256<=h) : 0<=uxn.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDOx (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (s:256<=h) : 0<=uxn.value i v k r e g c x D:=by
 obtain ⟨F,t,d,u,G,f,y,M,o,j,B,z,K⟩:=p
 obtain ⟨l,Q,T,N,C,Ua,Ub,Uc,Ud,Ue,Uf,H,V,O,L,Ug,Uh,A⟩:=q
 have S:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 exact _goL 19 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a] [_q18,(_p _v0),_q26,_q33,(_p _v6),_q0,_q20,_q21,_q3,_q4,_q29,_q2,_q7,(_al (_p (_s _v5 _v9)) (_p (_s (_a _v1 _v6) _v4))),(_p (_s _v10 _v7)),_q11,_q34,_q19,_q1,(_p _v1),(_p _v8),_q6,(_p _v12)] (_C 11 (-1) (_W 0x42c13c65) (_J 13 (_J 0 (_J 2 (_C 3 0 (_W 0x3123812f2db62d09a0d42a94b8e6a914050e9) (_J 10 (_W 0x188f213c680514f1cb3268aa004829) (_C 11 0 (_W 0x423b8065) (_C 3 2 (_W 0xc70671c570a0340280f2aa23c4004829) (_W 0xc47964f1e0d00a6cc9a20c7004829))))) (_J 2 (_W 0x2919c20) (_W 0x12e1f4068ad30c087a0ca3800502848))) (_J 0 (_J 16 (_J 2 (_C 10 0 (_W 0x2de3c2e234be88500c0952004829) (_C 2 0 (_J 10 (_W 0xc40144713c680514f1cbf189aa004829) (_C 11 0 (_W 0x423f8065) (_W 0x544711c9c3b00d00a6fc626087004829))) (_W 0x22c259928b51bc70a638831d1b0dd1c880166a128171))) (_J 2 (_W 0x2048ce2) (_W 0x12e234121687d20c086f1c290005029))) (_C 3 0 (_W 0x3123812f2db53515a2d42a94b8e6a914f44d0) (_J 10 (_W 0x188f2c14c28a78e599345500940d0) (_C 11 0 (_W 0x423b8065) (_C 3 2 (_W 0x638338e238510a2140795511e200940d0) (_W 0x623cb278e429853664d106380940d0)))))) (_J 0 (_W 0x16e1c5a8e32a0c51634c709e39967b4466cb0ec3869160dc38) (_W 0x1e20152087d01a21810de38e8094370)))) (_J 0 (_W 0x468b47d02e01403021bc71d012848) (_J 0 (_W 0x85107d03e01403021bc71d012848) (_J 0 (_W 0x1d60aa38ca49e399a1c08996959ad11db2c2b0e1a4586b0) (_W 0xb100a3f40688130c087a0a038094170)))))) 23 ⟨A,B,C,E,F,G,H.1,H.2,K.1,K.2,L,M,N,O,Q,S,T,V,d,f,j,l,o⟩ (by decide +kernel)
private theorem uDOy (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase370 i v k r e w g a c x D h)
 (V:256<=h) : 0<=uxn.value i v k r e g c x D:=by
 obtain ⟨B,W,C,b,E,d,f,M,F,N,G,O,j⟩:=T
 obtain ⟨Q,l,m,S,n,A,o,p,q,s,t,H,P,u,y⟩:=U
 have K:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 exact _goL 18 4 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),a] [_q22,(_p _v6),_q1,_q0,(_p _v12),(_p _v0),_q23,_q24,_q11,_q33,_q2,(_p _v8),_q5,_q25,_q6,_q7] (_J 0 (_W 0x5a8ad09a3d0515e397e1d0fc1dc709638ac1c490) (_J 0 (_W 0x1020b45a874143d17e1d0fc1dc709638ac1c4d0) (_J 0 (_W 0xb28e53c71942583464b70e058370e31c71a63814a2c6d0) (_W 0x2246584d0322518453874270771c550a01c110)))) 16 ⟨A,B,C,E,F,G,H.1,H.2,K,L,M,N,O,P,Q,S⟩ (by decide +kernel)
theorem uBUR (height:256<=h) : uxn.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uDOv base cur height
 .exact uDOw base cur height
 .exact uDOx base cur height
 .exact uDOy base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_75231
