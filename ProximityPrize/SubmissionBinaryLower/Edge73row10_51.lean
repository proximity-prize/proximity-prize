import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s (_s (_n 1) _v0) _v3))
private abbrev _q1:=(_p (_a (_s (_s (_m 2 _v4) _v1) (_m 4 _v3)) (_m 3 _v0)))
private abbrev _q2:=(_p (_s _v10 (_m 4 _v6)))
private abbrev _q3:=(_p (_a (_s _v8 _v10) (_m 4 _v6)))
private abbrev _q4:=(_p (_s (_s _v2 _v9) (_m 2 _v12)))
private abbrev _q5:=(_p (_s (_a (_m 2 _v12) _v9) _v2))
private abbrev _q6:=(_le (_s (_s (_s (_m 8 _v4) (_m 4 _v1)) (_n 34)) (_m 31 _v0)) _v13)
private abbrev _q7:=(_al (_p (_g _v3)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v1))))
private abbrev _q8:=(_al (_p _v7) (_al (_p (_s (_s (_s _v2 _v1) _v4) _v6)) (_al (_p (_s (_a (_s _v4 _v2) _v1) (_m 3 _v6))) (_p (_s _v5 (_m 4 _v6))))))
private abbrev _q9:=(_al (_p (_s (_s (_s _v2 _v1) _v4) _v6)) (_al (_p (_s (_a (_s _v4 _v2) _v1) _v6)) (_bo (_p (_a (_s _v4 _v2) _v1)) (_p (_s (_s _v2 _v1) _v4)))))
private abbrev _q10:=(_al (_p _v7) (_al (_p (_s (_s (_s _v2 _v1) _v4) _v6)) (_p (_s (_a (_s _v4 _v2) _v1) _v6))))
private abbrev _q11:=(_al (_p (_s _v10 (_m 12 _v6))) (_al (_p (_s (_m 4 _v6) _v10)) (_p (_s _v8 _v10))))
private abbrev _q12:=(_al (_p (_s _v10 (_m 8 _v6))) (_al (_p (_s _v7 (_m 6 _v6))) (_al (_p (_a (_a (_s (_s (_m 3 _v6) _v11) (_m 2 _v10)) _v1) _v2)) (_p (_a (_a (_s (_m 6 _v6) (_m 2 _v10)) _v2) _v0)))))
private abbrev _q13:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 1 _v4) (_m 6 _v2)) (_m 7 _v9)) (_m 4 _v10)) (_m 2 _v0)) (_m 14 _v3)) (_m 3 _v7)) (_m 13 _v9)) (_m 2 _v8)) (_m 1 _v5))))
private abbrev _q14:=(_al (_p (_s _v10 (_m 8 _v6))) (_al (_p _v7) (_al (_p (_s (_a (_s (_m 5 _v6) _v4) _v2) _v1)) (_p (_s (_a (_s _v4 _v2) _v1) (_m 9 _v6))))))
private abbrev _q15:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 55 _v2) (_m 55 _v9)) (_m 33 _v10)) (_m 55 _v0)) (_m 55 _v3)) (_m 22 _v7)) (_m 55 _v9)) (_m 17 _v8)) (_m 4 _v5)) (_m 1 _v13))))
section ProofsEdge73row10_51
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux8 : EdgeRate70 :=⟨1,6,-7,-4,2,-14,3,13,2,1⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8A (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=64) (o:0<=fund) (p:8*k-4*w-34-31*i<=fund) : 0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨N,q,Q,s,L,j,n,b,t,G,M,O,H⟩:=l
 obtain ⟨C,V,W,A,u,y,E,B,F,P⟩:=m
 have S:0<=h-64 /\ 0<=64-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - C f;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x):=by clear * - hn;omega
 exact _goL 13 5 [i,w,r,v,k,x,h,D,c,e,g,(0:ℤ),((r-e)/2)] [_q7,_q8,(_p _v10),(_p (_g _v10)),(_al (_p (_s _v2 (_n 2))) (_al (_p (_g _v2)) (_al (_p (_s _v1 (_n 2))) (_p (_g _v1))))),_q9,(_p _v8),_q4,_q5,(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 1 _v4) (_m 6 _v2)) (_m 7 _v9)) (_m 4 _v10)) (_m 2 _v0)) (_m 14 _v3)) (_m 3 _v7)) (_m 13 (_n 0))) (_m 2 _v8)) (_m 1 _v5)))),(_p (_s (_n 1) _v9)),(_p _v5),(_p _v0),(_p (_a _v7 _v6)),_q10,_q0,(_p (_s _v6 (_n 64))),(_p (_s (_n 64) _v6)),(_p (_s (_a _v2 _v0) _v1)),(_al (_p _v1) (_p (_a _v4 _v1))),_q1,(_p _v2),(_p (_a _v4 _v0))] (_C 12 (-1) (_W 0x2120ae1047) (_J 5 (_J 19 (_W 0x8f1e87642c1888b168660d404148953) (_W 0x809974391e87e0505c0aa2088853)) (_J 5 (_J 1 (_W 0x854080490b00003101014929) (_J 1 (_W 0x2115c61) (_J 1 (_J 4 (_J 0 (_W 0x12140015020988490090) (_C 12 0 (_W 0x423b8464) (_W 0x112008e244a0680435014921))) (_J 4 (_J 0 (_W 0x1128428004350120490090) (_Z 0 4)) (_J 4 (_J 0 (_W 0x40a061480202d0120490090) (_Z 24 4)) (_J 0 (_W 0x22427940404350120490090) (_C 12 0 (_W 0x211dc207e0) (_W 0x11213c48940d0086a0240921)))))) (_W 0x628210244a058d408202921)))) (_J 14 (_J 0 (_W 0x5c917a4a0a020a498440429390) (_C 12 0 (_W 0x211fc207e0) (_W 0x112009e240a468043501014b))) (_J 14 (_W 0x4208e5) (_W 0x207e1077)))))) 23 ⟨A,B,C.1,C.2,E,F,G,H.1,H.2,K,L,M,N,O,P,Q,S.1,S.2,V,W,b,j,n⟩ (by decide +kernel)
private theorem uB8B (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (S:0<=fund) (T:8*k-4*w-34-31*i<=fund) : 0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,U,G,V,W,b,H,d,f,K,L,M,j⟩:=C
 obtain ⟨B,N,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0<=h-64 /\ 0<=64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have Q:0<=-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 linarith only[Q,F,L,M,B,N,G,O,P,H,K]
private theorem uB8C (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase270 i v k r e w g a c x D h)
 (S:h=64) (d:0<=fund) (f:8*k-4*w-34-31*i<=fund) : 0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨W,j,L,l,M,O,m,E,b,T,F,n,o⟩:=U
 obtain ⟨P,G,p,Q,A,q,s,t,u,y,z,H,N,Ua,Ub,Uc,Ud,B⟩:=V
 have C:0<=h-64 /\ 0<=64-h:=by clear * - S;omega
 have hg:0<g:=by clear * - P S;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 exact _goL 13 5 [i,w,r,v,k,x,h,D,c,e,g,a] [_q11,_q12,(_p (_s _v6 (_n 64))),(_p (_s (_n 64) _v6)),_q1,(_p _v5),(_p (_s _v9 _v3)),(_p (_a (_s _v4 _v2) _v1)),(_p (_s (_s _v2 _v1) _v4)),_q13,_q0,(_p (_s (_n 1) _v9)),(_p (_a (_a (_s _v7 _v10) _v2) _v0)),(_p _v2),_q2,_q3,(_p _v8),(_p _v0),(_p _v11)] (_J 1 (_J 0 (_W 0x6240874090882902d028085128) (_J 0 (_W 0x52000) (_W 0x40874090882902d02809d02888))) (_J 1 (_J 0 (_W 0x6240874090882902d028085128) (_J 0 (_W 0x94c49312a252072050188e888) (_W 0x438440f0282903302809102888))) (_J 1 (_W 0x1090929294800620018809) (_W 0x62478f4240d0290190280e4011)))) 19 ⟨A,B,C.1,C.2,E,F,G,H.1,H.2,K,L,M,N,O,P,Q,T,W,b⟩ (by decide +kernel)
private theorem uB8D (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase370 i v k r e w g a c x D h)
 (S:h=64) (W:0<=fund) (b:8*k-4*w-34-31*i<=fund) : 0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨d,f,B,C,j,l,m,M,E,N,F,O,n⟩:=U
 obtain ⟨P,G,o,T,p,A,q,s,t,u,y,H,Q,z,Ua⟩:=V
 have K:0<=h-64 /\ 0<=64-h:=by clear * - S;omega
 have hg:0<g:=by clear * - P S;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 exact _goL 15 5 [i,w,r,v,k,x,h,D,c,e,g,a] [_q14,_q0,(_p _v9),(_p _v11),(_p _v5),(_p (_s _v9 _v3)),(_p (_a (_s (_s _v1 (_m 2 _v10)) _v11) _v2)),(_p (_s (_s (_a (_m 2 _v10) _v11) _v2) _v1)),(_p (_s _v6 (_n 64))),(_p (_s (_n 64) _v6)),_q13,_q1,(_p _v8),(_p (_a _v7 _v6)),_q2,(_p (_s (_s (_a (_m 2 _v2) _v0) (_m 4 _v3)) _v1)),_q3] (_J 0 (_W 0x850062444a227488902a11024068640d0) (_J 0 (_W 0x106092140a224688902a1102406864110) (_J 0 (_W 0x12202c0086434849303a0d04c22048030) (_W 0x42327a124a408b46414340100828)))) 17 ⟨A,B,C,E,F,G,H.1,H.2,K.1,K.2,L,M,N,O,P,Q,T⟩ (by decide +kernel)
theorem uB79 (height:h=64) : ux8.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uB8A base cur height pos floor
 .exact uB8B base cur height pos floor
 .exact uB8C base cur height pos floor
 .exact uB8D base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row10_51
section ProofsEdge73row8_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyB : EdgeRate70 :=⟨0,55,-55,-33,55,-55,22,55,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8b (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (d:h=32) (W:0<=fund) (O:8*k-4*w-34-31*i<=fund) : 0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,n,S,o,M,l,m,b,p,G,N,P,T⟩:=f
 obtain ⟨F,U,V,A,q,s,t,C,B,H⟩:=j
 have E:0<=h-32 /\ 0<=32-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - F d;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund):=by clear * - hn;omega
 exact _goL 13 5 [i,w,r,v,k,x,h,D,c,e,g,(0:ℤ),((r-e)/2),fund] [_q7,_q9,_q8,(_p (_s _v6 (_n 32))),(_p (_s (_n 32) _v6)),(_p _v10),(_p (_g _v10)),(_p _v8),_q10,(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 55 _v2) (_m 55 _v9)) (_m 33 _v10)) (_m 55 _v0)) (_m 55 _v3)) (_m 22 _v7)) (_m 55 (_n 0))) (_m 17 _v8)) (_m 4 _v5)) (_m 1 _v13)))),(_p _v0),(_p (_s (_n 1) _v9)),(_p _v5),_q6,(_p (_a _v7 _v6)),_q0,_q4,_q5,(_p (_s (_a _v2 _v0) _v1)),(_al (_p _v1) (_p (_a _v4 _v1))),(_p _v13),_q1,(_p _v2),(_p (_a _v4 _v0))] (_C 12 (-1) (_W 0x4248505f) (_J 19 (_J 1 (_W 0x15e20c01c4c1819148b6211e0bc978db1) (_J 1 (_J 2 (_W 0x1651e851a616c409091cc023c17964190c9) (_J 2 (_W 0x42001) (_J 2 (_J 0 (_W 0x1651e851a626400909014023c1790464db0) (_W 0x8509f6c0c80122d8270e023c1790464eb0)) (_J 0 (_W 0x1651e851a6264029014023c1790424645b0) (_W 0x8509f6c0c806d8270e023c1790424646b0))))) (_J 8 (_J 0 (_W 0x2da3b1db349b6003203c17adb0) (_W 0x5b4776c122907c3436c716c1215c71d420c7ada38)) (_J 8 (_W 0x9021) (_W 0x421c83))))) (_J 1 (_W 0x2936cdd81900245b0a6011e0bc978db1) (_J 1 (_J 2 (_W 0x1651e851a616c409091cc023c17964190c9) (_J 2 (_W 0x42001) (_J 2 (_J 0 (_W 0x1651e851a626400909014023c1790464db0) (_W 0x8509f6c0c80122d8270e023c1790464eb0)) (_J 0 (_W 0x1651e851a6264029014023c1790424645b0) (_W 0x8509f6c0c806d8270e023c1790424646b0))))) (_J 8 (_J 0 (_W 0x2da3b1db349b6003203c17adb0) (_W 0x24b64916c1b47003203c17adb0)) (_J 8 (_W 0x9021) (_W 0x421c83))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P,S,T.1,T.2,U,V,W,b,l,m⟩ (by decide +kernel)
private theorem uB8c (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (S:0<=fund) (F:8*k-4*w-34-31*i<=fund) : 0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨G,T,H,U,V,W,b,K,d,L,M,N,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0<=h-32 /\ 0<=32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have Q:0<=-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 linarith only[Q,F,G,M,N,B,H,O,P,K,L]
private theorem uB8d (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (V:h=32) (M:0<=fund) (G:8*k-4*w-34-31*i<=fund) : 0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨f,m,H,n,Q,S,o,K,j,W,C,p,P⟩:=b
 obtain ⟨T,N,q,U,A,s,t,u,y,z,Ua,l,L,Ub,Uc,Ud,Ue,B⟩:=d
 have E:0<=h-32 /\ 0<=32-h:=by clear * - V;omega
 have hg:0<g:=by clear * - T V;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 exact _goL 22 5 [i,w,r,v,k,x,h,D,c,e,g,a,((r-e)/2),fund] [_q11,_q12,(_p _v5),(_p (_s _v6 (_n 32))),(_p (_s (_n 32) _v6)),_q15,_q6,_q0,_q1,(_p (_a (_a (_s _v7 _v10) _v2) _v0)),(_p _v13),(_p (_s _v9 _v3)),_q4,_q5,(_p (_s (_n 1) _v9)),(_p _v2),_q2,_q3,(_p _v8),(_p _v0),(_p _v11),(_p (_a (_s _v4 _v2) _v1)),(_p (_s (_s _v2 _v1) _v4))] (_C 12 (-1) (_W 0x210fc0006f) (_J 1 (_J 0 (_W 0x1f352e9f5171e68b0f3458485112c6d8e0684b16c318f58e3ac722c258) (_J 0 (_W 0x52400) (_W 0xaf04e49c4c8240100066824440f0))) (_J 1 (_J 0 (_W 0x1f352e9f5171e68b0f3458485112c6d8e0684b16c318f58e3ac722c258) (_J 0 (_W 0x2da3bb623d2d85b020920c80d0) (_W 0x1760cc9988d04848005a824440f0))) (_J 1 (_W 0x3e6a5916d03c89cb1e483d0faaa3819593c56f1604f90f1a0381262c9fb01e126cb02da079) (_W 0x4fa8b39585d485112c6d8e24f0b16c318a88963ac70f3459))))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K,L,M,N,P.1,P.2,Q,S,T,U,W,f,j,l.1,l.2⟩ (by decide +kernel)
private theorem uB8e (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase370 i v k r e w g a c x D h)
 (U:h=32) (G:0<=fund) (O:8*k-4*w-34-31*i<=fund) : 0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,j,W,P,l,m,n,H,K,L,B,M,o⟩:=d
 obtain ⟨N,p,q,b,s,A,t,u,y,z,Ua,C,Q,S,E⟩:=f
 have T:0<=h-32 /\ 0<=32-h:=by clear * - U;omega
 have hg:0<g:=by clear * - N U;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 exact _goL 25 5 [i,w,r,v,k,x,h,D,c,e,g,a,(0:ℤ),fund] [_q14,(_p _v5),(_p (_a (_s (_s _v1 (_m 2 _v10)) _v11) _v2)),(_p (_s (_s (_a (_m 2 _v10) _v11) _v2) _v1)),(_al (_p (_g _v3)) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11)))),_q15,(_p _v13),_q1,(_p _v11),(_p _v8),(_p (_a _v7 _v6)),_q2,_q6,(_p _v9),(_p (_s (_s (_a (_m 2 _v2) _v0) (_m 4 _v3)) _v1)),(_p (_s (_a (_a (_s (_a (_m 4 _v10) (_m 4 _v2)) (_m 2 _v9)) (_m 5 _v0)) (_n 2)) (_m 5 _v1))),(_p (_s _v6 (_n 32))),(_p (_s (_n 32) _v6)),(_p _v0),_q0,_q3] (_J 0 (_W 0x5b4acf63c78e98101c3c22b21e080e4f0972598d473ccafa9e04b9cf03625866b2d4afa9e066bcf1096e78) (_J 0 (_W 0x578bcf020387845643c101c9e12e4b02f16796d2b3c4afa9e04b9cf03625866b2d4afa9e066bcf11a8e78) (_J 0 (_J 4 (_W 0x2659781901e0bc0180000c57824190) (_W 0x20c17b2f03203c418000bc57824190)) (_W 0x16614c9b4706c2e8490696d1c5106e1d35370e0a83d0)))) 21 ⟨A,B,C.1,C.2,E,F,G,H,K,L,M,N,O,P,Q,S,T.1,T.2,V,W,b⟩ (by decide +kernel)
theorem uB8a (height:h=32) : uyB.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact uB8b base cur height pos floor
 .exact uB8c base cur height pos floor
 .exact uB8d base cur height pos floor
 .exact uB8e base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row8_94
