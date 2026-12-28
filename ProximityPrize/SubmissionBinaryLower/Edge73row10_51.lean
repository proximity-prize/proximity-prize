import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsEdge73row10_51
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux8 : EdgeRate70 :=⟨1,6,-7,-4,2,-14,3,13,2,1⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8A (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=64) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund) : 0≤ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨N,q,Q,s,L,j,n,b,t,G,M,O,H⟩:=l
 obtain ⟨C,V,W,A,u,y,E,B,F,P⟩:=m
 have S:0≤h-64 ∧ 0≤64-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - C f;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,H,L,j]
 ·obtain F|F|F:=F
  ·obtain W|W:=W
   ·linarith only[K,M,O,C,W,Q,F,S,L,n,b,G]
   ·linarith only[K,N,M,O,C,W,Q,F,S,L,b,G]
  ·obtain B|B|B|B:=B
   ·linarith only[K,T,N,M,H,C,V,Q,B,F,S,L,G]
   ·linarith only[B,F,S]
   ·obtain E|E|E|E:=E
    ·obtain A|A:=A
     ·linarith only[K,N,M,O,C,V,A,E,B,L,G]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,H,E,L]
      ·linarith only[K,U,N,M,O,H,C,A,Q,B,G]
    ·obtain A|A:=A
     ·linarith only[K,T,N,M,O,H,C,V,A,E,B,G]
     ·linarith only[A,E]
    ·obtain A|A:=A
     ·linarith only[K,T,M,O,H,C,V,A,E,B,L,G]
     ·linarith only[A,E]
    ·obtain A|A:=A
     ·linarith only[K,T,N,M,O,H,C,A,E,B,G]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,H,A,L]
      ·linarith only[K,U,N,M,O,H,C,E,Q,B,G]
   ·linarith only[K,N,O,C,V,Q,B,F,S,L,j,G]
  ·obtain P|P|P:=P
   ·obtain A|A:=A
    ·linarith only[K,T,N,M,H,C,A,F,P,L,b,G]
    ·obtain d|d:=lt_or_ge ((r-e)/2) 1
     ·linarith only[d,H,A,L]
     ·linarith only[K,d,N,M,H,C,A,Q,F,P,G]
   ·linarith only[F,P,S]
   ·linarith only[F,P,S]
private theorem uB8B (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (S:0≤fund) (T:8*k-4*w-34-31*i≤fund) : 0≤ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,U,G,V,W,b,H,d,f,K,L,M,j⟩:=C
 obtain ⟨B,N,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0≤h-64 ∧ 0≤64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have Q:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 linarith only[Q,F,L,M,B,N,G,O,P,H,K]
private theorem uB8C (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase270 i v k r e w g a c x D h)
 (S:h=64) (d:0≤fund) (f:8*k-4*w-34-31*i≤fund) : 0≤ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨W,j,L,l,M,O,m,E,b,T,F,n,o⟩:=U
 obtain ⟨P,G,p,Q,A,q,s,t,u,y,z,H,N,Ua,Ub,Uc,Ud,B⟩:=V
 have C:0≤h-64 ∧ 0≤64-h:=by clear * - S;omega
 have hg:0<g:=by clear * - P S;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 obtain B|B|B|B:=B
 ·obtain A|A|A:=A
  ·linarith only[K,F,G,Q,A,L,H,N,C,M,O,E]
  ·linarith only[A,B,C]
  ·linarith only[K,F,G,A,L,H,N,B,C,M,O,E]
 ·obtain A|A|A:=A
  ·linarith only[K,F,G,Q,A,L,H,N,C,M,O,E]
  ·linarith only[K,W,F,G,Q,A,H,B,C,M,O,E]
  ·linarith only[K,F,G,A,L,H,N,B,C,M,O,E]
 ·linarith only[K,F,P,G,L,H,N,B,C,E,b,T]
 ·linarith only[K,F,P,G,L,H,N,B,C,M,E,T]
private theorem uB8D (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase370 i v k r e w g a c x D h)
 (S:h=64) (W:0≤fund) (b:8*k-4*w-34-31*i≤fund) : 0≤ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨d,f,B,C,j,l,m,M,E,N,F,O,n⟩:=U
 obtain ⟨P,G,o,T,p,A,q,s,t,u,y,H,Q,z,Ua⟩:=V
 have K:0≤h-64 ∧ 0≤64-h:=by clear * - S;omega
 have hg:0<g:=by clear * - P S;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[L,F,O,G,T,A,B,H,Q,K,C,M,E]
 ·linarith only[L,F,P,G,A,B,H,Q,K,C,M,E,N]
 ·linarith only[L,F,O,P,G,A,B,H,K,C,M,E,N]
 ·linarith only[L,F,O,G,T,A,B,H,Q,K,C,E,N]
theorem uB79 (height:h=64) : ux8.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8A base cur height pos floor
 ·exact uB8B base cur height pos floor
 ·exact uB8C base cur height pos floor
 ·exact uB8D base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row10_51

section ProofsEdge73row8_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyB : EdgeRate70 :=⟨0,55,-55,-33,55,-55,22,55,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8b (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (d:h=32) (W:0≤fund) (O:8*k-4*w-34-31*i≤fund) : 0≤uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,n,S,o,M,l,m,b,p,G,N,P,T⟩:=f
 obtain ⟨F,U,V,A,q,s,t,C,B,H⟩:=j
 have E:0≤h-32 ∧ 0≤32-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - F d;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,T,M,l]
 ·obtain V|V:=V
  ·obtain B|B|B:=B
   ·linarith only[K,W,N,P,F,V,S,B,E,M,m,b,G]
   ·obtain C|C|C|C:=C
    ·linarith only[K,O,Q,L,N,T,F,U,S,C,B,E,M,G]
    ·linarith only[C,B,E]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,N,P,T,F,U,A,C,E,M,G]
     ·linarith only[K,O,L,N,P,F,A,S,C,E,M,G]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,P,T,F,U,A,C,B,E,M,G]
     ·linarith only[K,O,L,P,F,A,S,C,B,E,M,G]
   ·obtain H|H|H:=H
    ·obtain A|A:=A
     ·linarith only[K,Q,W,L,N,T,F,A,H,G]
     ·linarith only[K,W,L,N,F,V,A,B,H,M,b,G]
    ·linarith only[B,H,E]
    ·linarith only[B,H,E]
  ·obtain B|B|B:=B
   ·linarith only[K,O,L,N,P,F,V,S,B,E,M,b,G]
   ·obtain C|C|C|C:=C
    ·linarith only[K,O,Q,L,N,T,F,U,S,C,B,E,M,G]
    ·linarith only[C,B,E]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,N,P,T,F,U,A,C,E,M,G]
     ·linarith only[K,O,L,N,P,F,A,S,C,E,M,G]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,P,T,F,U,A,C,B,E,M,G]
     ·linarith only[K,O,L,P,F,A,S,C,B,E,M,G]
   ·obtain H|H|H:=H
    ·obtain A|A:=A
     ·linarith only[K,Q,W,L,N,T,F,A,H,G]
     ·linarith only[K,W,L,N,F,A,S,H,M,G]
    ·linarith only[B,H,E]
    ·linarith only[B,H,E]
private theorem uB8c (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (S:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨G,T,H,U,V,W,b,K,d,L,M,N,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0≤h-32 ∧ 0≤32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have Q:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 linarith only[Q,F,G,M,N,B,H,O,P,K,L]
private theorem uB8d (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (V:h=32) (M:0≤fund) (G:8*k-4*w-34-31*i≤fund) : 0≤uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨f,m,H,n,Q,S,o,K,j,W,C,p,P⟩:=b
 obtain ⟨T,N,q,U,A,s,t,u,y,z,Ua,l,L,Ub,Uc,Ud,Ue,B⟩:=d
 have E:0≤h-32 ∧ 0≤32-h:=by clear * - V;omega
 have hg:0<g:=by clear * - T V;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain O|O:=lt_or_ge ((r-e)/2) 0
 ·linarith only[O,P,Q,S]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[F,G,O,M,C,P,N,U,A,H,L,E,K]
   ·linarith only[A,B,E]
   ·linarith only[F,G,C,N,A,H,L,B,E,Q,S,K]
  ·obtain A|A|A:=A
   ·linarith only[F,G,O,M,C,P,N,U,A,H,L,E,K]
   ·linarith only[F,O,M,f,C,P,N,U,A,B]
   ·linarith only[F,G,C,N,A,H,L,B,E,Q,S,K]
  ·linarith only[F,G,M,C,T,H,l,L,B,E,K,j,W]
  ·linarith only[F,G,M,C,T,H,L,B,E,K,W]
private theorem uB8e (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase370 i v k r e w g a c x D h)
 (U:h=32) (G:0≤fund) (O:8*k-4*w-34-31*i≤fund) : 0≤uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,j,W,P,l,m,n,H,K,L,B,M,o⟩:=d
 obtain ⟨N,p,q,b,s,A,t,u,y,z,Ua,C,Q,S,E⟩:=f
 have T:0≤h-32 ∧ 0≤32-h:=by clear * - U;omega
 have hg:0<g:=by clear * - N U;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[F,O,G,B,M,b,A,C,Q,S,T,P,H,K]
 ·linarith only[F,O,G,B,N,A,C,Q,S,T,P,H,K,L]
 ·obtain E|E:=E
  ·linarith only[F,G,V,B,M,N,A,C,E,H,K,L]
  ·linarith only[F,G,V,B,M,N,A,W,C,E,H,L]
 ·linarith only[F,O,B,M,b,A,W,C,Q,S,T,P,K,L]
theorem uB8a (height:h=32) : uyB.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8b base cur height pos floor
 ·exact uB8c base cur height pos floor
 ·exact uB8d base cur height pos floor
 ·exact uB8e base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row8_94
