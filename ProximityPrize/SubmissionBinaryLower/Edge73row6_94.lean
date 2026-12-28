import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsEdge73row6_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvn : EdgeRate70 :=⟨0,45,-45,-27,39,-55,18,38,14,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8W (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=16) (W:0≤fund) (S:8*k-4*w-34-31*i≤fund) : 0≤uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,N,p,M,m,n,f,q,H,O,U,F⟩:=j
 obtain ⟨G,V,b,P,s,t,u,B,A,C⟩:=l
 have E:0≤h-16 ∧ 0≤16-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - G d;omega
 suffices answer:0≤45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,F,M,m]
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·linarith only[K,W,O,U,G,b,N,A,E,M,n,f,H]
   ·obtain B|B|B|B:=B
    ·linarith only[K,S,Q,L,O,F,G,V,N,B,A,E,M,H]
    ·linarith only[B,A,E]
    ·linarith only[K,S,Q,L,O,U,F,G,V,N,B,E,M,H]
    ·linarith only[K,S,Q,L,U,F,G,V,N,B,A,E,M,H]
   ·obtain C|C|C:=C
    ·obtain P|P:=P
     ·linarith only[K,Q,W,L,O,F,G,P,C,H]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,F,P,M]
      ·linarith only[K,T,W,L,O,F,G,N,C,H]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[K,S,L,O,U,G,b,N,A,E,M,f,H]
   ·obtain B|B|B|B:=B
    ·linarith only[K,S,Q,L,O,F,G,V,N,B,A,E,M,H]
    ·linarith only[B,A,E]
    ·linarith only[K,S,Q,L,O,U,F,G,V,N,B,E,M,H]
    ·linarith only[K,S,Q,L,U,F,G,V,N,B,A,E,M,H]
   ·obtain C|C|C:=C
    ·obtain P|P:=P
     ·linarith only[K,Q,W,L,O,F,G,P,C,H]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,F,P,M]
      ·linarith only[K,T,W,L,O,F,G,N,C,H]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uB8X (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-16 ∧ 0≤16-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uB8Y (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (b:h=16) (H:0≤fund) (O:8*k-4*w-34-31*i≤fund) : 0≤uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨P,n,L,o,C,Q,p,S,l,d,E,q,T⟩:=f
 obtain ⟨W,U,s,V,A,t,u,y,z,Ua,Ub,m,K,Uc,M,Ud,Ue,B⟩:=j
 have G:0≤h-16 ∧ 0≤16-h:=by clear * - b;omega
 have hg:0<g:=by clear * - W b;omega
 suffices answer:0≤45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear * - hn;omega
 obtain N|N:=lt_or_ge ((r-e)/2) 0
 ·linarith only[N,T,C,Q]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[F,N,H,P,E,T,U,V,A,K,G,C]
   ·linarith only[A,B,G]
   ·linarith only[F,O,E,U,A,L,K,B,G,C,Q,S]
  ·obtain A|A|A:=A
   ·linarith only[F,N,H,P,E,T,U,V,A,K,G,C]
   ·obtain M|M:=M
    ·linarith only[F,N,H,P,E,T,V,A,M,B,Q]
    ·linarith only[F,H,P,E,V,A,L,M,B,C]
   ·linarith only[F,O,E,U,A,L,K,B,G,C,Q,S]
  ·linarith only[F,O,H,E,W,L,m,K,B,G,C,S,l,d]
  ·linarith only[F,O,H,E,W,L,K,B,G,C,S,d]
private theorem uB8Z (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (f:h=16) (H:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨S,n,T,o,O,q,s,C,E,P,F,K,j⟩:=l
 obtain ⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0≤h-16 ∧ 0≤16-h:=by clear * - f;omega
 have hg:0<g:=by clear * - L f;omega
 suffices answer:0≤45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,Q,H,F,K,U,A,B,V,W,N,O,C,E]
 ·linarith only[G,Q,H,F,L,A,B,V,W,N,O,C,E,P]
 ·obtain b|b:=lt_or_ge e 1
  ·linarith only[G,b,H,S,F,K,L,p,A,B,C,E,P]
  ·obtain d|d:=lt_or_ge ((r-e)/2) 22
   ·linarith only[d,n,j,L,A,T,B,N,O,C,E]
   ·obtain M|M:=M
    ·linarith only[G,b,d,H,S,F,K,j,U,A,B,M,N,C,E]
    ·linarith only[G,H,S,F,K,L,A,T,B,M,O,C,P]
 ·linarith only[G,Q,F,K,U,A,T,B,V,W,N,o,E,P]
theorem uAuE (height:h=16) : uvn.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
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
def utb : EdgeRate70 :=⟨3,16,-19,-11,25,-38,8,7,5,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8S (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (f:h=16) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund) : 0≤utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨O,q,P,s,G,m,n,V,t,H,N,S,C⟩:=j
 obtain ⟨E,W,T,B,u,y,z,F,A,K⟩:=l
 have L:0≤h-16 ∧ 0≤16-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - E f;omega
 suffices answer:0≤3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have M:0≤-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,C,G,m]
 ·obtain A|A|A:=A
  ·obtain T|T:=T
   ·linarith only[M,N,S,E,T,P,A,L,G,n,V,H]
   ·linarith only[M,O,N,S,E,T,P,A,L,G,V,H]
  ·obtain F|F|F|F:=F
   ·linarith only[M,Q,O,N,C,E,W,P,F,A,L,G,H]
   ·linarith only[F,A,L]
   ·obtain B|B:=B
    ·linarith only[M,Q,O,N,S,C,E,W,B,F,L,G,H]
    ·obtain b|b:=lt_or_ge ((r-e)/2) 1
     ·linarith only[b,C,B,G]
     ·linarith only[M,b,O,N,S,C,E,B,P,F,L,H]
   ·linarith only[M,Q,O,S,C,E,W,P,F,A,L,G,H]
  ·obtain K|K|K:=K
   ·obtain U|U:=lt_or_ge w 1
    ·obtain B|B:=B
     ·linarith only[M,Q,U,O,N,C,E,B,A,K,H]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,C,B,G]
      ·linarith only[M,U,d,O,N,C,E,P,A,K,H]
    ·linarith only[M,Q,U,N,C,E,P,A,K,G,V,H]
   ·linarith only[A,K,L]
   ·linarith only[A,K,L]
private theorem uB8T (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (S:0≤fund) (T:8*k-4*w-34-31*i≤fund) : 0≤utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,U,G,V,H,W,K,b,d,L,M,N,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0≤h-16 ∧ 0≤16-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have Q:0≤-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear * - hn;omega
 linarith only[Q,F,M,N,B,G,O,P,H,K,L]
private theorem uB8U (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (b:h=16) (l:0≤fund) (m:8*k-4*w-34-31*i≤fund) : 0≤utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨E,n,N,o,L,W,p,F,d,U,G,q,V⟩:=f
 obtain ⟨P,Q,s,S,B,t,u,y,z,Ua,Ub,H,O,M,Uc,Ud,Ue,A⟩:=j
 have C:0≤h-16 ∧ 0≤16-h:=by clear * - b;omega
 have hg:0<g:=by clear * - P b;omega
 suffices answer:0≤3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,V,L,W]
 ·obtain M|M:=M
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·linarith only[K,T,E,G,V,Q,S,B,N,H,M,C,F]
    ·linarith only[B,A,C]
    ·linarith only[K,E,G,Q,B,H,O,A,C,L,W,F]
   ·obtain B|B|B:=B
    ·linarith only[K,T,E,G,V,Q,S,B,N,H,M,C,F]
    ·linarith only[K,T,E,G,V,Q,S,B,H,A,C,L,F]
    ·linarith only[K,E,G,Q,B,H,O,A,C,L,W,F]
   ·linarith only[K,E,G,P,N,H,M,A,C,L,F,d,U]
   ·linarith only[K,E,G,P,N,H,M,A,C,L,F,U]
  ·obtain A|A|A|A:=A
   ·linarith only[K,E,G,S,N,H,O,M,A,C,L,F]
   ·linarith only[K,E,G,S,N,H,O,M,A,C,L,F]
   ·linarith only[K,E,G,P,N,H,O,A,C,L,F,d,U]
   ·linarith only[K,E,G,P,N,H,O,A,C,L,F,U]
private theorem uB8V (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase370 i v k r e w g a c x D h)
 (f:h=16) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund) : 0≤utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨K,q,L,s,C,t,u,O,T,P,E,M,j⟩:=m
 obtain ⟨Q,l,U,S,y,A,z,Ua,Ub,Uc,N,B,V,Ud,F⟩:=n
 have G:0≤h-16 ∧ 0≤16-h:=by clear * - f;omega
 have hg:0<g:=by clear * - Q f;omega
 suffices answer:0≤3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,K,E,M,S,A,L,B,V,G,C,O,T]
 ·linarith only[H,K,E,Q,l,A,B,V,G,C,O,T,P]
 ·obtain W|W:=lt_or_ge r 45
  ·linarith only[H,W,E,M,Q,A,L,B,G,C,O,T,P]
  ·obtain F|F:=F
   ·linarith only[H,W,K,E,M,S,A,B,F,G,C,O,T]
   ·obtain b|b:=lt_or_ge k 43
    ·linarith only[H,b,E,M,Q,A,L,B,F,G,C,O,P]
    ·obtain N|N|N|N:=N
     ·linarith only[H,K,E,M,S,A,L,N,B,F,G,C,O]
     ·linarith only[H,W,K,E,L,N,B,V,F,C,O,P]
     ·linarith only[H,b,K,E,M,Q,L,N,B,F,G,C,P]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 23
      ·linarith only[b,d,j,Q,A,B,F,G,C]
      ·obtain U|U:=U
       ·linarith only[H,K,E,M,U,S,A,L,B,F,G,C,O]
       ·linarith only[H,d,K,E,M,j,l,U,S,L,N,B,F,G]
 ·linarith only[H,K,E,M,S,A,L,B,V,G,C,T,P]
theorem uAdw (height:h=16) : utb.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8S base cur height pos floor
 ·exact uB8T base cur height pos floor
 ·exact uB8U base cur height pos floor
 ·exact uB8V base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_40
