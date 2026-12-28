import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsTEdgeCost3x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDM0 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase070 i v k r e w g a c x D h)
 (b:h=16) : 0≤uyL.value i v k r e g c x D:=by
 obtain ⟨K,d,M,E,f,P,S,U,j,F,L,N,l⟩:=V
 obtain ⟨G,T,O,A,m,n,o,C,p,B⟩:=W
 have Q:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 obtain B|B|B:=B
 ·obtain A|A:=A
  ·linarith only[H,K,L,G,A,B,E,P,S,F]
  ·linarith only[H,K,L,G,A,M,B,E,S,F]
 ·obtain O|O:=O
  ·linarith only[H,L,N,G,O,M,B,Q,E,S,U,F]
  ·linarith only[H,K,L,N,G,O,M,B,Q,E,U,F]
 ·obtain C|C|C|C:=C
  ·linarith only[H,K,L,G,T,M,C,B,Q,E,P,F]
  ·linarith only[C,B,Q]
  ·obtain A|A:=A
   ·linarith only[H,K,L,N,G,T,A,C,E,P,F]
   ·linarith only[H,K,L,N,G,A,M,C,E,F]
  ·obtain A|A:=A
   ·linarith only[H,K,N,G,T,A,C,B,E,P,F]
   ·linarith only[H,K,N,G,A,M,C,B,E,F]
private theorem uDM1 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0≤uyL.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDM2 (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (j:h=16) : 0≤uyL.value i v k r e g c x D:=by
 obtain ⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain ⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 obtain O|O:=O
 ·obtain A|A|A|A:=A
  ·obtain B|B|B:=B
   ·linarith only[L,C,F,G,Q,B,M,H,N,K,P,E]
   ·linarith only[B,A,K]
   ·linarith only[L,C,F,G,B,M,H,N,A,K,P,E]
  ·obtain U|U:=lt_or_ge ((r-e)/2) 0
   ·linarith only[U,V,f,P]
   ·obtain B|B|B:=B
    ·linarith only[L,U,C,F,V,G,Q,B,M,H,N,K,E]
    ·linarith only[L,U,C,F,V,G,Q,B,H,A,P,E]
    ·linarith only[L,C,F,G,B,M,H,N,A,K,P,E]
  ·linarith only[L,C,F,T,G,M,H,O,A,K,E,W,S]
  ·linarith only[L,C,F,T,G,M,H,O,A,K,E,S]
 ·obtain A|A|A|A:=A
  ·linarith only[L,C,F,G,Q,M,H,N,O,A,K,E]
  ·linarith only[L,C,F,G,Q,M,H,N,O,A,K,E]
  ·linarith only[L,C,F,T,G,M,H,N,A,K,E,W,S]
  ·linarith only[L,C,F,T,G,M,H,N,A,K,E,S]
private theorem uDM3 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=16) : 0≤uyL.value i v k r e g c x D:=by
 obtain ⟨E,m,n,T,p,q,s,F,M,O,B,K,f⟩:=j
 obtain ⟨U,P,Q,S,t,A,u,y,z,Ua,G,L,V,b,N⟩:=l
 have H:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[C,E,B,K,S,A,L,V,b,H,T,F,M]
 ·linarith only[C,E,B,U,A,L,V,b,H,T,F,M,O]
 ·obtain N|N:=N
  ·obtain W|W:=lt_or_ge r 45
   ·linarith only[C,W,m,B,K,U,A,L,H,T,F,M,O]
   ·obtain G|G|G|G:=G
    ·linarith only[C,E,B,K,P,S,A,G,L,N,H,F,M]
    ·linarith only[C,W,E,B,U,P,A,G,L,V,F,M,O]
    ·linarith only[C,E,B,K,U,P,G,L,N,H,F,M,O]
    ·obtain Q|Q:=Q
     ·linarith only[C,E,B,K,P,Q,S,A,L,N,H,F,M]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 23
      ·linarith only[C,W,d,E,B,K,f,Q,S,G,N,H,F]
      ·linarith only[C,d,E,B,K,f,P,Q,S,G,H,T,F]
  ·linarith only[C,E,B,K,U,P,A,n,L,N,H,F,O]
 ·linarith only[C,E,B,K,S,A,L,V,b,H,T,M,O]
theorem uB9T (height:h=16) : uyL.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDM0 base cur height
 ·exact uDM1 base cur height
 ·exact uDM2 base cur height
 ·exact uDM3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost3x70

section ProofsTEdgeCost0x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMQ (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase070 i v k r e w g a c x D h)
 (f:h=4) : 0≤uyC.value i v k r e g c x D:=by
 obtain ⟨K,j,N,l,O,Q,W,U,m,E,L,S,T⟩:=b
 obtain ⟨F,V,G,A,n,o,p,C,q,B⟩:=d
 have M:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,T,O,Q]
 ·obtain B|B|B:=B
  ·obtain A|A:=A
   ·linarith only[H,P,K,L,T,F,A,B,Q,W,E]
   ·obtain G|G:=G
    ·linarith only[H,K,L,F,G,A,N,B,O,U,E]
    ·linarith only[H,K,L,F,G,A,N,B,O,U,E]
  ·obtain G|G:=G
   ·linarith only[H,L,S,F,G,N,B,M,O,W,U,E]
   ·linarith only[H,K,L,S,F,G,N,B,M,O,U,E]
  ·obtain C|C|C|C:=C
   ·obtain A|A:=A
    ·linarith only[H,P,K,L,T,F,V,A,C,B,M,Q,E]
    ·linarith only[H,K,L,F,A,N,C,B,M,O,E]
   ·linarith only[C,B,M]
   ·obtain A|A:=A
    ·linarith only[H,P,K,L,S,T,F,V,A,C,M,Q,E]
    ·linarith only[H,K,L,S,F,A,N,C,M,O,E]
   ·linarith only[H,P,K,S,T,F,V,N,C,B,M,Q,E]
private theorem uDMR (M:EdgeCore70 i v k r e w g a c x D h) (N:EdgeCase170 i v k r e w g a c x D h)
 (U:h=4) : 0≤uyC.value i v k r e g c x D:=by
 obtain ⟨B,V,O,W,C,b,P,Q,d,E,F,G,f⟩:=M
 obtain ⟨H,S,j,l,m,n,o,p,q,s,t,T,A,u,y,z⟩:=N
 have K:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain A|A:=A
 ·linarith only[L,B,F,G,H,S,T,A,K,C,Q,E]
 ·linarith only[L,B,F,G,H,O,A,K,C,P,E]
private theorem uDMS (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (q:h=4) : 0≤uyC.value i v k r e g c x D:=by
 obtain ⟨H,s,O,t,K,l,u,C,m,d,E,y,P⟩:=n
 obtain ⟨b,U,B,M,Q,z,Ua,Ub,Uc,Ud,Ue,F,S,N,T,p,V,A⟩:=o
 have L:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·linarith only[W,P,K,l]
 ·obtain N|N:=N
  ·obtain A|A|A|A:=A
   ·obtain Q|Q|Q:=Q
    ·linarith only[G,W,H,E,P,U,M,Q,F,S,L,K,C]
    ·linarith only[Q,A,L]
    ·linarith only[G,W,H,E,P,U,Q,F,S,A,L,K,C]
   ·obtain T|T:=T
    ·obtain B|B:=B
     ·linarith only[G,W,H,E,P,B,M,F,S,N,T,C]
     ·linarith only[G,W,H,E,P,B,M,F,T,A,l,C]
    ·obtain B|B:=B
     ·linarith only[G,H,E,B,M,O,F,N,T,K,C]
     ·linarith only[G,H,E,B,M,O,F,T,A,K,C]
   ·linarith only[G,H,E,b,O,F,N,A,L,K,C,m,d]
   ·linarith only[G,H,E,b,O,F,N,A,L,K,C,d]
  ·obtain A|A|A|A:=A
   ·linarith only[G,H,E,U,M,F,S,N,A,L,K,C]
   ·obtain B|B:=B
    ·linarith only[G,H,E,U,B,M,F,S,N,L,K,C]
    ·linarith only[G,H,E,U,B,M,F,N,A,L,K,C]
   ·linarith only[G,H,E,b,O,F,S,A,L,K,C,m,d]
   ·obtain f|f:=lt_or_ge i 1
    ·obtain V|V:=V
     ·linarith only[G,H,E,M,O,F,p,V,A,L,K,C]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 4
      ·linarith only[f,j,P,b,A,L,K]
      ·obtain B|B:=B
       ·linarith only[G,H,E,B,M,O,F,V,A,L,K,C]
       ·linarith only[G,j,H,E,P,U,B,M,O,F,V,L,C]
    ·linarith only[G,f,E,b,O,F,S,A,L,K,C,d]
private theorem uDMT (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (p:h=4) : 0≤uyC.value i v k r e g c x D:=by
 obtain ⟨M,l,Q,q,G,s,t,B,C,S,H,N,m⟩:=n
 obtain ⟨T,W,P,O,u,A,y,z,Ua,Ub,K,E,U,b,Uc⟩:=o
 have F:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[L,M,H,N,O,A,E,U,b,F,G,B,C]
 ·linarith only[L,M,H,T,A,E,U,b,F,G,B,C,S]
 ·obtain d|d:=lt_or_ge r 11
  ·linarith only[d,l,T,A,Q,E,F,B,C]
  ·obtain f|f:=lt_or_ge i 1
   ·obtain V|V:=lt_or_ge r 12
    ·linarith only[f,V,l,T,A,E,F,B,C]
    ·obtain K|K|K|K:=K
     ·linarith only[L,M,H,N,W,O,A,K,E,F,G,B,C]
     ·linarith only[L,V,M,H,K,E,U,G,B,C,S]
     ·linarith only[L,M,H,N,T,W,K,E,F,G,B,C,S]
     ·obtain P|P:=P
      ·linarith only[L,M,H,N,P,O,A,Q,E,F,G,B,C]
      ·obtain j|j:=lt_or_ge ((r-e)/2) 6
       ·linarith only[V,j,m,G]
       ·linarith only[L,j,M,H,N,m,W,P,O,Q,K,F,B]
   ·linarith only[L,d,f,H,N,O,Q,E,F,G,B,C]
 ·linarith only[L,M,H,N,O,A,E,U,b,F,G,C,S]
theorem uB9K (height:h=4) : uyC.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMQ base cur height
 ·exact uDMR base cur height
 ·exact uDMS base cur height
 ·exact uDMT base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost0x70

section ProofsMoreEdge72row1_72315
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxo : EdgeRate70 :=⟨30,185,-194,-132,270,-259,88,250,66,15⟩
private theorem uDOz (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=8) : 0≤uxo.value i v k r e g c x D:=by
 obtain ⟨M,o,P,p,C,f,m,V,q,G,N,Q,E⟩:=j
 obtain ⟨H,b,U,A,s,t,u,K,B,O⟩:=l
 have F:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*0+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*0+66*c+15*x):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,E,C,f]
 ·obtain B|B|B:=B
  ·obtain U|U:=U
   ·linarith only[L,N,Q,H,U,P,B,F,C,m,V,G]
   ·linarith only[L,M,N,Q,H,U,P,B,F,C,V,G]
  ·obtain W|W:=lt_or_ge k 24
   ·obtain K|K|K|K:=K
    ·obtain A|A:=A
     ·linarith only[L,S,M,N,E,H,b,A,K,B,F,C,G]
     ·linarith only[L,M,N,H,A,P,K,B,F,C,G]
    ·linarith only[K,B,F]
    ·linarith only[L,S,W,N,Q,E,H,b,P,K,F,C,G]
    ·obtain A|A:=A
     ·linarith only[L,S,M,Q,E,H,b,A,K,B,F,C,G]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,E,A,C]
      ·linarith only[L,d,M,Q,E,H,A,P,K,B,F,G]
   ·obtain A|A:=A
    ·linarith only[L,S,W,M,N,Q,E,H,A,F,C,G]
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·linarith only[T,E,A,C]
     ·linarith only[L,W,T,M,N,Q,E,H,P,F,C,G]
  ·obtain O|O|O:=O
   ·obtain A|A:=A
    ·linarith only[L,S,M,N,E,H,A,B,O,f,V,G]
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·linarith only[T,E,A,C]
     ·linarith only[L,T,M,N,E,H,A,P,B,O,V,G]
   ·linarith only[B,O,F]
   ·linarith only[B,O,F]
private theorem uDO0 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8) : 0≤uxo.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDO1 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (q:h=8) : 0≤uxo.value i v k r e g c x D:=by
 obtain ⟨K,n,M,o,p,d,s,L,j,S,C,t,T⟩:=l
 obtain ⟨U,G,u,P,A,y,z,Ua,Ub,Uc,Ud,E,N,O,V,Ue,Uf,B⟩:=m
 have H:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 obtain W|W:=lt_or_ge w 9
 ·obtain O|O:=O
  ·obtain B|B|B|B:=B
   ·obtain A|A|A:=A
    ·obtain V|V:=V
     ·linarith only[F,K,C,G,P,A,E,N,V,d,L]
     ·linarith only[F,K,C,G,P,A,M,E,O,V,L]
    ·linarith only[A,B,H]
    ·linarith only[F,K,C,G,A,M,E,N,B,H,d,L]
   ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    ·linarith only[Q,T,p,d]
    ·obtain A|A|A:=A
     ·linarith only[F,Q,K,C,T,G,P,A,E,N,O,L]
     ·linarith only[F,Q,K,C,T,G,P,A,E,B,d,L]
     ·linarith only[F,Q,K,C,T,G,A,M,E,N,B,H,L]
   ·linarith only[F,K,C,U,G,M,E,O,B,H,L,j,S]
   ·linarith only[F,K,C,U,G,M,E,O,B,H,L,S]
  ·obtain b|b:=lt_or_ge r 15
   ·obtain Q|Q:=lt_or_ge D 18
    ·linarith only[F,W,b,Q,C,U,G,M,E,N,H,S]
    ·obtain f|f:=lt_or_ge ((r-e)/2) 7
     ·obtain B|B|B|B:=B
      ·obtain A|A|A:=A
       ·linarith only[F,K,C,G,P,A,M,E,N,O,H,L]
       ·linarith only[A,B,H]
       ·linarith only[F,K,C,G,A,M,E,N,O,B,H,L]
      ·obtain A|A|A:=A
       ·linarith only[F,K,C,G,P,A,M,E,N,O,H,L]
       ·linarith only[F,K,C,G,P,A,M,E,O,B,H,L]
       ·linarith only[F,K,C,G,A,M,E,N,O,B,H,L]
      ·linarith only[F,Q,K,C,U,G,M,E,B,H,L,j,S]
      ·linarith only[F,b,Q,f,C,T,U,M,E,B,H,L,S]
     ·linarith only[F,W,b,f,K,C,T,G,P,E,N,H,S]
   ·linarith only[F,W,b,K,C,G,P,M,E,N,H,S]
 ·linarith only[F,W,n,C,P,M,E,N,o,H,L,S]
private theorem uDO2 (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (s:h=8) : 0≤uxo.value i v k r e g c x D:=by
 obtain ⟨K,j,l,T,m,t,u,C,E,O,F,L,n⟩:=p
 obtain ⟨P,Q,U,S,y,A,z,Ua,Ub,Uc,M,B,W,o,V⟩:=q
 have G:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,K,F,L,S,A,B,W,o,G,T,C,E]
 ·linarith only[H,K,F,P,A,B,W,o,G,T,C,E,O]
 ·obtain b|b:=lt_or_ge r 22
  ·linarith only[b,j,P,A,l,B,G,C,E]
  ·obtain d|d:=lt_or_ge i 1
   ·obtain N|N:=lt_or_ge r 23
    ·linarith only[d,N,j,P,A,B,G,C,E]
    ·obtain M|M|M|M:=M
     ·linarith only[H,K,F,L,Q,S,A,M,B,G,m,C,E]
     ·linarith only[H,N,K,F,P,Q,A,M,B,W,C,E,O]
     ·linarith only[H,K,F,L,P,Q,M,B,G,m,C,E,O]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 12
      ·obtain U|U:=U
       ·linarith only[H,K,F,L,Q,U,S,A,l,B,G,C,E]
       ·obtain V|V:=V
        ·linarith only[H,N,f,K,F,L,n,U,S,M,V,G,C]
        ·linarith only[H,f,K,F,L,n,P,A,B,V,G,m,C,O]
      ·linarith only[H,f,K,F,L,n,Q,S,A,B,G,T,C,E]
   ·obtain N|N:=lt_or_ge k 20
    ·linarith only[H,b,d,N,j,F,L,P,B,T,C,E,O]
    ·linarith only[H,b,d,N,F,L,Q,A,l,B,G,E,O]
 ·linarith only[H,K,F,L,S,A,B,W,o,G,T,E,O]
theorem uBUS (height:h=8) : uxo.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOz base cur height
 ·exact uDO0 base cur height
 ·exact uDO1 base cur height
 ·exact uDO2 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row1_72315

section ProofsMoreEdge72row2_72046
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvG : EdgeRate70 :=⟨18,118,-135,-79,270,-270,53,0,39,9⟩
private theorem uDPB (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (q:h=8) : 0≤uvG.value i v k r e g c x D:=by
 obtain ⟨H,n,U,s,M,o,p,b,t,E,O,P,L⟩:=l
 obtain ⟨F,T,d,A,u,y,C,B,K,V⟩:=m
 have N:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,L,M,o]
 ·obtain K|K|K:=K
  ·obtain d|d:=d
   ·linarith only[G,H,O,P,F,d,K,N,M,p,b,E]
   ·linarith only[G,H,O,P,F,d,U,K,N,M,b,E]
  ·obtain W|W:=lt_or_ge k 24
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[G,Q,H,O,L,F,T,A,B,K,N,M,E]
     ·linarith only[G,H,O,F,A,U,B,K,N,M,E]
    ·linarith only[B,K,N]
    ·linarith only[G,Q,W,O,P,L,F,T,U,B,N,M,E]
    ·obtain A|A:=A
     ·obtain C|C|C|C:=C
      ·linarith only[G,H,P,F,T,A,C,B,K,N,M,E]
      ·linarith only[G,Q,H,P,L,F,T,A,C,B,K,N,E]
      ·linarith only[G,H,P,F,T,A,C,B,K,N,M,E]
      ·linarith only[G,Q,H,P,L,F,T,A,C,B,K,N,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[G,S,H,P,L,F,A,U,B,K,N,E]
   ·obtain B|B|B|B:=B
    ·linarith only[G,Q,W,H,O,L,F,U,B,M,E]
    ·linarith only[B,K,N]
    ·obtain C|C|C|C:=C
     ·obtain A|A:=A
      ·linarith only[G,W,H,O,P,F,T,A,C,B,M,E]
      ·obtain S|S:=lt_or_ge ((r-e)/2) 1
       ·linarith only[S,L,C,M]
       ·linarith only[G,S,H,O,P,L,F,A,C,U,B,N,E]
     ·obtain A|A:=A
      ·linarith only[G,Q,W,H,O,P,L,F,T,A,C,B,E]
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·linarith only[G,W,H,O,P,F,T,A,C,B,M,E]
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·linarith only[G,Q,W,H,O,P,L,F,T,A,C,B,E]
      ·obtain S|S:=lt_or_ge ((r-e)/2) 1
       ·linarith only[S,L,A,M]
       ·linarith only[G,S,H,O,P,L,F,A,C,U,B,N,E]
    ·linarith only[G,Q,W,H,P,L,F,U,B,N,M,E]
  ·obtain V|V|V:=V
   ·obtain f|f:=lt_or_ge w 1
    ·obtain A|A:=A
     ·linarith only[G,Q,f,H,O,L,F,A,K,V,b,E]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,L,A,M]
      ·linarith only[G,f,j,H,O,L,F,U,K,V,b,E]
    ·linarith only[G,f,H,n,O,F,K,V,M,b,E]
   ·linarith only[K,V,N]
   ·linarith only[K,V,N]
private theorem uDPC (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8) : 0≤uvG.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPD (s:EdgeCore70 i v k r e w g a c x D h) (t:EdgeCase270 i v k r e w g a c x D h)
 (Ua:h=8) : 0≤uvG.value i v k r e g c x D:=by
 obtain ⟨K,u,T,Ub,B,y,Uc,L,z,j,F,Ud,M⟩:=s
 obtain ⟨b,q,C,N,A,Ue,Uf,Ug,Uh,Ui,Uj,H,U,Q,S,Uk,d,O⟩:=t
 have E:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·linarith only[W,M,B,y]
 ·obtain f|f:=lt_or_ge r 18
  ·obtain l|l:=lt_or_ge w 11
   ·obtain V|V:=lt_or_ge c 22
    ·obtain O|O|O|O:=O
     ·linarith only[V,N,O,E]
     ·obtain S|S:=S
      ·obtain C|C:=C
       ·linarith only[V,C,N,E]
       ·linarith only[G,W,K,F,M,C,N,H,S,O,E,B,L]
      ·obtain P|P:=lt_or_ge ((r-e)/2) 1
       ·linarith only[P,M,S,B]
       ·obtain C|C:=C
        ·linarith only[V,C,N,E]
        ·linarith only[G,P,K,F,M,C,N,T,H,O,E,B,L]
     ·linarith only[f,l,b,O,E,z]
     ·obtain m|m:=lt_or_ge k 7
      ·linarith only[G,m,F,b,T,H,U,O,E,B,L,j]
      ·obtain P|P:=lt_or_ge v 1
       ·linarith only[G,m,P,K,F,b,U,O,E,B,j]
       ·obtain n|n:=lt_or_ge ((r-e)/2) 8
        ·linarith only[P,n,M,b,T,O,E,B]
        ·obtain d|d:=d
         ·linarith only[G,f,F,N,T,H,U,d,O,E,B,L]
         ·linarith only[G,n,K,F,M,N,T,H,d,O,E,B,L]
    ·obtain Q|Q:=Q
     ·obtain S|S:=S
      ·obtain C|C:=C
       ·obtain A|A|A:=A
        ·obtain o|o:=lt_or_ge w 1
         ·linarith only[G,W,o,K,F,M,N,A,H,Q,S,L]
         ·linarith only[G,o,K,u,F,N,A,H,Q,B,L]
        ·linarith only[C,A,E]
        ·linarith only[G,W,K,F,M,C,A,H,U,S,E,B,L]
       ·linarith only[G,W,V,K,F,M,C,H,Q,S,E,B,L]
      ·obtain P|P:=lt_or_ge ((r-e)/2) 1
       ·linarith only[P,M,S,B]
       ·obtain C|C:=C
        ·obtain A|A|A:=A
         ·obtain p|p:=lt_or_ge w 1
          ·linarith only[G,P,p,K,F,M,q,N,A,H,Q,B]
          ·linarith only[G,P,p,K,F,M,N,A,H,Q,B,L]
         ·linarith only[C,A,E]
         ·linarith only[G,P,K,F,M,C,A,T,H,Q,E,B,L]
        ·linarith only[G,V,P,K,F,M,C,T,H,Q,E,B,L]
     ·obtain A|A|A:=A
      ·linarith only[G,K,F,N,A,T,H,U,Q,E,B,L]
      ·linarith only[G,V,K,F,A,T,H,U,Q,E,B,L]
      ·linarith only[G,K,F,b,A,T,H,U,Q,E,B,L]
   ·linarith only[G,f,l,K,F,N,H,U,E,B,L,j]
  ·linarith only[G,f,K,F,q,N,H,U,E,B,L,j]
private theorem uDPE (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (o:h=8) : 0≤uvG.value i v k r e g c x D:=by
 obtain ⟨G,n,O,p,H,q,s,K,M,P,B,N,j⟩:=l
 obtain ⟨Q,V,S,T,t,A,u,y,z,Ua,L,C,b,Ub,U⟩:=m
 have E:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[F,G,B,N,T,A,O,C,b,E,H,K,M]
 ·linarith only[F,G,B,Q,V,A,C,b,E,H,K,M,P]
 ·obtain d|d:=lt_or_ge i 1
  ·obtain W|W:=lt_or_ge r 23
   ·linarith only[d,W,n,Q,A,C,E,K,M]
   ·obtain L|L|L|L:=L
    ·linarith only[F,G,B,N,T,A,O,L,C,E,H,K,M]
    ·linarith only[F,W,G,B,Q,V,A,L,C,H,K,M,P]
    ·linarith only[F,G,B,N,Q,O,L,C,E,H,K,M,P]
    ·obtain S|S:=S
     ·linarith only[F,G,B,N,V,S,T,A,C,E,H,K,M]
     ·obtain U|U:=U
      ·linarith only[F,W,G,B,N,S,T,L,U,E,H,K]
      ·obtain f|f:=lt_or_ge ((r-e)/2) 12
       ·linarith only[F,f,G,B,N,j,Q,A,C,U,E,H,K,P]
       ·linarith only[F,f,G,B,N,j,V,S,T,O,L,C,U,E]
  ·linarith only[F,d,B,N,Q,A,O,C,E,H,K,M,P]
 ·linarith only[F,G,B,N,T,A,O,C,b,E,H,M,P]
theorem uApa (height:h=8) : uvG.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPB base cur height
 ·exact uDPC base cur height
 ·exact uDPD base cur height
 ·exact uDPE base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row2_72046

section ProofsTEdgeCost1x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMs (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase070 i v k r e w g a c x D h)
 (j:h=8) : 0≤uyD.value i v k r e g c x D:=by
 obtain ⟨H,l,L,m,M,S,b,V,n,E,K,P,T⟩:=d
 obtain ⟨F,W,N,A,o,p,q,B,s,C⟩:=f
 have O:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*0+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*0+5*c+1*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,T,M,S]
 ·obtain C|C|C:=C
  ·obtain A|A:=A
   ·linarith only[G,Q,H,K,T,F,A,C,S,b,E]
   ·obtain N|N:=N
    ·linarith only[G,H,K,F,N,A,L,C,M,V,E]
    ·linarith only[G,H,K,F,N,A,L,C,M,V,E]
  ·obtain N|N:=N
   ·linarith only[G,K,P,F,N,L,C,O,M,b,V,E]
   ·linarith only[G,H,K,P,F,N,L,C,O,M,V,E]
  ·obtain U|U:=lt_or_ge k 24
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[G,Q,H,K,T,F,W,A,B,C,O,S,E]
     ·linarith only[G,H,K,F,A,L,B,C,O,M,E]
    ·linarith only[B,C,O]
    ·linarith only[G,Q,U,K,P,T,F,W,L,B,O,S,E]
    ·obtain A|A:=A
     ·linarith only[G,Q,H,P,T,F,W,A,B,C,S,E]
     ·linarith only[G,H,P,F,A,L,B,C,M,E]
   ·obtain A|A:=A
    ·linarith only[G,Q,U,H,K,P,T,F,A,O,S,E]
    ·obtain B|B|B|B:=B
     ·linarith only[G,U,H,K,F,A,L,B,M,E]
     ·linarith only[B,C,O]
     ·linarith only[G,H,K,P,F,A,L,B,M,E]
     ·linarith only[G,U,H,P,F,A,L,B,O,M,E]
private theorem uDMt (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8) : 0≤uyD.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDMu (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (l:h=8) : 0≤uyD.value i v k r e g c x D:=by
 obtain ⟨K,m,O,n,L,Q,o,C,j,V,E,p,T⟩:=d
 obtain ⟨W,b,q,P,A,s,t,u,y,z,Ua,F,M,Ub,N,Uc,Ud,B⟩:=f
 have H:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,T,L,Q]
 ·obtain U|U:=lt_or_ge r 16
  ·obtain B|B|B|B:=B
   ·obtain A|A|A:=A
    ·linarith only[G,S,K,E,T,b,P,A,O,F,M,H,C]
    ·linarith only[A,B,H]
    ·linarith only[G,K,E,A,O,F,M,B,H,L,Q,C]
   ·obtain N|N:=N
    ·obtain A|A|A:=A
     ·linarith only[G,S,K,E,T,P,A,F,M,N,H,Q,C]
     ·linarith only[G,S,K,E,T,P,A,F,N,B,Q,C]
     ·linarith only[G,K,E,A,F,M,N,B,H,L,Q,C]
    ·obtain A|A|A:=A
     ·linarith only[G,K,E,P,A,O,F,M,N,H,L,C]
     ·linarith only[G,K,E,P,A,O,F,N,B,L,C]
     ·linarith only[G,K,E,A,O,F,M,N,B,H,L,C]
   ·linarith only[G,U,E,W,O,F,M,B,H,L,C,j,V]
   ·linarith only[G,U,E,W,O,F,M,B,H,L,C,V]
  ·linarith only[G,U,K,E,b,P,F,M,H,L,C,V]
private theorem uDMv (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (s:h=8) : 0≤uyD.value i v k r e g c x D:=by
 obtain ⟨H,m,P,t,K,u,y,B,L,Q,F,M,V⟩:=n
 obtain ⟨S,p,U,T,z,A,Ua,Ub,Uc,Ud,N,C,W,q,O⟩:=o
 have E:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,H,F,M,T,A,C,W,E,K,B,L]
 ·linarith only[G,H,F,S,A,C,W,E,K,B,L,Q]
 ·obtain d|d:=lt_or_ge r 22
  ·linarith only[d,m,S,A,P,C,E,B,L]
  ·obtain f|f:=lt_or_ge ((r-e)/2) 11
   ·linarith only[d,f,V,K]
   ·obtain j|j:=lt_or_ge i 1
    ·obtain b|b:=lt_or_ge r 23
     ·linarith only[j,b,m,S,A,C,E,B,L]
     ·obtain N|N|N|N:=N
      ·linarith only[G,H,F,M,T,A,P,N,C,E,K,B,L]
      ·linarith only[G,b,H,F,P,N,C,W,K,B,L,Q]
      ·linarith only[G,H,F,M,S,P,N,C,E,K,B,L,Q]
      ·obtain O|O:=O
       ·obtain U|U:=U
        ·linarith only[G,H,F,M,U,T,A,C,O,E,K,B,L]
        ·linarith only[G,b,H,F,M,U,T,N,O,E,K,B]
       ·obtain l|l:=lt_or_ge ((r-e)/2) 12
        ·linarith only[G,l,H,F,M,V,S,A,C,O,E,K,B,Q]
        ·linarith only[G,l,H,F,M,V,p,T,A,P,C,O,E,B]
    ·linarith only[G,f,j,F,M,V,S,A,P,C,E,B,L,Q]
 ·linarith only[G,H,F,M,T,A,C,W,q,E,K,L,Q]
theorem uB9R (height:h=8) : uyD.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMs base cur height
 ·exact uDMt base cur height
 ·exact uDMu base cur height
 ·exact uDMv base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxp : EdgeRate70 :=⟨8,51,-54,-36,75,-71,24,70,18,4⟩
private theorem uDO3 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (q:h=8) : 0≤uxp.value i v k r e g c x D:=by
 obtain ⟨M,s,Q,t,K,o,p,W,u,E,O,N,L⟩:=m
 obtain ⟨F,S,V,A,y,z,C,B,G,U⟩:=n
 have T:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*0+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*0+18*c+4*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,L,K,o]
 ·obtain G|G|G:=G
  ·obtain V|V:=V
   ·linarith only[H,O,N,F,V,Q,G,T,K,p,W,E]
   ·linarith only[H,M,O,N,F,V,Q,G,T,K,W,E]
  ·obtain b|b:=lt_or_ge k 24
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[H,P,M,O,L,F,S,A,B,G,T,K,E]
     ·linarith only[H,M,O,F,A,Q,B,G,T,K,E]
    ·linarith only[B,G,T]
    ·linarith only[H,P,b,O,N,L,F,S,Q,B,T,K,E]
    ·obtain A|A:=A
     ·obtain C|C|C|C:=C
      ·linarith only[H,M,N,F,S,A,C,B,G,K,E]
      ·linarith only[H,P,M,N,L,F,S,A,C,B,G,E]
      ·linarith only[H,M,N,F,S,A,C,B,G,K,E]
      ·linarith only[H,P,M,N,L,F,S,A,C,B,G,E]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,L,A,K]
      ·linarith only[H,d,M,N,L,F,A,Q,B,G,E]
   ·obtain B|B|B|B:=B
    ·linarith only[H,P,b,M,O,L,F,Q,B,K,E]
    ·linarith only[B,G,T]
    ·obtain C|C|C|C:=C
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,L,C,K]
      ·linarith only[H,f,M,O,N,L,F,S,Q,B,K,E]
     ·obtain A|A:=A
      ·linarith only[H,P,M,O,N,L,F,S,A,C,B,E]
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·linarith only[H,M,O,N,F,S,A,C,B,K,E]
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·linarith only[H,P,M,O,N,L,F,S,A,C,B,E]
      ·obtain j|j:=lt_or_ge ((r-e)/2) 1
       ·linarith only[j,L,A,K]
       ·linarith only[H,j,M,O,N,L,F,A,C,Q,B,E]
    ·linarith only[H,P,b,M,N,L,F,Q,B,T,K,E]
  ·obtain U|U|U:=U
   ·obtain A|A:=A
    ·linarith only[H,P,M,O,L,F,A,G,U,K,W,E]
    ·obtain l|l:=lt_or_ge ((r-e)/2) 1
     ·linarith only[l,L,A,K]
     ·linarith only[H,l,M,O,L,F,Q,G,U,K,W,E]
   ·linarith only[G,U,T]
   ·linarith only[G,U,T]
private theorem uDO4 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8) : 0≤uxp.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDO5 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (q:h=8) : 0≤uxp.value i v k r e g c x D:=by
 obtain ⟨K,n,M,o,p,V,s,C,j,Q,E,t,W⟩:=l
 obtain ⟨b,H,S,O,B,u,y,z,Ua,Ub,Uc,F,P,N,T,Ud,Ue,A⟩:=m
 have L:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 obtain d|d:=lt_or_ge r 15
 ·obtain f|f:=lt_or_ge w 9
  ·obtain N|N:=N
   ·obtain A|A|A|A:=A
    ·obtain B|B|B:=B
     ·obtain T|T:=T
      ·linarith only[G,K,E,H,O,B,F,P,T,V,C]
      ·linarith only[G,K,E,H,O,B,M,F,N,T,C]
     ·linarith only[B,A,L]
     ·linarith only[G,K,E,H,B,M,F,P,A,L,V,C]
    ·obtain U|U:=lt_or_ge ((r-e)/2) 0
     ·linarith only[U,W,p,V]
     ·obtain B|B|B:=B
      ·linarith only[G,U,K,E,W,H,O,B,F,P,N,C]
      ·linarith only[G,U,K,E,W,H,O,B,F,A,V,C]
      ·linarith only[G,U,K,E,W,H,B,M,F,P,A,L,C]
    ·linarith only[G,K,E,b,H,M,F,N,A,L,C,j,Q]
    ·linarith only[G,K,E,b,H,M,F,N,A,L,C,Q]
   ·obtain A|A|A|A:=A
    ·linarith only[G,K,E,H,O,M,F,P,N,A,L,C]
    ·obtain S|S:=S
     ·linarith only[G,K,E,H,S,O,M,F,P,N,L,C]
     ·linarith only[G,K,E,H,S,O,M,F,N,A,L,C]
    ·linarith only[d,f,b,A,L,j]
    ·linarith only[G,d,E,b,H,M,F,P,A,L,C,Q]
  ·linarith only[G,f,n,E,O,M,F,P,o,L,C,Q]
 ·linarith only[G,d,K,E,H,O,M,F,P,L,C,Q]
private theorem uDO6 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase370 i v k r e w g a c x D h)
 (p:h=8) : 0≤uxp.value i v k r e g c x D:=by
 obtain ⟨K,f,j,O,o,q,s,E,F,S,G,L,T⟩:=m
 obtain ⟨P,l,t,M,u,A,y,z,Ua,Ub,Uc,B,U,V,N⟩:=n
 have C:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,K,G,L,M,A,B,U,V,C,O,E,F]
 ·linarith only[H,K,G,P,A,B,U,V,C,O,E,F,S]
 ·obtain W|W:=lt_or_ge r 22
  ·linarith only[W,f,P,A,j,B,C,E,F]
  ·obtain b|b:=lt_or_ge i 1
   ·obtain d|d:=lt_or_ge r 23
    ·linarith only[b,d,f,P,A,B,C,E,F]
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 12
     ·obtain N|N:=N
      ·linarith only[H,d,Q,K,G,L,T,M,A,B,N,C,E,F]
      ·linarith only[H,Q,K,G,L,T,P,A,B,N,C,o,E,S]
     ·linarith only[H,Q,K,G,L,T,l,M,A,B,C,O,E,F]
   ·linarith only[H,W,b,G,L,l,M,A,j,B,C,E,F]
 ·linarith only[H,K,G,L,M,A,B,U,V,C,O,F,S]
theorem uBUT (height:h=8) : uxp.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDO3 base cur height
 ·exact uDO4 base cur height
 ·exact uDO5 base cur height
 ·exact uDO6 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost1x70

section ProofsTEdgeCost2x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMw (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=8) : 0≤uyK.value i v k r e g c x D:=by
 obtain ⟨H,o,V,p,L,f,m,d,q,C,K,O,M⟩:=j
 obtain ⟨E,W,b,A,s,t,P,B,F,Q⟩:=l
 have N:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,M,L,f]
 ·obtain F|F|F:=F
  ·obtain b|b:=b
   ·linarith only[G,K,O,E,b,V,F,N,L,m,d,C]
   ·linarith only[G,H,K,O,E,b,V,F,N,L,d,C]
  ·obtain B|B|B|B:=B
   ·obtain A|A:=A
    ·linarith only[G,S,H,K,M,E,W,A,B,F,N,L,C]
    ·linarith only[G,H,K,E,A,V,B,F,N,L,C]
   ·linarith only[B,F,N]
   ·obtain T|T:=lt_or_ge k 25
    ·obtain A|A:=A
     ·obtain P|P|P|P:=P
      ·linarith only[G,H,K,O,E,W,A,P,B,L,C]
      ·linarith only[G,S,H,K,O,M,E,W,A,P,B,C]
      ·linarith only[G,H,K,O,E,W,A,P,B,L,C]
      ·linarith only[G,S,H,K,O,M,E,A,P,B,C]
     ·linarith only[T,A,B,N]
    ·obtain A|A:=A
     ·linarith only[G,S,T,H,K,O,M,E,A,N,L,C]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,M,A,L]
      ·linarith only[G,U,H,K,O,M,E,A,V,B,C]
   ·linarith only[G,S,H,O,M,E,W,V,B,F,N,L,C]
  ·obtain Q|Q|Q:=Q
   ·obtain T|T:=lt_or_ge k 1
    ·linarith only[G,S,T,H,K,M,E,F,Q,f,d,C]
    ·obtain A|A:=A
     ·linarith only[G,S,T,H,K,M,E,A,Q,L,C]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,M,A,L]
      ·linarith only[G,U,H,K,M,E,A,V,F,Q,C]
   ·linarith only[F,Q,N]
   ·linarith only[F,Q,N]
private theorem uDMx (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8) : 0≤uyK.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDMy (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (s:h=8) : 0≤uyK.value i v k r e g c x D:=by
 obtain ⟨K,p,U,t,B,f,u,H,q,j,C,y,L⟩:=n
 obtain ⟨l,m,M,N,A,z,Ua,Ub,Uc,Ud,Ue,G,S,E,O,Uf,Ug,P⟩:=o
 have Q:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,L,B,f]
 ·obtain d|d:=lt_or_ge r 16
  ·obtain P|P|P|P:=P
   ·obtain A|A|A:=A
    ·obtain E|E:=E
     ·obtain V|V:=lt_or_ge k 1
      ·linarith only[F,T,V,C,L,N,A,G,S,E,H]
      ·obtain O|O:=O
       ·linarith only[F,T,V,K,C,L,N,A,E,O,B]
       ·obtain W|W:=lt_or_ge ((r-e)/2) 1
        ·linarith only[W,L,O,B]
        ·linarith only[F,W,K,C,L,N,A,U,G,E,B,H]
     ·linarith only[F,K,C,N,A,U,G,S,E,Q,B,H]
    ·linarith only[A,P,Q]
    ·linarith only[F,T,K,C,L,m,A,G,S,P,Q,B,H]
   ·obtain O|O:=O
    ·obtain M|M:=M
     ·obtain E|E:=E
      ·obtain A|A|A:=A
       ·obtain W|W:=lt_or_ge w 1
        ·linarith only[F,T,W,K,C,L,N,A,G,E,O]
        ·linarith only[F,T,W,p,C,L,N,A,G,E,B,H]
       ·linarith only[M,A,Q]
       ·linarith only[F,K,C,M,A,G,S,O,Q,B,f,H]
      ·linarith only[F,K,C,M,N,G,S,E,O,Q,B,H]
     ·obtain V|V:=lt_or_ge k 1
      ·linarith only[F,T,V,K,C,L,M,N,G,P,f,H]
      ·linarith only[F,T,V,K,C,L,M,N,O,P,B]
    ·obtain b|b:=lt_or_ge ((r-e)/2) 1
     ·linarith only[b,L,O,B]
     ·obtain M|M:=M
      ·obtain A|A|A:=A
       ·obtain E|E:=E
        ·linarith only[F,b,K,C,L,N,A,U,G,E,B,H]
        ·linarith only[F,K,C,N,A,U,G,S,E,Q,B,H]
       ·linarith only[M,A,Q]
       ·linarith only[F,b,K,C,L,M,A,U,G,S,Q,B,H]
      ·linarith only[F,b,K,C,L,M,N,U,G,P,B,H]
   ·linarith only[F,d,C,l,U,G,S,P,Q,B,H,q,j]
   ·linarith only[F,d,C,l,U,G,S,P,Q,B,H,j]
  ·linarith only[F,d,K,C,m,N,G,S,Q,B,H,j]
private theorem uDMz (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (p:h=8) : 0≤uyK.value i v k r e g c x D:=by
 obtain ⟨C,n,U,q,B,s,t,E,M,Q,F,N,S⟩:=l
 obtain ⟨V,o,T,P,u,A,y,z,Ua,Ub,L,G,W,d,O⟩:=m
 have H:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,C,F,N,P,A,G,W,d,H,B,E,M]
 ·linarith only[K,C,F,V,A,G,W,d,H,B,E,M,Q]
 ·obtain f|f:=lt_or_ge r 22
  ·linarith only[f,n,V,A,U,G,H,E,M]
  ·obtain b|b:=lt_or_ge ((r-e)/2) 11
   ·linarith only[f,b,S,B]
   ·obtain L|L|L|L:=L
    ·linarith only[K,C,F,N,P,A,U,L,G,H,B,E,M]
    ·linarith only[K,b,C,F,S,o,L,G,W,B,E,M,Q]
    ·linarith only[K,C,F,N,V,U,L,G,H,B,E,M,Q]
    ·obtain O|O:=O
     ·obtain T|T:=T
      ·linarith only[K,C,F,N,T,P,A,G,O,H,B,E,M]
      ·linarith only[K,b,C,F,N,S,T,P,L,O,H,B,E]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 12
      ·linarith only[K,j,C,F,N,S,V,A,G,O,H,B,E,Q]
      ·linarith only[K,j,C,F,N,S,P,A,U,G,O,H,B,E]
 ·linarith only[K,C,F,N,P,A,G,W,d,H,B,M,Q]
theorem uB9S (height:h=8) : uyK.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMw base cur height
 ·exact uDMx base cur height
 ·exact uDMy base cur height
 ·exact uDMz base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvF : EdgeRate70 :=⟨518,3482,-4000,-2329,4000,-4000,1553,0,1165,259⟩
private theorem uDO7 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=8) : 0≤uvF.value i v k r e g c x D:=by
 obtain ⟨K,o,S,p,M,f,m,b,q,E,N,O,Q⟩:=j
 obtain ⟨F,U,W,A,s,t,C,B,H,T⟩:=l
 have L:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,Q,M,f]
 ·obtain H|H|H:=H
  ·obtain W|W:=W
   ·linarith only[G,N,O,F,W,S,H,L,M,m,b,E]
   ·linarith only[G,K,N,O,F,W,S,H,L,M,b,E]
  ·obtain V|V:=lt_or_ge k 24
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[G,P,K,N,Q,F,U,A,B,H,L,M,E]
     ·linarith only[G,K,N,F,A,S,B,H,L,M,E]
    ·linarith only[B,H,L]
    ·linarith only[G,P,V,N,O,Q,F,U,S,B,L,M,E]
    ·obtain A|A:=A
     ·obtain C|C|C|C:=C
      ·linarith only[G,K,O,F,U,A,C,B,H,L,M,E]
      ·linarith only[G,P,K,O,Q,F,U,A,C,B,H,L,E]
      ·linarith only[G,O,F,U,A,C,B,H,L,M,E]
      ·linarith only[G,P,K,O,Q,F,A,C,B,H,L,E]
     ·linarith only[G,K,O,F,A,S,B,H,L,M,E]
   ·obtain B|B|B|B:=B
    ·linarith only[G,P,V,K,N,Q,F,S,B,M,E]
    ·linarith only[B,H,L]
    ·obtain C|C|C|C:=C
     ·obtain A|A:=A
      ·linarith only[G,V,K,N,O,F,U,A,C,B,M,E]
      ·linarith only[G,K,N,O,F,A,C,S,B,L,M,E]
     ·obtain A|A:=A
      ·linarith only[G,P,V,K,N,O,Q,F,U,A,C,B,E]
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·linarith only[G,V,K,N,O,F,U,A,C,B,M,E]
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·linarith only[G,P,K,N,O,Q,F,A,C,B,L,E]
      ·linarith only[G,K,N,O,F,A,C,S,B,L,M,E]
    ·linarith only[G,P,V,K,O,Q,F,S,B,L,M,E]
  ·obtain T|T|T:=T
   ·obtain d|d:=lt_or_ge k 1
    ·linarith only[G,P,d,K,N,Q,F,H,T,f,b,E]
    ·obtain A|A:=A
     ·linarith only[G,P,d,K,N,Q,F,A,T,M,E]
     ·linarith only[G,K,N,F,A,S,H,T,M,b,E]
   ·linarith only[H,T,L]
   ·linarith only[H,T,L]
private theorem uDO8 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8) : 0≤uvF.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDO9 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (o:h=8) : 0≤uvF.value i v k r e g c x D:=by
 obtain ⟨L,W,Q,p,H,d,q,M,n,f,E,s,U⟩:=l
 obtain ⟨j,t,P,O,A,u,y,z,Ua,Ub,Uc,F,S,B,K,Ud,Ue,N⟩:=m
 have C:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,U,H,d]
 ·obtain N|N|N|N:=N
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·obtain b|b:=lt_or_ge w 1
     ·obtain K|K:=K
      ·linarith only[G,T,b,L,E,U,O,A,F,B,K,C]
      ·linarith only[G,L,E,O,A,Q,F,B,K,C,H,M]
     ·linarith only[G,T,b,W,E,U,O,A,F,B,C,H,M]
    ·linarith only[G,L,E,O,A,Q,F,S,B,C,H,M]
   ·linarith only[A,N,C]
   ·linarith only[G,T,L,E,U,A,Q,F,S,N,C,H,M]
  ·obtain V|V:=lt_or_ge w 1
   ·obtain K|K:=K
    ·obtain B|B:=B
     ·obtain A|A|A:=A
      ·linarith only[G,T,V,L,E,U,O,A,F,B,K,C]
      ·linarith only[G,T,V,L,E,U,O,A,F,K,N,C]
      ·linarith only[G,T,L,E,U,A,F,S,K,N,C,H,M]
     ·linarith only[G,V,E,O,F,S,B,K,N,C,H]
    ·obtain P|P:=P
     ·obtain A|A|A:=A
      ·obtain B|B:=B
       ·linarith only[G,L,E,O,A,Q,F,B,K,C,H,M]
       ·linarith only[G,V,L,E,O,A,Q,F,S,B,C,H]
      ·linarith only[P,A,C]
      ·linarith only[G,L,E,P,A,Q,F,S,K,C,H,M]
     ·linarith only[G,L,E,P,O,Q,F,K,N,C,H,M]
   ·obtain P|P:=P
    ·obtain A|A|A:=A
     ·obtain B|B:=B
      ·linarith only[G,T,V,W,E,U,O,A,F,B,C,H,M]
      ·linarith only[G,L,E,O,A,Q,F,S,B,C,H,M]
     ·linarith only[P,A,C]
     ·linarith only[G,V,E,P,A,Q,F,S,C,H,d,M]
    ·linarith only[G,T,V,W,E,U,P,O,F,N,C,H,M]
  ·linarith only[G,L,E,j,Q,F,S,N,C,H,M,n,f]
  ·linarith only[G,L,E,j,Q,F,S,N,C,H,M,f]
private theorem uDPA (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (o:h=8) : 0≤uvF.value i v k r e g c x D:=by
 obtain ⟨C,n,U,p,B,q,s,E,M,Q,F,N,b⟩:=l
 obtain ⟨S,t,T,P,u,A,y,z,Ua,Ub,L,G,V,d,O⟩:=m
 have H:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,C,F,N,P,A,G,V,d,H,B,E,M]
 ·linarith only[K,C,F,S,A,G,V,d,H,B,E,M,Q]
 ·obtain f|f:=lt_or_ge r 22
  ·linarith only[f,n,S,A,U,G,H,E,M]
  ·obtain W|W:=lt_or_ge ((r-e)/2) 11
   ·linarith only[f,W,b,B]
   ·obtain L|L|L|L:=L
    ·linarith only[K,C,F,N,P,A,U,L,G,H,B,E,M]
    ·linarith only[K,W,C,F,b,S,A,L,G,V,B,E,M,Q]
    ·linarith only[K,C,F,N,S,U,L,G,H,B,E,M,Q]
    ·obtain O|O:=O
     ·obtain T|T:=T
      ·linarith only[K,C,F,N,T,P,A,G,O,H,B,E,M]
      ·linarith only[K,W,C,F,N,b,T,P,L,O,H,B,E]
     ·obtain j|j:=lt_or_ge r 24
      ·linarith only[K,j,C,F,N,S,A,G,O,H,B,E,Q]
      ·linarith only[K,j,C,F,N,P,A,U,G,O,H,B,E]
 ·linarith only[K,C,F,N,P,A,G,V,d,H,B,M,Q]
theorem uApZ (height:h=8) : uvF.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDO7 base cur height
 ·exact uDO8 base cur height
 ·exact uDO9 base cur height
 ·exact uDPA base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost2x70
