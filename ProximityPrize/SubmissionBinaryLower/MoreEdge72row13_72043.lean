import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsMoreEdge72row13_72043
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvE : EdgeRate70 :=⟨924,6077,-7000,-4155,1847,-14000,2770,0,2078,462⟩
private theorem uDOf (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (o:h=128) : 0≤uvE.value i v k r e g c x D:=by
 obtain ⟨N,p,W,q,M,f,n,b,s,C,P,O,K⟩:=l
 obtain ⟨E,V,d,A,t,u,L,F,G,U⟩:=m
 have B:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,K,M,f]
 ·obtain G|G|G:=G
  ·obtain d|d:=d
   ·linarith only[H,P,O,E,d,W,G,B,M,n,b,C]
   ·linarith only[H,N,P,O,E,d,W,G,B,M,b,C]
  ·obtain F|F|F|F:=F
   ·linarith only[H,N,P,E,V,W,F,G,B,M,f,C]
   ·linarith only[F,G,B]
   ·obtain S|S:=lt_or_ge k 385
    ·obtain A|A:=A
     ·obtain L|L|L|L:=L
      ·linarith only[H,N,P,O,E,V,A,L,F,B,M,C]
      ·linarith only[H,Q,N,P,O,K,E,V,A,L,F,B,C]
      ·linarith only[H,Q,P,O,K,E,V,A,L,F,B,M,C]
      ·linarith only[H,Q,N,P,O,K,E,V,A,L,F,B,C]
     ·linarith only[S,A,F,B]
    ·obtain A|A:=A
     ·linarith only[H,Q,S,N,P,O,K,E,A,B,M,C]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,K,A,M]
      ·linarith only[H,T,N,P,O,K,E,A,W,F,B,C]
   ·obtain S|S:=lt_or_ge k 129
    ·obtain A|A:=A
     ·obtain L|L|L|L:=L
      ·linarith only[H,N,O,E,V,A,L,F,G,B,M,C]
      ·linarith only[H,Q,N,O,K,E,V,A,L,F,G,B,C]
      ·linarith only[H,Q,O,K,E,V,A,L,F,G,B,M,C]
      ·linarith only[H,Q,N,O,K,E,V,A,L,F,G,B,C]
     ·linarith only[S,A,G,B]
    ·obtain A|A:=A
     ·linarith only[H,Q,S,N,O,K,E,A,F,B,M,C]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,K,A,M]
      ·linarith only[H,T,N,O,K,E,A,W,F,G,B,C]
  ·obtain U|U|U:=U
   ·obtain S|S:=lt_or_ge k 1
    ·obtain j|j:=lt_or_ge i 1
     ·linarith only[H,Q,S,j,P,K,E,G,U,f,b,C]
     ·linarith only[H,Q,j,P,K,E,W,G,U,M,b,C]
    ·obtain A|A:=A
     ·linarith only[H,Q,S,N,P,K,E,A,U,M,C]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,K,A,M]
      ·linarith only[H,T,N,P,K,E,A,W,G,U,b,C]
   ·linarith only[G,U,B]
   ·linarith only[G,U,B]
private theorem uDOg (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128) : 0≤uvE.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDOh (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (s:h=128) : 0≤uvE.value i v k r e g c x D:=by
 obtain ⟨S,t,L,u,E,f,y,M,o,j,B,z,P⟩:=p
 obtain ⟨l,b,Q,N,A,Ua,Ub,Uc,Ud,Ue,Uf,G,V,O,H,Ug,Uh,F⟩:=q
 have K:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·linarith only[W,P,E,f]
 ·obtain O|O:=O
  ·obtain F|F|F|F:=F
   ·obtain A|A|A:=A
    ·obtain m|m:=lt_or_ge k 1
     ·obtain H|H:=H
      ·linarith only[C,W,m,B,P,N,A,G,O,H,K,E,M]
      ·linarith only[C,m,B,N,A,L,G,O,H,K,E,M]
     ·obtain H|H:=H
      ·linarith only[C,W,m,S,B,P,N,A,O,H,K,E]
      ·obtain T|T:=lt_or_ge ((r-e)/2) 1
       ·linarith only[T,P,H,E]
       ·obtain n|n:=lt_or_ge w 1
        ·linarith only[C,T,n,S,B,P,b,N,A,L,G,O,K]
        ·linarith only[C,T,n,B,P,N,A,L,G,O,K,E,M]
    ·linarith only[A,F,K]
    ·linarith only[C,B,b,A,L,G,V,F,K,E,f,M]
   ·obtain d|d:=lt_or_ge k 1
    ·obtain Q|Q:=Q
     ·obtain A|A|A:=A
      ·obtain H|H:=H
       ·linarith only[C,W,d,B,P,N,A,G,O,H,K,E,M]
       ·linarith only[C,d,B,N,A,L,G,O,H,K,E,M]
      ·linarith only[Q,A,K]
      ·linarith only[C,d,B,Q,A,L,G,V,K,E,f,M]
     ·obtain U|U:=lt_or_ge i 1
      ·linarith only[C,W,d,U,B,P,Q,N,G,F,f,M]
      ·linarith only[C,W,U,B,P,Q,N,L,G,F,E,M]
    ·obtain H|H:=H
     ·obtain A|A|A:=A
      ·linarith only[C,W,d,S,B,P,N,A,O,H,K,E]
      ·linarith only[C,W,d,S,B,P,N,A,H,F,E]
      ·linarith only[C,B,A,L,G,V,H,F,K,E,f,M]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,P,H,E]
      ·obtain T|T:=lt_or_ge w 1
       ·obtain A|A|A:=A
        ·linarith only[C,U,T,S,B,P,b,N,A,L,G,O,K]
        ·linarith only[C,U,T,S,B,P,b,N,A,L,G,F]
        ·linarith only[C,S,B,A,L,G,V,H,F,K,E,M]
       ·obtain A|A|A:=A
        ·linarith only[C,U,T,B,P,N,A,L,G,O,K,E,M]
        ·linarith only[C,U,T,B,P,N,A,L,G,F,E,M]
        ·linarith only[C,T,B,A,L,G,V,H,F,K,E,M]
   ·linarith only[C,S,B,l,L,G,O,F,K,E,M,o,j]
   ·linarith only[C,S,B,l,L,G,O,F,K,E,M,j]
  ·obtain F|F|F|F:=F
   ·linarith only[C,B,b,N,L,G,V,O,F,K,E,M]
   ·obtain Q|Q:=Q
    ·linarith only[C,B,b,Q,N,L,G,V,O,K,E,M]
    ·linarith only[C,B,b,Q,N,L,G,O,F,K,E,M]
   ·linarith only[C,S,B,l,L,G,V,F,K,E,M,o,j]
   ·linarith only[C,S,B,l,L,G,V,F,K,E,M,j]
private theorem uDOi (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (q:h=128) : 0≤uvE.value i v k r e g c x D:=by
 obtain ⟨S,p,E,s,F,t,u,G,P,V,H,O,T⟩:=n
 obtain ⟨U,f,M,Q,y,A,z,Ua,Ub,Uc,K,B,W,Ud,N⟩:=o
 have C:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[L,S,H,O,Q,A,E,B,W,C,F,G,P]
 ·linarith only[L,H,U,f,A,E,B,W,C,F,G,P,V]
 ·obtain b|b:=lt_or_ge r 358
  ·linarith only[b,p,U,A,E,B,C,G,P]
  ·obtain d|d:=lt_or_ge ((r-e)/2) 179
   ·linarith only[b,d,T,F]
   ·obtain K|K|K|K:=K
    ·linarith only[L,S,H,O,Q,A,E,K,B,C,F,G,P]
    ·linarith only[L,b,H,f,E,K,B,W,F,G,P,V]
    ·linarith only[L,S,H,O,U,E,K,B,C,F,G,P,V]
    ·obtain N|N:=N
     ·obtain M|M:=M
      ·linarith only[L,H,O,M,Q,A,E,B,N,C,F,G,P]
      ·linarith only[L,d,S,H,O,T,M,Q,K,N,C,F,G]
     ·obtain j|j:=lt_or_ge v 1
      ·linarith only[L,d,j,H,O,T,Q,A,E,B,N,C,F,G]
      ·obtain l|l:=lt_or_ge k 335
       ·linarith only[j,l,U,E,K,B,N,C,G]
       ·obtain m|m:=lt_or_ge ((r-e)/2) 180
        ·linarith only[l,m,T,U,A,B,N,C,F]
        ·obtain M|M:=M
         ·linarith only[L,S,H,O,M,Q,A,E,B,N,C,F,G]
         ·linarith only[L,m,S,H,O,T,f,M,Q,E,K,B,N,C]
 ·linarith only[L,S,H,O,Q,A,E,B,W,C,F,P,V]
theorem uApY (height:h=128) : uvE.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOf base cur height
 ·exact uDOg base cur height
 ·exact uDOh base cur height
 ·exact uDOi base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row13_72043

section ProofsTEdgeCost14x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMk (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (o:h=256) : 0≤uyI.value i v k r e g c x D:=by
 obtain ⟨S,m,P,p,H,f,n,T,q,E,K,V,N⟩:=j
 obtain ⟨F,b,U,B,s,t,L,M,A,C⟩:=l
 have O:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,N,H,f]
 ·obtain A|A|A:=A
  ·obtain U|U:=U
   ·linarith only[G,K,V,F,U,P,A,O,H,n,T,E]
   ·linarith only[G,S,K,V,F,U,P,A,O,H,T,E]
  ·obtain M|M|M|M:=M
   ·linarith only[G,S,K,F,b,P,M,A,O,H,f,E]
   ·linarith only[M,A,O]
   ·linarith only[G,Q,S,K,V,N,F,b,P,M,O,H,E]
   ·linarith only[G,Q,S,V,N,F,b,P,M,A,O,H,E]
  ·obtain C|C|C:=C
   ·obtain W|W:=lt_or_ge k 1
    ·obtain B|B:=B
     ·obtain L|L|L|L:=L
      ·linarith only[G,K,F,B,L,A,C,H,T,E]
      ·linarith only[G,Q,K,N,F,B,L,A,C,T,E]
      ·linarith only[G,m,K,F,L,P,A,C,H,T,E]
      ·linarith only[G,Q,W,K,N,F,B,L,A,C,T,E]
     ·linarith only[W,B,A]
    ·obtain B|B:=B
     ·linarith only[G,Q,W,S,K,N,F,B,C,H,E]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,N,B,H]
      ·linarith only[G,d,S,K,N,F,B,P,A,C,E]
   ·linarith only[A,C,O]
   ·linarith only[A,C,O]
private theorem uDMl (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=256) : 0≤uyI.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDMm (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (n:h=256) : 0≤uyI.value i v k r e g c x D:=by
 obtain ⟨T,m,K,o,C,S,p,E,f,U,F,q,V⟩:=j
 obtain ⟨W,O,s,P,B,t,u,y,z,Ua,Ub,G,M,Q,N,Uc,Ud,A⟩:=l
 have L:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 obtain b|b:=lt_or_ge ((r-e)/2) 0
 ·linarith only[b,V,C,S]
 ·obtain Q|Q:=Q
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·linarith only[H,F,O,P,B,K,G,M,L,C,S,E]
    ·linarith only[B,A,L]
    ·linarith only[H,F,O,B,K,G,M,A,L,C,S,E]
   ·obtain N|N:=N
    ·obtain B|B|B:=B
     ·linarith only[H,F,P,B,K,G,M,N,L,C,S,E]
     ·linarith only[H,b,F,V,P,B,G,N,A,S,E]
     ·linarith only[H,F,B,K,G,M,N,A,L,C,S,E]
    ·obtain d|d:=lt_or_ge ((r-e)/2) 1
     ·linarith only[d,V,N,C]
     ·obtain B|B|B:=B
      ·linarith only[H,F,O,P,B,K,G,M,N,L,C,E]
      ·linarith only[H,d,T,F,V,O,P,B,K,G,A,E]
      ·linarith only[H,T,F,B,K,G,M,N,A,L,C,E]
   ·linarith only[H,m,F,W,K,G,Q,A,L,C,E,f,U]
   ·linarith only[H,T,F,W,K,G,Q,A,L,C,E,U]
  ·obtain A|A|A|A:=A
   ·linarith only[H,F,O,P,K,G,M,Q,A,L,C,E]
   ·linarith only[H,F,O,P,K,G,M,Q,A,L,C,E]
   ·linarith only[H,F,W,O,K,G,M,A,L,C,E,f,U]
   ·linarith only[H,T,F,W,K,G,M,A,L,C,E,U]
private theorem uDMn (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (s:h=256) : 0≤uyI.value i v k r e g c x D:=by
 obtain ⟨m,d,F,t,B,u,y,N,O,T,C,L,n⟩:=o
 obtain ⟨U,q,P,Q,z,A,Ua,Ub,Uc,Ud,G,H,V,W,S⟩:=p
 have K:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[E,C,L,Q,A,F,H,V,W,K,B,N,O]
 ·linarith only[E,C,U,A,F,H,V,W,K,B,N,O,T]
 ·obtain M|M:=lt_or_ge r 717
  ·linarith only[M,d,U,A,F,H,K,N,O]
  ·obtain G|G|G|G:=G
   ·linarith only[E,M,C,L,Q,A,F,G,H,K,B,N,O]
   ·linarith only[E,M,C,F,G,H,V,W,B,N,O,T]
   ·linarith only[E,M,C,L,U,F,G,H,K,B,N,O,T]
   ·obtain P|P:=P
    ·linarith only[E,M,C,L,P,Q,A,F,H,K,B,N,O]
    ·obtain f|f:=lt_or_ge k 665
     ·linarith only[E,M,f,d,C,L,P,Q,F,G,B,N]
     ·obtain b|b:=lt_or_ge k 666
      ·obtain j|j:=lt_or_ge i 1
       ·linarith only[E,M,b,j,d,C,L,P,Q,G,B,N]
       ·linarith only[E,M,f,j,C,L,P,Q,F,K,B]
      ·obtain S|S:=S
       ·linarith only[E,M,b,m,C,L,A,H,S,K,B,O,T]
       ·obtain l|l:=lt_or_ge ((r-e)/2) 359
        ·linarith only[b,l,n,U,A,H,S,K,B]
        ·linarith only[E,l,m,C,L,n,q,P,Q,F,G,H,S,K]
 ·linarith only[E,C,L,Q,A,F,H,V,W,K,B,O,T]
theorem uB9P (height:h=256) : uyI.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMk base cur height
 ·exact uDMl base cur height
 ·exact uDMm base cur height
 ·exact uDMn base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxk : EdgeRate70 :=⟨142,929,-1071,-637,1376,-1296,425,2000,319,71⟩
private theorem uDOj (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (m:h=256) : 0≤uxk.value i v k r e g c x D:=by
 obtain ⟨L,n,P,o,E,U,l,V,p,F,N,Q,O⟩:=f
 obtain ⟨G,W,T,A,q,s,t,C,B,M⟩:=j
 have H:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,O,E,U]
 ·obtain B|B|B:=B
  ·obtain T|T:=T
   ·linarith only[K,N,Q,G,T,P,B,H,E,l,V,F]
   ·linarith only[K,L,N,Q,G,T,P,B,H,E,V,F]
  ·obtain C|C|C|C:=C
   ·linarith only[K,L,N,G,W,P,C,B,H,E,U,F]
   ·linarith only[C,B,H]
   ·obtain A|A:=A
    ·linarith only[K,S,L,N,Q,O,G,W,A,C,H,E,F]
    ·linarith only[K,L,N,Q,G,A,P,C,H,E,F]
   ·obtain A|A:=A
    ·linarith only[K,S,L,Q,O,G,W,A,C,B,H,E,F]
    ·linarith only[K,L,Q,G,A,P,C,B,H,E,F]
  ·obtain M|M|M:=M
   ·obtain b|b:=lt_or_ge k 1
    ·linarith only[K,S,b,L,N,O,G,B,M,U,V,F]
    ·obtain A|A:=A
     ·linarith only[K,S,b,L,N,O,G,A,M,E,F]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,O,A,E]
      ·linarith only[K,d,L,N,O,G,A,P,B,M,F]
   ·linarith only[B,M,H]
   ·linarith only[B,M,H]
private theorem uDOk (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=256) : 0≤uxk.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDOl (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (l:h=256) : 0≤uxk.value i v k r e g c x D:=by
 obtain ⟨K,j,P,W,Q,S,m,E,b,T,F,n,o⟩:=d
 obtain ⟨U,L,p,O,B,q,s,t,u,y,z,G,M,N,Ua,Ub,Uc,A⟩:=f
 have C:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 obtain V|V:=lt_or_ge w 263
 ·obtain N|N:=N
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·linarith only[H,K,F,L,O,B,G,M,C,Q,S,E]
    ·linarith only[B,A,C]
    ·linarith only[H,K,F,L,B,G,M,A,C,Q,S,E]
   ·obtain B|B|B:=B
    ·linarith only[H,K,F,L,O,B,G,M,C,Q,S,E]
    ·linarith only[H,K,F,L,O,B,G,A,C,Q,S,E]
    ·linarith only[H,K,F,L,B,G,M,A,C,Q,S,E]
   ·linarith only[H,K,F,U,L,G,N,W,A,C,E,b,T]
   ·linarith only[H,K,F,U,L,P,G,N,A,C,E,T]
  ·obtain A|A|A|A:=A
   ·linarith only[H,K,F,L,O,P,G,M,N,A,C,E]
   ·linarith only[H,K,F,L,O,P,G,M,N,A,C,E]
   ·linarith only[H,V,K,F,U,L,G,M,A,C,E,b,T]
   ·linarith only[H,K,F,U,L,P,G,M,A,C,E,T]
 ·linarith only[H,V,j,F,O,P,G,M,W,C,E,T]
private theorem uDOm (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (f:h=256) : 0≤uxk.value i v k r e g c x D:=by
 obtain ⟨B,b,j,K,l,m,n,L,C,N,E,M,T⟩:=V
 obtain ⟨U,d,o,O,p,A,q,s,t,u,y,F,P,Q,z⟩:=W
 have G:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,B,E,M,O,A,F,P,Q,G,K,L,C]
 ·linarith only[H,B,E,U,A,F,P,Q,G,K,L,C,N]
 ·obtain S|S:=lt_or_ge ((r-e)/2) 359
  ·linarith only[H,S,B,b,E,M,T,U,A,F,G,L,C,N]
  ·linarith only[H,S,B,E,M,T,d,O,A,F,G,K,L,C]
 ·linarith only[H,B,E,M,O,A,F,P,Q,G,K,C,N]
theorem uBUO (height:h=256) : uxk.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOj base cur height
 ·exact uDOk base cur height
 ·exact uDOl base cur height
 ·exact uDOm base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost14x70

section ProofsTEdgeCost15x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMo (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase070 i v k r e w g a c x D h)
 (q:256≤h) : 0≤uyJ.value i v k r e g c x D:=by
 obtain ⟨G,s,Q,t,K,b,n,d,u,C,M,O,N⟩:=o
 obtain ⟨E,S,P,B,y,z,H,A,T,L⟩:=p
 have U:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 obtain V|V:=lt_or_ge D 0
 ·obtain L|L|L:=L
  ·linarith only[V,L]
  ·obtain P|P:=P
   ·linarith only[F,M,O,E,P,Q,L,U,K,n,d,C]
   ·linarith only[F,G,M,O,E,P,Q,L,U,K,d,C]
  ·obtain W|W:=lt_or_ge ((r-e)/2) 0
   ·linarith only[W,N,K,b]
   ·obtain B|B:=B
    ·obtain A|A|A|A:=A
     ·linarith only[F,G,M,E,S,B,A,L,U,K,b,C]
     ·linarith only[A,L,U]
     ·obtain H|H|H|H:=H
      ·linarith only[F,G,M,O,E,S,B,H,A,K,C]
      ·linarith only[F,W,G,M,O,N,E,S,B,H,A,C]
      ·linarith only[F,G,M,O,E,S,B,H,A,K,C]
      ·linarith only[F,W,G,M,O,N,E,B,H,A,C]
     ·obtain H|H|H|H:=H
      ·linarith only[F,G,O,E,S,B,H,A,L,K,C]
      ·linarith only[F,W,G,O,N,E,S,B,H,A,L,C]
      ·linarith only[F,G,O,E,S,B,H,A,L,K,C]
      ·linarith only[F,W,G,O,N,E,B,H,A,L,C]
    ·obtain f|f:=lt_or_ge ((r-e)/2) 1
     ·linarith only[f,N,B,K]
     ·obtain A|A|A|A:=A
      ·linarith only[F,G,M,E,S,B,Q,A,L,U,K,C]
      ·linarith only[A,L,U]
      ·linarith only[F,f,G,M,O,N,E,B,Q,A,C]
      ·linarith only[F,f,G,O,N,E,B,Q,A,L,C]
 ·obtain j|j:=lt_or_ge ((r-e)/2) 0
  ·linarith only[j,N,K,b]
  ·obtain T|T|T:=T
   ·obtain P|P:=P
    ·linarith only[F,V,M,E,P,Q,T,U,K,n,d,C]
    ·linarith only[F,V,G,M,E,P,Q,T,U,K,d,C]
   ·linarith only[F,V,G,M,E,S,Q,T,U,K,b,C]
   ·obtain l|l:=lt_or_ge k 1
    ·linarith only[F,V,j,l,G,M,N,E,T,b,d,C]
    ·obtain B|B:=B
     ·linarith only[F,V,j,l,G,M,N,E,B,K,C]
     ·obtain m|m:=lt_or_ge ((r-e)/2) 1
      ·linarith only[m,N,B,K]
      ·linarith only[F,V,m,G,M,N,E,B,Q,T,C]
private theorem uDMp (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256≤h) : 0≤uyJ.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDMq (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (n:256≤h) : 0≤uyJ.value i v k r e g c x D:=by
 obtain ⟨E,o,V,p,C,M,q,H,m,W,F,s,O⟩:=j
 obtain ⟨b,P,t,Q,A,u,y,z,Ua,Ub,Uc,K,N,Ud,S,Ue,Uf,B⟩:=l
 have L:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 obtain T|T:=lt_or_ge D 630
 ·linarith only[G,T,E,F,b,V,K,N,L,C,H,W]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[G,E,F,P,Q,A,K,N,L,C,M,H]
   ·linarith only[A,B,L]
   ·linarith only[G,E,F,P,A,K,N,B,L,C,M,H]
  ·obtain U|U:=lt_or_ge ((r-e)/2) 0
   ·linarith only[U,O,C,M]
   ·obtain A|A|A:=A
    ·linarith only[G,E,F,P,Q,A,K,N,L,C,M,H]
    ·obtain d|d:=lt_or_ge k 1
     ·linarith only[G,U,d,E,F,O,Q,A,K,B,M,H]
     ·obtain S|S:=S
      ·linarith only[G,U,d,E,F,O,Q,A,S,B,C]
      ·obtain f|f:=lt_or_ge ((r-e)/2) 1
       ·linarith only[f,O,S,C]
       ·linarith only[G,f,E,F,O,Q,A,V,K,B,C,H]
    ·linarith only[G,E,F,A,V,K,N,B,L,C,M,H]
  ·linarith only[G,T,E,F,b,P,K,B,L,C,H,m,W]
  ·linarith only[G,T,E,F,b,P,K,N,B,C,H,W]
private theorem uDMr (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase370 i v k r e w g a c x D h)
 (W:256≤h) : 0≤uyJ.value i v k r e g c x D:=by
 obtain ⟨B,b,V,d,C,f,j,L,E,M,F,N,l⟩:=T
 obtain ⟨Q,m,n,S,o,A,p,q,s,t,u,G,O,P,y⟩:=U
 have H:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,B,F,N,S,A,G,O,P,H,C,L,E]
 ·linarith only[K,B,F,Q,A,G,O,P,H,C,L,E,M]
 ·linarith only[K,B,F,N,Q,A,V,G,H,C,L,E,M]
 ·linarith only[K,B,F,N,S,A,G,O,P,H,C,E,M]
theorem uB9Q (height:256≤h) : uyJ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMo base cur height
 ·exact uDMp base cur height
 ·exact uDMq base cur height
 ·exact uDMr base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxl : EdgeRate70 :=⟨32718,215216,-247934,-147038,32718,-300000,98026,0,73519,16359⟩
private theorem uDOn (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase070 i v k r e w g a c x D h)
 (s:256≤h) : 0≤uxl.value i v k r e g c x D:=by
 obtain ⟨U,q,P,t,C,d,n,S,u,E,H,V,N⟩:=o
 obtain ⟨F,W,Q,A,y,z,T,B,K,L⟩:=p
 have M:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 obtain O|O:=lt_or_ge D 0
 ·obtain L|L|L:=L
  ·linarith only[O,L]
  ·obtain Q|Q:=Q
   ·linarith only[G,H,V,F,Q,P,L,M,C,n,S,E]
   ·linarith only[G,U,H,V,F,Q,P,L,M,C,S,E]
  ·obtain f|f:=lt_or_ge ((r-e)/2) 0
   ·linarith only[f,N,C,d]
   ·obtain A|A:=A
    ·obtain B|B|B|B:=B
     ·linarith only[G,H,F,W,A,B,L,M,C,d,E]
     ·linarith only[B,L,M]
     ·linarith only[G,f,H,V,N,F,W,A,B,M,C,E]
     ·linarith only[G,f,V,N,F,W,A,B,L,M,C,E]
    ·obtain j|j:=lt_or_ge ((r-e)/2) 1
     ·linarith only[j,N,A,C]
     ·obtain B|B|B|B:=B
      ·linarith only[G,U,H,F,W,A,P,B,L,M,C,E]
      ·linarith only[B,L,M]
      ·linarith only[G,j,U,H,V,N,F,A,P,B,M,E]
      ·linarith only[G,j,U,V,N,F,A,P,B,L,M,E]
 ·obtain b|b:=lt_or_ge ((r-e)/2) 0
  ·linarith only[b,N,C,d]
  ·obtain K|K|K:=K
   ·obtain Q|Q:=Q
    ·linarith only[G,O,H,F,Q,P,K,M,C,n,S,E]
    ·linarith only[G,O,U,H,F,Q,P,K,M,C,S,E]
   ·linarith only[G,O,U,H,F,W,P,K,M,C,d,E]
   ·obtain l|l:=lt_or_ge k 1
    ·obtain A|A:=A
     ·obtain T|T|T|T:=T
      ·linarith only[G,O,H,F,A,T,K,C,S,E]
      ·linarith only[G,O,b,H,N,F,A,T,K,S,E]
      ·linarith only[G,O,q,H,F,T,P,K,C,S,E]
      ·linarith only[G,O,b,l,H,N,F,A,T,K,S,E]
     ·linarith only[l,A,K]
    ·obtain A|A:=A
     ·linarith only[G,O,b,l,U,H,N,F,A,C,E]
     ·obtain m|m:=lt_or_ge ((r-e)/2) 1
      ·linarith only[m,N,A,C]
      ·linarith only[G,O,m,U,H,N,F,P,K,C,S,E]
private theorem uDOo (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256≤h) : 0≤uxl.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDOp (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase270 i v k r e w g a c x D h)
 (t:256≤h) : 0≤uxl.value i v k r e g c x D:=by
 obtain ⟨W,b,O,u,E,d,y,F,p,l,G,z,N⟩:=q
 obtain ⟨m,o,S,P,A,Ua,Ub,Uc,Ud,Ue,Uf,H,f,Q,B,Ug,Uh,K⟩:=s
 have C:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 ·linarith only[U,N,E,d]
 ·obtain Q|Q:=Q
  ·obtain K|K|K|K:=K
   ·obtain A|A|A:=A
    ·obtain n|n:=lt_or_ge k 1
     ·obtain B|B:=B
      ·obtain M|M:=lt_or_ge e 1
       ·linarith only[L,M,G,P,A,H,Q,B,C,d,F]
       ·obtain T|T:=lt_or_ge i 1
        ·linarith only[U,n,M,T,b,N,H,F]
        ·obtain V|V:=lt_or_ge k 0
         ·linarith only[U,M,V,b,N,O,H,F]
         ·linarith only[L,U,T,V,G,N,P,A,Q,B,C,E]
      ·linarith only[L,n,G,P,A,O,H,Q,B,C,E,F]
     ·obtain B|B:=B
      ·linarith only[L,U,n,W,G,N,P,A,Q,B,C,E]
      ·obtain M|M:=lt_or_ge ((r-e)/2) 1
       ·linarith only[M,N,B,E]
       ·linarith only[L,M,W,G,N,P,A,O,H,Q,C,E,F]
    ·linarith only[A,K,C]
    ·linarith only[L,W,G,A,O,H,f,K,C,E,d,F]
   ·obtain j|j:=lt_or_ge k 1
    ·obtain S|S:=S
     ·obtain A|A|A:=A
      ·obtain M|M:=lt_or_ge e 1
       ·linarith only[L,M,G,o,P,A,H,Q,C,d,F]
       ·obtain T|T:=lt_or_ge i 1
        ·linarith only[U,j,M,T,b,N,H,F]
        ·obtain V|V:=lt_or_ge k 0
         ·linarith only[U,M,V,b,N,O,H,F]
         ·linarith only[L,U,T,V,G,N,P,A,O,Q,C,E]
      ·linarith only[S,A,C]
      ·linarith only[L,j,G,S,A,O,H,f,C,E,d,F]
     ·obtain B|B:=B
      ·obtain M|M:=lt_or_ge e 1
       ·linarith only[L,M,G,S,P,H,B,K,C,d,F]
       ·obtain T|T:=lt_or_ge i 1
        ·linarith only[U,j,M,T,b,N,H,F]
        ·obtain V|V:=lt_or_ge k 0
         ·linarith only[U,M,V,b,N,O,H,F]
         ·linarith only[L,U,T,V,G,N,S,P,B,K,C,E]
      ·linarith only[L,j,G,S,P,O,H,B,K,C,E,F]
    ·obtain S|S:=S
     ·obtain A|A|A:=A
      ·obtain B|B:=B
       ·linarith only[L,U,j,W,G,N,P,A,Q,B,C,E]
       ·obtain T|T:=lt_or_ge ((r-e)/2) 1
        ·linarith only[T,N,B,E]
        ·linarith only[L,T,W,G,N,P,A,O,H,Q,C,E,F]
      ·linarith only[S,A,C]
      ·linarith only[L,W,G,S,A,O,H,f,C,E,d,F]
     ·obtain B|B:=B
      ·linarith only[L,U,j,W,G,N,S,P,B,K,C,E]
      ·obtain M|M:=lt_or_ge ((r-e)/2) 1
       ·linarith only[M,N,B,E]
       ·linarith only[L,M,W,G,N,S,P,O,H,K,C,E,F]
   ·clear * - b G m O H Q K C E F p l L; omega
   ·linarith only[L,W,G,m,O,H,Q,K,C,E,F,l]
  ·obtain K|K|K|K:=K
   ·linarith only[L,G,o,P,O,H,f,Q,K,C,E,F]
   ·linarith only[L,G,o,P,O,H,f,Q,K,C,E,F]
   ·linarith only[L,b,G,m,O,H,f,K,C,E,F,p,l]
   ·linarith only[L,W,G,m,O,H,f,K,C,E,F,l]
private theorem uDOq (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase370 i v k r e w g a c x D h)
 (d:256≤h) : 0≤uxl.value i v k r e g c x D:=by
 obtain ⟨f,O,B,j,F,l,m,G,C,L,H,P,n⟩:=W
 obtain ⟨M,o,p,V,q,A,s,t,u,y,z,E,Q,S,Ua⟩:=b
 have N:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,H,P,V,A,B,E,Q,S,N,F,G,C]
 ·linarith only[K,H,M,A,B,E,Q,S,N,F,G,C,L]
 ·obtain T|T:=lt_or_ge r 717
  ·linarith only[T,O,M,A,B,E,N,G,C]
  ·obtain U|U:=lt_or_ge D (-256)
   ·linarith only[K,U,O,H,P,M,A,B,E,F,G,C,L]
   ·linarith only[K,T,U,O,H,M,A,B,E,F,G,C,L]
 ·linarith only[K,H,P,V,A,B,E,Q,S,N,F,C,L]
theorem uBUP (height:256≤h) : uxl.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOn base cur height
 ·exact uDOo base cur height
 ·exact uDOp base cur height
 ·exact uDOq base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost15x70

section ProofsTEdgeCost12x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMc (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=128) : 0≤uyG.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,d,m,f,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have S:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,L,M,d]
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·linarith only[H,O,N,E,b,W,G,S,M,m,f,C]
   ·linarith only[H,K,O,N,E,b,W,G,S,M,f,C]
  ·obtain B|B|B|B:=B
   ·linarith only[H,K,O,E,V,W,B,G,S,M,d,C]
   ·linarith only[B,G,S]
   ·obtain P|P:=lt_or_ge k 385
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·linarith only[H,K,O,N,E,V,A,F,B,M,C]
      ·linarith only[H,T,K,O,N,L,E,V,A,F,B,C]
      ·linarith only[H,K,O,N,E,V,A,F,B,M,C]
      ·linarith only[H,T,K,O,N,L,E,A,F,B,C]
     ·linarith only[P,A,B,S]
    ·obtain A|A:=A
     ·linarith only[H,T,P,K,O,N,L,E,A,S,M,C]
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·linarith only[Q,L,A,M]
      ·linarith only[H,Q,K,O,N,L,E,A,W,B,C]
   ·obtain P|P:=lt_or_ge k 129
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·linarith only[H,K,N,E,V,A,F,B,G,M,C]
      ·linarith only[H,T,K,N,L,E,V,A,F,B,G,C]
      ·linarith only[H,K,N,E,V,A,F,B,G,M,C]
      ·linarith only[H,T,K,N,L,E,A,F,B,G,C]
     ·linarith only[P,A,G,S]
    ·obtain A|A:=A
     ·linarith only[H,T,P,K,N,L,E,A,B,S,M,C]
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·linarith only[Q,L,A,M]
      ·linarith only[H,Q,K,N,L,E,A,W,B,G,C]
  ·obtain U|U|U:=U
   ·obtain P|P:=lt_or_ge k 1
    ·linarith only[H,T,P,K,O,L,E,G,U,d,f,C]
    ·obtain A|A:=A
     ·linarith only[H,T,P,K,O,L,E,A,U,M,C]
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·linarith only[Q,L,A,M]
      ·linarith only[H,Q,K,O,L,E,A,W,G,U,C]
   ·linarith only[G,U,S]
   ·linarith only[G,U,S]
private theorem uDMd (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128) : 0≤uyG.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDMe (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (o:h=128) : 0≤uyG.value i v k r e g c x D:=by
 obtain ⟨K,p,M,n,f,Q,q,C,j,S,E,s,b⟩:=l
 obtain ⟨U,F,t,P,B,u,y,z,Ua,Ub,Uc,G,N,O,T,Ud,Ue,A⟩:=m
 have L:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 obtain V|V:=lt_or_ge r 199
 ·obtain d|d:=lt_or_ge w 132
  ·obtain O|O:=O
   ·obtain A|A|A|A:=A
    ·obtain B|B|B:=B
     ·obtain T|T:=T
      ·linarith only[H,K,E,F,P,B,G,N,T,Q,C]
      ·linarith only[H,K,E,F,P,B,M,G,O,T,C]
     ·linarith only[B,A,L]
     ·linarith only[H,K,E,F,B,M,G,N,A,L,Q,C]
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·linarith only[W,b,f,Q]
     ·obtain B|B|B:=B
      ·linarith only[H,W,K,E,b,F,P,B,G,N,O,C]
      ·linarith only[H,W,K,E,b,F,P,B,G,A,Q,C]
      ·linarith only[H,K,E,F,B,M,G,N,A,L,Q,C]
    ·linarith only[H,K,E,U,F,M,G,O,A,L,C,j,S]
    ·linarith only[H,K,E,U,F,G,O,A,L,f,C,S]
   ·obtain A|A|A|A:=A
    ·linarith only[H,K,E,F,P,M,G,N,O,A,L,C]
    ·linarith only[H,K,E,F,P,M,G,N,O,A,L,C]
    ·linarith only[V,d,U,A,L,j]
    ·linarith only[H,V,E,U,F,M,G,N,A,L,C,S]
  ·linarith only[H,d,E,F,P,M,G,N,n,L,C,S]
 ·linarith only[H,V,K,E,F,P,M,G,N,L,C,S]
private theorem uDMf (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (n:h=128) : 0≤uyG.value i v k r e g c x D:=by
 obtain ⟨K,f,S,T,o,p,q,E,F,U,G,L,s⟩:=j
 obtain ⟨Q,M,O,P,t,A,u,y,z,Ua,Ub,B,V,m,N⟩:=l
 have C:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,K,G,L,M,P,A,B,V,C,T,E,F]
 ·linarith only[H,K,G,Q,M,A,B,V,C,T,E,F,U]
 ·obtain W|W:=lt_or_ge r 358
  ·linarith only[W,f,Q,A,S,B,C,E,F]
  ·obtain b|b:=lt_or_ge i 1
   ·obtain d|d:=lt_or_ge r 359
    ·linarith only[b,d,f,Q,A,B,C,E,F]
    ·obtain N|N:=N
     ·obtain O|O:=O
      ·linarith only[H,K,G,L,M,O,P,A,B,N,C,E,F]
      ·linarith only[H,d,K,G,L,M,O,P,B,N,C,E,F]
     ·linarith only[H,K,G,L,Q,M,A,S,B,N,C,E,U]
   ·linarith only[H,W,b,G,L,M,P,A,S,B,C,E,F]
 ·linarith only[H,K,G,L,P,A,B,V,m,C,T,F,U]
theorem uB9N (height:h=128) : uyG.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMc base cur height
 ·exact uDMd base cur height
 ·exact uDMe base cur height
 ·exact uDMf base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvD : EdgeRate70 :=⟨10934,71711,-82645,-49074,10934,-100000,32716,10934,24537,5467⟩
private theorem uDOX (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (p:h=128) : 0≤uvD.value i v k r e g c x D:=by
 obtain ⟨U,n,P,q,C,j,o,Q,s,E,L,V,H⟩:=l
 obtain ⟨F,d,W,A,t,u,O,M,B,K⟩:=m
 have N:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,H,C,j]
 ·obtain B|B|B:=B
  ·obtain W|W:=W
   ·linarith only[G,L,V,F,W,P,B,N,C,o,Q,E]
   ·linarith only[G,U,L,V,F,W,P,B,N,C,Q,E]
  ·obtain M|M|M|M:=M
   ·linarith only[G,U,L,F,d,P,M,B,N,C,j,E]
   ·linarith only[M,B,N]
   ·obtain A|A:=A
    ·linarith only[G,S,L,V,H,F,d,A,M,N,C,E]
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·linarith only[T,H,A,C]
     ·linarith only[G,T,U,L,V,H,F,A,P,M,N,E]
   ·obtain A|A:=A
    ·linarith only[G,S,V,H,F,d,A,M,B,N,C,E]
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·linarith only[T,H,A,C]
     ·linarith only[G,T,U,V,H,F,A,P,M,B,N,E]
  ·obtain K|K|K:=K
   ·obtain b|b:=lt_or_ge k 1
    ·obtain A|A:=A
     ·obtain O|O|O|O:=O
      ·linarith only[G,L,F,A,O,B,K,C,Q,E]
      ·linarith only[G,S,L,H,F,A,O,B,K,Q,E]
      ·linarith only[G,n,L,F,O,P,B,K,C,Q,E]
      ·linarith only[G,S,b,L,H,F,A,O,B,K,Q,E]
     ·linarith only[b,A,B]
    ·obtain A|A:=A
     ·linarith only[G,S,b,U,L,H,F,A,K,C,E]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,H,A,C]
      ·linarith only[G,f,U,L,H,F,P,B,K,C,Q,E]
   ·linarith only[B,K,N]
   ·linarith only[B,K,N]
private theorem uDOY (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128) : 0≤uvD.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDOZ (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (q:h=128) : 0≤uvD.value i v k r e g c x D:=by
 obtain ⟨U,o,O,s,L,T,t,C,p,d,E,u,Q⟩:=m
 obtain ⟨l,V,H,P,A,y,z,Ua,Ub,Uc,Ud,F,S,B,K,Ue,Uf,M⟩:=n
 have N:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·linarith only[W,Q,L,T]
 ·obtain f|f:=lt_or_ge w 134
  ·obtain M|M|M|M:=M
   ·obtain B|B:=B
    ·obtain A|A|A:=A
     ·obtain K|K:=K
      ·linarith only[G,W,E,Q,P,A,F,B,K,T,C]
      ·obtain j|j:=lt_or_ge ((r-e)/2) 1
       ·linarith only[j,Q,K,L]
       ·linarith only[G,j,E,Q,V,P,A,F,B,L,C]
     ·linarith only[A,M,N]
     ·linarith only[G,U,E,A,O,F,S,M,N,L,T,C]
    ·linarith only[G,E,V,P,O,F,S,B,M,N,L,C]
   ·obtain K|K:=K
    ·obtain H|H:=H
     ·obtain B|B:=B
      ·obtain A|A|A:=A
       ·linarith only[G,W,E,Q,P,A,F,B,K,T,C]
       ·linarith only[H,A,N]
       ·linarith only[G,E,H,A,O,F,S,K,N,L,T,C]
      ·linarith only[G,E,H,P,O,F,S,B,K,N,L,C]
     ·linarith only[G,W,E,Q,H,P,F,K,M,T,C]
    ·obtain b|b:=lt_or_ge ((r-e)/2) 1
     ·linarith only[b,Q,K,L]
     ·obtain H|H:=H
      ·obtain B|B:=B
       ·obtain A|A|A:=A
        ·linarith only[G,b,U,E,Q,V,P,A,O,F,B,C]
        ·linarith only[H,A,N]
        ·linarith only[G,U,E,H,A,O,F,S,K,N,L,C]
       ·linarith only[G,E,V,H,P,O,F,S,B,N,L,C]
      ·linarith only[G,b,U,E,Q,V,H,P,O,F,M,C]
   ·linarith only[G,f,E,l,O,F,S,M,N,L,C,p,d]
   ·linarith only[G,U,E,l,O,F,S,M,N,L,C,d]
  ·linarith only[G,f,o,E,P,O,F,S,N,L,C,d]
private theorem uDOa (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (q:h=128) : 0≤uvD.value i v k r e g c x D:=by
 obtain ⟨p,P,C,s,K,t,u,E,F,Q,L,N,b⟩:=n
 obtain ⟨S,y,U,O,z,B,Ua,Ub,Uc,Ud,A,G,V,W,Ue⟩:=o
 have H:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 obtain B|B|B|B:=B
 ·linarith only[M,L,N,O,B,C,G,V,W,H,K,E,F]
 ·linarith only[M,L,S,B,C,G,V,W,H,K,E,F,Q]
 ·obtain d|d:=lt_or_ge ((r-e)/2) 180
  ·obtain T|T:=lt_or_ge r 359
   ·obtain f|f:=lt_or_ge i 1
    ·linarith only[T,f,P,S,B,G,H,E,F]
    ·obtain A|A|A|A:=A
     ·linarith only[M,P,L,N,O,B,C,A,G,H,K,E,F]
     ·linarith only[M,L,S,C,A,G,V,W,H,K,E,F,Q]
     ·linarith only[M,P,L,N,S,C,A,G,H,K,E,F,Q]
     ·obtain j|j:=lt_or_ge w 667
      ·obtain l|l:=lt_or_ge ((r-e)/2) 179
       ·linarith only[l,P,b,S,B,C,G,H,K,E,F]
       ·linarith only[M,T,f,j,l,L,N,b,O,C,A,G,F,Q]
      ·linarith only[T,j,P,B,C,H,E]
   ·obtain A|A|A|A:=A
    ·linarith only[M,P,L,N,O,B,C,A,G,H,K,E,F]
    ·linarith only[M,T,L,C,A,G,V,W,K,E,F,Q]
    ·linarith only[M,T,L,N,S,C,A,G,H,K,E,F,Q]
    ·obtain m|m:=lt_or_ge v 1
     ·obtain U|U:=U
      ·linarith only[M,P,L,N,U,O,B,C,G,H,K,E,F]
      ·linarith only[M,T,m,L,N,U,O,A,H,K,E]
     ·linarith only[d,m,b,S,B,C,G,H,K,E,F]
  ·linarith only[M,d,p,L,N,b,O,B,C,G,H,K,E,F]
 ·linarith only[M,L,N,O,B,C,G,V,W,H,K,F,Q]
theorem uApX (height:h=128) : uvD.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOX base cur height
 ·exact uDOY base cur height
 ·exact uDOZ base cur height
 ·exact uDOa base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxj : EdgeRate70 :=⟨10310,67572,-77881,-46395,100000,-94498,30930,100000,23198,5155⟩
private theorem uDOb (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=128) : 0≤uxj.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,U,b,A,s,t,F,B,G,V⟩:=l
 have S:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,L,M,f]
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·linarith only[H,O,N,E,b,W,G,S,M,m,d,C]
   ·linarith only[H,K,O,N,E,b,W,G,S,M,d,C]
  ·obtain B|B|B|B:=B
   ·linarith only[H,K,O,E,U,W,B,G,S,M,f,C]
   ·linarith only[B,G,S]
   ·obtain P|P:=lt_or_ge k 385
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·linarith only[H,K,O,N,E,U,A,F,B,M,C]
      ·linarith only[H,T,K,O,N,L,E,U,A,F,B,C]
      ·linarith only[H,K,O,N,E,U,A,F,B,M,C]
      ·linarith only[H,T,K,O,N,L,E,U,A,F,B,C]
     ·linarith only[P,A,B,S]
    ·obtain A|A:=A
     ·linarith only[H,T,P,K,O,N,L,E,A,S,M,C]
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·linarith only[Q,L,A,M]
      ·linarith only[H,Q,K,O,N,L,E,A,W,B,C]
   ·obtain P|P:=lt_or_ge k 129
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·linarith only[H,K,N,E,U,A,F,B,G,M,C]
      ·linarith only[H,T,K,N,L,E,U,A,F,B,G,C]
      ·linarith only[H,K,N,E,U,A,F,B,G,M,C]
      ·linarith only[H,T,K,N,L,E,U,A,F,B,G,C]
     ·linarith only[P,A,G,S]
    ·obtain A|A:=A
     ·linarith only[H,T,P,K,N,L,E,A,B,S,M,C]
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·linarith only[Q,L,A,M]
      ·linarith only[H,Q,K,N,L,E,A,W,B,G,C]
  ·obtain V|V|V:=V
   ·obtain P|P:=lt_or_ge k 1
    ·linarith only[H,T,P,K,O,L,E,G,V,f,d,C]
    ·obtain A|A:=A
     ·linarith only[H,T,P,K,O,L,E,A,V,M,C]
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·linarith only[Q,L,A,M]
      ·linarith only[H,Q,K,O,L,E,A,W,G,V,d,C]
   ·linarith only[G,V,S]
   ·linarith only[G,V,S]
private theorem uDOc (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128) : 0≤uxj.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDOd (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (l:h=128) : 0≤uxj.value i v k r e g c x D:=by
 obtain ⟨C,m,N,n,b,Q,o,E,d,T,F,p,W⟩:=f
 obtain ⟨U,G,q,P,B,s,t,u,y,z,Ua,H,O,M,S,Ub,Uc,A⟩:=j
 have K:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 obtain M|M:=M
 ·obtain A|A|A|A:=A
  ·obtain B|B|B:=B
   ·obtain S|S:=S
    ·linarith only[L,C,F,G,P,B,H,O,S,K,Q,E]
    ·linarith only[L,C,F,G,P,B,N,H,M,S,K,E]
   ·linarith only[B,A,K]
   ·linarith only[L,C,F,G,B,H,O,A,K,b,Q,E]
  ·obtain V|V:=lt_or_ge ((r-e)/2) 0
   ·linarith only[V,W,b,Q]
   ·obtain B|B|B:=B
    ·linarith only[L,V,C,F,W,G,P,B,H,O,M,K,E]
    ·linarith only[L,V,C,F,W,G,P,B,H,A,Q,E]
    ·linarith only[L,C,F,G,B,N,H,O,A,K,Q,E]
  ·linarith only[L,C,F,U,G,N,H,M,A,K,E,d,T]
  ·linarith only[L,C,F,U,G,N,H,M,A,K,E,T]
 ·obtain A|A|A|A:=A
  ·linarith only[L,C,F,G,P,N,H,O,M,A,K,E]
  ·linarith only[L,C,F,G,P,N,H,O,M,A,K,E]
  ·linarith only[L,C,F,U,G,N,H,O,A,K,E,d,T]
  ·linarith only[L,C,F,U,G,N,H,O,A,K,E,T]
private theorem uDOe (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (s:h=128) : 0≤uxj.value i v k r e g c x D:=by
 obtain ⟨K,f,j,T,l,t,u,E,F,O,G,L,m⟩:=p
 obtain ⟨P,Q,U,S,y,A,z,Ua,Ub,Uc,M,B,W,n,V⟩:=q
 have C:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,K,G,L,S,A,B,W,n,C,T,E,F]
 ·linarith only[H,K,G,P,A,B,W,n,C,T,E,F,O]
 ·obtain b|b:=lt_or_ge r 358
  ·linarith only[b,f,P,A,j,B,C,E,F]
  ·obtain o|o:=lt_or_ge i 1
   ·obtain N|N:=lt_or_ge r 359
    ·linarith only[o,N,f,P,A,B,C,E,F]
    ·obtain M|M|M|M:=M
     ·linarith only[H,K,G,L,Q,S,A,M,B,C,l,E,F]
     ·linarith only[H,N,K,G,P,Q,A,M,B,W,E,F,O]
     ·linarith only[H,K,G,L,P,Q,M,B,C,l,E,F,O]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 180
      ·obtain U|U:=U
       ·linarith only[H,K,G,L,Q,U,S,A,j,B,C,E,F]
       ·obtain V|V:=V
        ·linarith only[H,N,d,K,G,L,m,U,S,M,V,C,E]
        ·linarith only[H,d,K,G,L,m,P,A,B,V,C,l,E,O]
      ·linarith only[H,d,K,G,L,m,Q,S,A,B,C,T,E,F]
   ·obtain N|N:=lt_or_ge k 332
    ·linarith only[H,b,N,f,G,L,P,B,C,T,E,F,O]
    ·linarith only[H,b,o,N,G,L,Q,A,j,B,C,F,O]
 ·linarith only[H,K,G,L,S,A,B,W,n,C,T,F,O]
theorem uBUN (height:h=128) : uxj.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOb base cur height
 ·exact uDOc base cur height
 ·exact uDOd base cur height
 ·exact uDOe base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost12x70
