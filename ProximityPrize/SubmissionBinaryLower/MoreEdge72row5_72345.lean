import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsMoreEdge72row5_72345
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur2 : EdgeRate70 :=⟨1039,6481,-7519,-4577,1039,-9560,3052,14000,2288,520⟩
private theorem uDPJ (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (p:h=16) : 0≤ur2.value i v k r e g c x D:=by
 obtain ⟨U,m,Q,q,H,n,o,S,s,C,L,V,E⟩:=j
 obtain ⟨F,d,W,A,t,u,O,M,B,K⟩:=l
 have N:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,E,H,n]
 ·obtain B|B|B:=B
  ·obtain W|W:=W
   ·linarith only[G,L,V,F,W,Q,B,N,H,o,S,C]
   ·linarith only[G,U,L,V,F,W,Q,B,N,H,S,C]
  ·obtain M|M|M|M:=M
   ·linarith only[G,P,U,L,E,F,d,Q,M,B,N,H,C]
   ·linarith only[M,B,N]
   ·obtain A|A:=A
    ·linarith only[G,P,L,V,E,F,d,A,M,N,H,C]
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·linarith only[T,E,A,H]
     ·linarith only[G,T,U,L,V,E,F,A,Q,M,N,C]
   ·obtain A|A:=A
    ·linarith only[G,P,V,E,F,d,A,M,B,N,H,C]
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·linarith only[T,E,A,H]
     ·linarith only[G,T,U,V,E,F,A,Q,M,B,N,C]
  ·obtain K|K|K:=K
   ·obtain b|b:=lt_or_ge k 1
    ·obtain A|A:=A
     ·obtain O|O|O|O:=O
      ·linarith only[G,L,F,A,O,B,K,H,S,C]
      ·linarith only[G,P,L,E,F,A,O,B,K,S,C]
      ·linarith only[G,m,L,F,O,Q,B,K,H,S,C]
      ·linarith only[G,P,b,L,E,F,A,O,B,K,S,C]
     ·linarith only[b,A,B]
    ·obtain A|A:=A
     ·linarith only[G,P,b,U,L,E,F,A,K,H,C]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,E,A,H]
      ·linarith only[G,f,U,L,E,F,A,Q,B,K,S,C]
   ·linarith only[B,K,N]
   ·linarith only[B,K,N]
private theorem uDPK (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0≤ur2.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDPL (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (m:h=16) : 0≤ur2.value i v k r e g c x D:=by
 obtain ⟨U,f,N,Q,j,T,n,E,l,V,F,o,p⟩:=b
 obtain ⟨W,L,P,O,A,q,s,t,u,y,z,G,S,H,B,Ua,Ub,M⟩:=d
 have C:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear * - hn;omega
 obtain M|M|M|M:=M
 ·obtain A|A|A:=A
  ·obtain H|H:=H
   ·obtain B|B:=B
    ·linarith only[K,F,L,O,A,G,H,B,C,T,E]
    ·linarith only[K,F,L,O,A,G,H,B,C,j,E]
   ·linarith only[K,F,L,O,A,N,G,S,H,Q,C,E]
  ·linarith only[A,M,C]
  ·linarith only[K,F,L,A,N,G,S,Q,M,C,T,E]
 ·obtain P|P:=P
  ·obtain A|A|A:=A
   ·obtain H|H:=H
    ·obtain B|B:=B
     ·linarith only[K,F,L,O,A,G,H,B,C,T,E]
     ·linarith only[K,U,F,L,O,A,N,G,H,B,C,E]
    ·linarith only[K,F,L,O,A,N,G,S,H,Q,C,E]
   ·linarith only[P,A,C]
   ·linarith only[K,F,L,P,A,N,G,S,Q,C,T,E]
  ·obtain B|B:=B
   ·linarith only[K,F,L,P,O,G,B,M,C,T,E]
   ·linarith only[K,U,F,L,P,O,N,G,B,M,C,E]
 ·linarith only[K,f,F,W,N,G,S,Q,M,C,E,l,V]
 ·linarith only[K,F,W,L,N,G,S,Q,M,C,E,V]
private theorem uDPM (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (u:h=16) : 0≤ur2.value i v k r e g c x D:=by
 obtain ⟨s,S,H,T,t,y,z,G,M,U,B,K,d⟩:=p
 obtain ⟨W,l,N,O,Ua,C,Ub,Uc,Ud,Ue,A,L,f,o,b⟩:=q
 have E:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear * - hn;omega
 obtain C|C|C|C:=C
 ·linarith only[F,B,K,O,C,H,L,f,o,E,T,G,M]
 ·linarith only[F,S,B,W,C,H,L,f,E,T,G,M,U]
 ·obtain P|P:=lt_or_ge r 45
  ·linarith only[P,S,W,C,H,L,E,G,M]
  ·obtain Q|Q:=lt_or_ge e 1
   ·obtain m|m:=lt_or_ge ((r-e)/2) 23
    ·linarith only[P,Q,m,d]
    ·obtain A|A|A|A:=A
     ·linarith only[F,S,B,K,O,C,H,A,L,E,T,G,M]
     ·linarith only[F,P,B,l,C,H,A,L,E,T,G,M,U]
     ·linarith only[F,P,B,K,W,H,A,L,E,T,G,M,U]
     ·obtain N|N:=N
      ·linarith only[F,S,B,K,N,O,C,H,L,E,T,G,M]
      ·linarith only[F,m,B,K,d,l,N,O,A,E,T,G]
   ·obtain A|A|A|A:=A
    ·linarith only[F,Q,S,B,K,O,C,H,A,L,E,G,M]
    ·linarith only[F,P,Q,B,C,H,A,L,f,E,G,M,U]
    ·linarith only[F,P,Q,B,K,W,H,A,L,E,G,M,U]
    ·obtain N|N:=N
     ·linarith only[F,Q,S,B,K,N,O,C,H,L,E,G,M]
     ·obtain j|j:=lt_or_ge k 42
      ·obtain n|n:=lt_or_ge i 1
       ·linarith only[F,P,Q,j,n,S,B,K,N,O,A,G]
       ·obtain V|V:=lt_or_ge k 41
        ·linarith only[F,P,Q,V,S,B,K,N,O,H,A,G]
        ·linarith only[F,P,Q,n,V,B,K,N,O,H,E]
      ·obtain b|b:=b
       ·linarith only[F,P,Q,j,s,B,K,C,L,b,E,M,U]
       ·obtain V|V:=lt_or_ge ((r-e)/2) 23
        ·linarith only[j,V,d,W,C,L,b,E,t]
        ·linarith only[F,Q,V,B,K,d,l,N,O,A,E,G]
 ·linarith only[F,B,K,O,C,H,L,f,o,E,T,M,U]
theorem uAR6 (height:h=16) : ur2.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPJ base cur height
 ·exact uDPK base cur height
 ·exact uDPL base cur height
 ·exact uDPM base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row5_72345

section ProofsTEdgeCost4x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDM4 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16) : 0≤uyM.value i v k r e g c x D:=by
 obtain ⟨H,o,V,p,M,f,m,d,q,C,K,N,L⟩:=j
 obtain ⟨E,W,b,A,s,t,O,B,F,P⟩:=l
 have Q:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,L,M,f]
 ·obtain F|F|F:=F
  ·obtain b|b:=b
   ·linarith only[G,K,N,E,b,V,F,Q,M,m,d,C]
   ·linarith only[G,H,K,N,E,b,V,F,Q,M,d,C]
  ·obtain B|B|B|B:=B
   ·linarith only[G,S,H,K,L,E,W,V,B,F,Q,M,C]
   ·linarith only[B,F,Q]
   ·obtain T|T:=lt_or_ge k 49
    ·obtain A|A:=A
     ·obtain O|O|O|O:=O
      ·linarith only[G,H,K,N,E,W,A,O,B,M,C]
      ·linarith only[G,S,H,K,N,L,E,W,A,O,B,C]
      ·linarith only[G,H,K,N,E,W,A,O,B,M,C]
      ·linarith only[G,S,H,K,N,L,E,A,O,B,C]
     ·linarith only[T,A,B,Q]
    ·obtain A|A:=A
     ·linarith only[G,S,T,H,K,N,L,E,A,Q,M,C]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,L,A,M]
      ·linarith only[G,U,H,K,N,L,E,A,V,B,C]
   ·linarith only[G,S,H,N,L,E,W,V,B,F,Q,M,C]
  ·obtain P|P|P:=P
   ·obtain T|T:=lt_or_ge k 1
    ·linarith only[G,S,T,H,K,L,E,F,P,f,d,C]
    ·obtain A|A:=A
     ·linarith only[G,S,T,H,K,L,E,A,P,M,C]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,L,A,M]
      ·linarith only[G,U,H,K,L,E,A,V,F,P,C]
   ·linarith only[F,P,Q]
   ·linarith only[F,P,Q]
private theorem uDM5 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0≤uyM.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDM6 (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (j:h=16) : 0≤uyM.value i v k r e g c x D:=by
 obtain ⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain ⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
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
private theorem uDM7 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=16) : 0≤uyM.value i v k r e g c x D:=by
 obtain ⟨E,m,n,T,p,q,s,F,M,O,B,K,f⟩:=j
 obtain ⟨U,P,Q,S,t,A,u,y,z,Ua,G,L,V,b,N⟩:=l
 have H:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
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
theorem uB9U (height:h=16) : uyM.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDM4 base cur height
 ·exact uDM5 base cur height
 ·exact uDM6 base cur height
 ·exact uDM7 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur1 : EdgeRate70 :=⟨798,5101,-5899,-3591,6665,-7143,2394,11000,1796,399⟩
private theorem uDPF (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16) : 0≤ur1.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,L,M,f]
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·linarith only[H,O,N,E,b,W,G,T,M,m,d,C]
   ·linarith only[H,K,O,N,E,b,W,G,T,M,d,C]
  ·obtain B|B|B|B:=B
   ·linarith only[H,P,K,O,L,E,V,W,B,G,T,M,C]
   ·linarith only[B,G,T]
   ·obtain Q|Q:=lt_or_ge k 49
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·linarith only[H,K,O,N,E,V,A,F,B,M,C]
      ·linarith only[H,P,K,O,N,L,E,V,A,F,B,C]
      ·linarith only[H,K,O,N,E,V,A,F,B,M,C]
      ·linarith only[H,P,K,O,N,L,E,A,F,B,C]
     ·linarith only[Q,A,B,T]
    ·obtain A|A:=A
     ·linarith only[H,P,Q,K,O,N,L,E,A,T,M,C]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,O,N,L,E,A,W,B,C]
   ·obtain Q|Q:=lt_or_ge k 17
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·linarith only[H,K,N,E,V,A,F,B,G,M,C]
      ·linarith only[H,P,K,N,L,E,V,A,F,B,G,C]
      ·linarith only[H,K,N,E,V,A,F,B,G,M,C]
      ·linarith only[H,P,K,N,L,E,A,F,B,G,C]
     ·linarith only[Q,A,G,T]
    ·obtain A|A:=A
     ·linarith only[H,P,Q,K,N,L,E,A,B,T,M,C]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,N,L,E,A,W,B,G,C]
  ·obtain U|U|U:=U
   ·obtain Q|Q:=lt_or_ge k 1
    ·linarith only[H,P,Q,K,O,L,E,G,U,f,d,C]
    ·obtain A|A:=A
     ·linarith only[H,P,Q,K,O,L,E,A,U,M,C]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,O,L,E,A,W,G,U,C]
   ·linarith only[G,U,T]
   ·linarith only[G,U,T]
private theorem uDPG (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0≤ur1.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDPH (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (n:h=16) : 0≤ur1.value i v k r e g c x D:=by
 obtain ⟨K,m,Q,b,d,T,o,B,f,U,C,p,q⟩:=j
 obtain ⟨V,L,N,O,E,s,t,u,y,z,Ua,F,S,P,M,Ub,Uc,A⟩:=l
 have G:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 obtain W|W:=lt_or_ge w 18
 ·obtain P|P:=P
  ·obtain A|A|A|A:=A
   ·obtain E|E|E:=E
    ·obtain M|M:=M
     ·linarith only[H,K,C,L,O,E,F,S,M,G,T,B]
     ·linarith only[H,K,C,L,O,E,Q,F,P,M,G,B]
    ·linarith only[E,A,G]
    ·linarith only[H,K,C,L,E,F,S,A,G,d,T,B]
   ·obtain N|N:=N
    ·obtain E|E|E:=E
     ·obtain M|M:=M
      ·linarith only[H,K,C,L,O,E,F,S,M,G,T,B]
      ·linarith only[H,K,C,L,O,E,Q,F,P,M,G,B]
     ·linarith only[N,E,G]
     ·linarith only[H,K,C,L,N,E,Q,F,S,G,T,B]
    ·obtain M|M:=M
     ·linarith only[H,K,C,L,N,O,F,M,A,T,B]
     ·linarith only[H,K,C,L,N,O,Q,F,M,A,B]
   ·linarith only[H,K,C,V,L,F,P,b,A,G,B,f,U]
   ·linarith only[H,K,C,V,L,Q,F,P,A,G,B,U]
  ·obtain A|A|A|A:=A
   ·linarith only[H,K,C,L,O,Q,F,S,P,A,G,B]
   ·obtain N|N:=N
    ·linarith only[H,K,C,L,N,O,Q,F,S,P,G,B]
    ·linarith only[H,K,C,L,N,O,F,P,A,G,d,B]
   ·linarith only[H,W,K,C,V,L,F,S,A,G,B,f,U]
   ·linarith only[H,K,C,V,L,Q,F,S,A,G,B,U]
 ·linarith only[H,W,m,C,O,Q,F,S,b,G,B,U]
private theorem uDPI (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase370 i v k r e w g a c x D h)
 (p:h=16) : 0≤ur1.value i v k r e g c x D:=by
 obtain ⟨G,l,o,M,q,s,t,H,K,O,C,N,b⟩:=m
 obtain ⟨Q,P,U,S,u,B,y,z,Ua,Ub,A,E,f,j,V⟩:=n
 have L:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 obtain B|B|B|B:=B
 ·linarith only[F,G,C,N,S,B,E,f,j,L,M,H,K]
 ·linarith only[F,G,C,Q,B,E,f,j,L,M,H,K,O]
 ·obtain T|T:=lt_or_ge r 45
  ·linarith only[T,l,Q,B,o,E,L,H,K]
  ·obtain W|W:=lt_or_ge ((r-e)/2) 23
   ·obtain A|A|A|A:=A
    ·linarith only[F,G,C,N,P,S,B,A,E,L,M,H,K]
    ·linarith only[F,T,G,C,Q,P,B,A,E,M,H,K,O]
    ·linarith only[F,G,C,N,Q,P,A,E,L,M,H,K,O]
    ·obtain d|d:=lt_or_ge k 42
     ·linarith only[F,T,W,d,l,C,N,b,S,A,E,L,H,K]
     ·obtain V|V:=V
      ·linarith only[F,T,W,d,G,C,N,b,B,E,V,L,K,O]
      ·linarith only[F,W,d,G,C,N,b,Q,B,E,V,L,H,O]
   ·obtain A|A|A|A:=A
    ·linarith only[F,G,C,N,P,S,B,A,E,L,M,H,K]
    ·linarith only[F,T,G,C,Q,P,B,A,E,M,H,K,O]
    ·linarith only[F,G,C,N,Q,P,A,E,L,M,H,K,O]
    ·obtain U|U:=U
     ·linarith only[F,G,C,N,P,U,S,B,E,L,M,H,K]
     ·linarith only[F,W,G,C,N,b,P,U,S,A,L,M,H]
 ·linarith only[F,G,C,N,S,B,E,f,j,L,M,K,O]
theorem uAR5 (height:h=16) : ur1.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPF base cur height
 ·exact uDPG base cur height
 ·exact uDPH base cur height
 ·exact uDPI base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost4x70
