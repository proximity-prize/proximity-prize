import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsMoreEdge72row15_72275
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxm : EdgeRate70 :=⟨758,4986,-5744,-3410,5183,-7000,2274,0,1705,379⟩
private theorem uDOr (Q:EdgeCore70 i v k r e w g a c x D h) (S:EdgeCase070 i v k r e w g a c x D h)
 (W:256≤h) : 0≤uxm.value i v k r e g c x D:=by
 obtain ⟨N,b,F,d,G,T,U,O,f,H,K,P,j⟩:=Q
 obtain ⟨L,V,C,l,m,n,o,B,p,A⟩:=S
 have E:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have M:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain A|A|A:=A
 ·omega
 ·obtain C|C:=C
  ·linarith only[M,K,P,L,C,F,A,E,G,U,O,H]
  ·linarith only[M,N,K,P,L,C,F,A,E,G,O,H]
 ·obtain B|B|B|B:=B
  ·linarith only[M,N,K,L,V,F,B,A,E,G,T,H]
  ·linarith only[B,A,E]
  ·omega
  ·omega
private theorem uDOs (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256≤h) : 0≤uxm.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDOt (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase270 i v k r e w g a c x D h)
 (b:256≤h) : 0≤uxm.value i v k r e g c x D:=by
 obtain ⟨N,d,O,f,E,V,j,F,W,P,G,l,m⟩:=T
 obtain ⟨Q,S,H,n,B,o,p,q,s,t,u,K,L,y,z,Ua,Ub,A⟩:=U
 have C:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·obtain B|B|B:=B
  ·omega
  ·linarith only[B,A,C]
  ·linarith only[M,N,G,S,B,K,L,A,C,E,V,F]
 ·obtain H|H:=H
  ·omega
  ·omega
 ·linarith only[M,N,G,Q,O,K,L,A,C,E,F,W,P]
 ·linarith only[M,G,Q,S,O,K,L,A,C,E,F,P]
private theorem uDOu (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase370 i v k r e w g a c x D h)
 (f:256≤h) : 0≤uxm.value i v k r e g c x D:=by
 obtain ⟨H,T,d,j,B,l,m,N,O,K,C,L,U⟩:=W
 obtain ⟨P,n,o,V,p,A,q,s,t,u,y,M,Q,S,E⟩:=b
 have F:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,H,C,L,V,A,M,Q,S,F,B,N,O]
 ·linarith only[G,H,C,P,A,M,Q,S,F,B,N,O,K]
 ·obtain E|E:=E
  ·have hr:6*g-10*h≤5*r+3*i:=by clear * - N A M O T;omega
   have hk:2*g-r≤2*k+3*i:=by clear * - N M O T;omega
   rcases le_or_gt (1:ℤ) i with lo|lo
   ·linarith only[lo,hr,hk,G,C,L,P,E,F,B,K]
   rcases le_or_gt e (0:ℤ) with low|low
   ·linarith only[low,hr,hk,G,H,C,L,P,E,F,K]
   have rplus:6*g-10*h+1≤5*r:=by clear * - hr lo low B U;omega
   have kplus:2*g-r+1≤2*k:=by clear * - hk lo low B U;omega
   linarith only[rplus,kplus,G,H,C,L,P,E,F,B,K]
  ·linarith only[G,H,C,L,P,A,d,M,E,F,B,N,K]
 ·linarith only[G,H,C,L,V,A,M,Q,S,F,B,O,K]
theorem uBUQ (height:256≤h) : uxm.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOr base cur height
 ·exact uDOs base cur height
 ·exact uDOt base cur height
 ·exact uDOu base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_72275

section ProofsEdgeRefund13x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyU : EdgeRate70 :=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9p (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=128) (W:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨K,o,M,p,L,Q,n,j,q,G,N,U,S⟩:=l
 obtain ⟨F,V,b,O,s,t,u,B,A,C⟩:=m
 have E:0≤h-128 ∧ 0≤128-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain d|d:=lt_or_ge ((r-e)/2) 0
 ·linarith only[d,S,L,Q]
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·linarith only[H,W,N,U,F,b,M,A,E,L,n,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,P,K,N,F,V,M,B,A,E,L,Q,G]
    ·linarith only[B,A,E]
    ·linarith only[H,P,K,N,U,F,V,M,B,E,L,Q,G]
    ·linarith only[H,P,K,U,F,V,M,B,A,E,L,Q,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,d,W,K,N,S,F,O,C,G]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,S,O,L]
      ·linarith only[H,T,W,K,N,S,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[H,P,K,N,U,F,b,M,A,E,L,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,P,K,N,F,V,M,B,A,E,L,Q,G]
    ·linarith only[B,A,E]
    ·linarith only[H,P,K,N,U,F,V,M,B,E,L,Q,G]
    ·linarith only[H,P,K,U,F,V,M,B,A,E,L,Q,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,d,W,K,N,S,F,O,C,G]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,S,O,L]
      ·linarith only[H,T,W,K,N,S,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uB9q (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-128 ∧ 0≤128-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uB9r (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase270 i v k r e w g a c x D h)
 (T:h=128) (M:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨l,m,G,n,C,O,o,H,d,U,K,p,V⟩:=W
 obtain ⟨P,f,q,Q,A,s,t,u,y,z,Ua,j,N,Ub,Uc,Ud,Ue,B⟩:=b
 have E:0≤h-128 ∧ 0≤128-h:=by clear * - T;omega
 have hg:0<g:=by clear * - P T;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,V,C,O]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[L,F,M,K,Q,A,G,N,E,C,O,H]
   ·linarith only[A,B,E]
   ·linarith only[L,F,M,K,A,G,N,B,E,C,O,H]
  ·obtain A|A|A:=A
   ·linarith only[L,F,M,K,Q,A,G,N,E,C,O,H]
   ·linarith only[L,F,S,K,V,f,Q,A,G,B,E,C,H]
   ·linarith only[L,F,M,K,A,G,N,B,E,C,O,H]
  ·linarith only[L,F,M,K,P,G,j,N,B,E,C,H,d,U]
  ·linarith only[L,F,M,K,P,G,N,B,E,C,H,U]
private theorem uB9s (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase370 i v k r e w g a c x D h)
 (U:h=128) (K:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨V,l,f,m,B,n,o,L,M,N,C,O,p⟩:=b
 obtain ⟨P,j,q,W,s,A,t,u,y,z,Ua,E,S,T,F⟩:=d
 have G:0≤h-128 ∧ 0≤128-h:=by clear * - U;omega
 have hg:0<g:=by clear * - P U;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,Q,K,C,O,W,A,E,S,T,G,B,L,M]
 ·linarith only[H,Q,K,C,P,A,E,S,T,G,B,L,M,N]
 ·obtain F|F:=F
  ·linarith only[H,K,V,C,O,P,A,E,F,G,B,L,M,N]
  ·linarith only[H,K,V,C,O,P,j,A,E,F,G,B,L,N]
 ·linarith only[H,Q,C,O,W,A,f,E,S,T,G,B,M,N]
theorem uB9o (height:h=128) : uyU.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9p base cur height pos floor
 ·exact uB9q base cur height pos floor
 ·exact uB9r base cur height pos floor
 ·exact uB9s base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund13x72

section ProofsTEdgeCost13x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMg (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=128) : 0≤uyH.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,d,m,f,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have S:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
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
private theorem uDMh (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128) : 0≤uyH.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDMi (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (m:h=128) : 0≤uyH.value i v k r e g c x D:=by
 obtain ⟨G,n,V,o,C,Q,p,H,l,b,E,q,M⟩:=f
 obtain ⟨d,W,A,L,s,t,u,y,z,Ua,Ub,K,N,Uc,O,Ud,Ue,B⟩:=j
 have P:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 obtain B|B|B|B:=B
 ·linarith only[F,G,E,W,L,K,N,B,P,C,Q,H]
 ·obtain S|S:=lt_or_ge ((r-e)/2) 0
  ·linarith only[S,M,C,Q]
  ·obtain T|T:=lt_or_ge k 1
   ·obtain A|A:=A
    ·linarith only[F,T,E,A,L,V,K,N,P,C,Q,H]
    ·linarith only[F,S,T,G,E,M,A,L,K,B,Q,H]
   ·obtain O|O:=O
    ·obtain A|A:=A
     ·linarith only[F,G,E,A,L,K,N,O,P,C,Q,H]
     ·linarith only[F,S,T,G,E,M,A,L,O,B,C]
    ·obtain U|U:=lt_or_ge ((r-e)/2) 1
     ·linarith only[U,M,O,C]
     ·obtain A|A:=A
      ·linarith only[F,U,G,E,M,A,L,V,K,N,P,C,H]
      ·linarith only[F,U,G,E,M,A,L,V,K,B,C,H]
 ·linarith only[F,G,E,d,W,K,N,B,P,C,H,l,b]
 ·linarith only[F,G,E,d,W,K,N,B,P,C,H,b]
private theorem uDMj (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase370 i v k r e w g a c x D h)
 (b:h=128) : 0≤uyH.value i v k r e g c x D:=by
 obtain ⟨B,d,W,f,C,j,l,L,M,N,E,O,m⟩:=U
 obtain ⟨P,n,o,T,p,A,q,s,t,u,y,F,Q,S,G⟩:=V
 have H:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,B,E,O,T,A,F,Q,S,H,C,L,M]
 ·linarith only[K,B,E,P,A,F,Q,S,H,C,L,M,N]
 ·obtain G|G:=G
  ·linarith only[K,B,E,O,P,A,F,G,H,C,L,M,N]
  ·linarith only[K,B,E,O,P,A,W,F,G,H,C,L,N]
 ·linarith only[K,B,E,O,T,A,F,Q,S,H,C,M,N]
theorem uB9O (height:h=128) : uyH.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMg base cur height
 ·exact uDMh base cur height
 ·exact uDMi base cur height
 ·exact uDMj base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost13x70

section ProofsEdgeRefund12x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyT : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9k (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=128) (U:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0≤h-128 ∧ 0≤128-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain d|d:=lt_or_ge ((r-e)/2) 0
 ·linarith only[d,S,K,Q]
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·linarith only[H,U,N,V,F,b,M,A,E,K,n,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,P,L,N,F,W,M,B,A,E,K,Q,G]
    ·linarith only[B,A,E]
    ·linarith only[H,P,L,N,V,F,W,M,B,E,K,Q,G]
    ·linarith only[H,P,L,V,F,W,M,B,A,E,K,Q,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,d,U,L,N,S,F,O,C,G]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,S,O,K]
      ·linarith only[H,T,U,L,N,S,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[H,P,U,N,V,F,b,M,A,E,K,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,P,L,N,F,W,M,B,A,E,K,Q,G]
    ·linarith only[B,A,E]
    ·linarith only[H,P,L,N,V,F,W,M,B,E,K,Q,G]
    ·linarith only[H,P,L,V,F,W,M,B,A,E,K,Q,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,d,U,L,N,S,F,O,C,G]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,S,O,K]
      ·linarith only[H,T,U,L,N,S,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uB9l (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund) : 0≤uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-128 ∧ 0≤128-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uB9m (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=128) (C:0≤fund) (L:8*k-4*w-34-31*i≤fund) : 0≤uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0≤h-128 ∧ 0≤128-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,b,E,M]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[G,L,C,F,Q,A,H,O,K,E,M,N]
   ·linarith only[A,B,K]
   ·linarith only[G,L,C,F,A,H,O,B,K,E,M,N]
  ·obtain A|A|A:=A
   ·linarith only[G,L,C,F,Q,A,H,O,K,E,M,N]
   ·obtain P|P:=P
    ·linarith only[G,T,C,V,F,b,Q,A,P,B,M]
    ·linarith only[G,C,V,F,Q,A,H,P,B,E]
   ·linarith only[G,L,C,F,A,H,O,B,K,E,M,N]
  ·linarith only[G,L,C,F,S,H,l,O,B,K,E,N,j,W]
  ·linarith only[G,L,C,F,S,H,O,B,K,E,N,W]
private theorem uB9n (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (W:h=128) (B:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨b,l,d,m,G,n,o,H,K,Q,C,L,p⟩:=f
 obtain ⟨O,q,s,S,t,A,u,y,z,Ua,Ub,E,T,U,M⟩:=j
 have N:0≤h-128 ∧ 0≤128-h:=by clear * - W;omega
 have hg:0<g:=by clear * - O W;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[F,P,B,C,L,S,A,E,T,U,N,G,H,K]
 ·linarith only[F,P,B,C,O,A,E,T,U,N,G,H,K,Q]
 ·obtain V|V:=lt_or_ge r 359
  ·linarith only[F,V,B,l,C,L,O,A,E,N,G,H,K,Q]
  ·obtain M|M:=M
   ·linarith only[F,V,B,b,C,L,S,A,E,M,N,G,H,K]
   ·linarith only[F,B,b,C,L,O,A,d,E,M,G,H,Q]
 ·linarith only[F,P,B,C,L,S,A,d,E,T,U,N,m,K]
theorem uB9j (height:h=128) : uyT.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9k base cur height pos floor
 ·exact uB9l base cur height pos floor
 ·exact uB9m base cur height pos floor
 ·exact uB9n base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund12x72

section ProofsEdgeRefund14x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyV : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9u (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=256) (U:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0≤h-256 ∧ 0≤256-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain d|d:=lt_or_ge ((r-e)/2) 0
 ·linarith only[d,S,K,Q]
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·linarith only[H,U,N,V,F,b,M,A,E,K,n,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,P,L,N,F,W,M,B,A,E,K,Q,G]
    ·linarith only[B,A,E]
    ·linarith only[H,P,L,N,V,F,W,M,B,E,K,Q,G]
    ·linarith only[H,P,L,V,F,W,M,B,A,E,K,Q,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,d,U,L,N,S,F,O,C,G]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,S,O,K]
      ·linarith only[H,T,U,L,N,S,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[H,P,U,N,V,F,b,M,A,E,K,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,P,L,N,F,W,M,B,A,E,K,Q,G]
    ·linarith only[B,A,E]
    ·linarith only[H,P,L,N,V,F,W,M,B,E,K,Q,G]
    ·linarith only[H,P,L,V,F,W,M,B,A,E,K,Q,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,d,U,L,N,S,F,O,C,G]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,S,O,K]
      ·linarith only[H,T,U,L,N,S,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uB9v (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund) : 0≤uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-256 ∧ 0≤256-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uB9w (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=256) (C:0≤fund) (L:8*k-4*w-34-31*i≤fund) : 0≤uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0≤h-256 ∧ 0≤256-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,b,E,M]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[G,L,C,F,Q,A,H,O,K,E,M,N]
   ·linarith only[A,B,K]
   ·linarith only[G,L,C,F,A,H,O,B,K,E,M,N]
  ·obtain A|A|A:=A
   ·linarith only[G,L,C,F,Q,A,H,O,K,E,M,N]
   ·obtain P|P:=P
    ·linarith only[G,T,C,V,F,b,Q,A,P,B,M]
    ·linarith only[G,C,V,F,Q,A,H,P,B,E]
   ·linarith only[G,L,C,F,A,H,O,B,K,E,M,N]
  ·linarith only[G,L,C,F,S,H,l,O,B,K,E,N,j,W]
  ·linarith only[G,L,C,F,S,H,O,B,K,E,N,W]
private theorem uB9x (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (f:h=256) (C:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨Q,n,S,o,O,q,s,E,F,T,G,K,j⟩:=l
 obtain ⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0≤h-256 ∧ 0≤256-h:=by clear * - f;omega
 have hg:0<g:=by clear * - L f;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,P,C,G,K,U,A,B,V,W,N,O,E,F]
 ·linarith only[H,P,C,G,L,A,B,V,W,N,O,E,F,T]
 ·obtain b|b:=lt_or_ge e 1
  ·linarith only[H,b,C,Q,G,K,L,p,A,B,E,F,T]
  ·obtain d|d:=lt_or_ge ((r-e)/2) 358
   ·linarith only[d,n,j,L,A,S,B,N,O,E,F]
   ·obtain M|M:=M
    ·linarith only[H,b,d,C,Q,G,K,j,U,A,B,M,N,E,F]
    ·linarith only[H,C,Q,G,K,L,A,S,B,M,O,E,T]
 ·linarith only[H,P,C,G,K,U,A,S,B,V,W,N,o,F]
theorem uB9t (height:h=256) : uyV.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9u base cur height pos floor
 ·exact uB9v base cur height pos floor
 ·exact uB9w base cur height pos floor
 ·exact uB9x base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund14x72

section ProofsMoreEdge72row15_75231
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxn : EdgeRate70 :=⟨6,35,-40,-24,52,-80,16,0,12,3⟩
private theorem uDOv (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (n:256≤h) : 0≤uxn.value i v k r e g c x D:=by
 obtain ⟨O,o,F,p,A,S,j,Q,q,B,G,V,T⟩:=l
 obtain ⟨C,W,H,U,s,t,u,M,K,L⟩:=m
 have N:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have E:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge D 0
 ·obtain L|L|L:=L
  ·linarith only[P,L]
  ·obtain H|H:=H
   ·linarith only[E,G,V,C,H,F,L,N,A,j,Q,B]
   ·linarith only[E,O,G,V,C,H,F,L,N,A,Q,B]
  ·obtain M|M|M|M:=M
   ·linarith only[E,O,G,C,W,F,M,L,N,A,S,B]
   ·linarith only[M,L,N]
   ·linarith only[E,O,G,V,C,W,F,M,N,A,S,B]
   ·linarith only[E,O,V,C,W,F,M,L,N,A,S,B]
 ·obtain b|b:=lt_or_ge ((r-e)/2) 0
  ·linarith only[b,T,A,S]
  ·obtain K|K|K:=K
   ·obtain H|H:=H
    ·linarith only[E,P,G,C,H,F,K,N,A,j,Q,B]
    ·linarith only[E,P,O,G,C,H,F,K,N,A,Q,B]
   ·linarith only[E,P,O,G,C,W,F,K,N,A,S,B]
   ·obtain d|d:=lt_or_ge w 1
    ·obtain U|U:=U
     ·linarith only[E,P,b,d,O,G,T,C,U,K,Q,B]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,T,U,A]
      ·linarith only[E,P,d,f,O,G,T,C,F,K,Q,B]
    ·linarith only[E,P,b,d,G,T,C,F,K,A,Q,B]
private theorem uDOw (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256≤h) : 0≤uxn.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDOx (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (s:256≤h) : 0≤uxn.value i v k r e g c x D:=by
 obtain ⟨F,t,d,u,G,f,y,M,o,j,B,z,K⟩:=p
 obtain ⟨l,Q,T,N,C,Ua,Ub,Uc,Ud,Ue,Uf,H,V,O,L,Ug,Uh,A⟩:=q
 have S:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 ·linarith only[U,K,G,f]
 ·obtain O|O:=O
  ·obtain A|A|A|A:=A
   ·obtain C|C|C:=C
    ·obtain W|W:=lt_or_ge k 1
     ·linarith only[E,U,W,B,K,Q,N,C,H,O,f,M]
     ·obtain L|L:=L
      ·linarith only[E,U,W,F,B,K,N,C,O,L,G]
      ·obtain P|P:=lt_or_ge ((r-e)/2) 1
       ·linarith only[P,K,L,G]
       ·obtain b|b:=lt_or_ge k 3
        ·linarith only[E,P,b,F,B,K,Q,N,C,H,O,M]
        ·linarith only[E,P,b,F,B,K,N,C,d,O,G]
    ·linarith only[C,A,S]
    ·linarith only[E,F,B,C,d,H,V,A,S,G,f,M]
   ·obtain T|T:=T
    ·obtain C|C|C:=C
     ·obtain m|m:=lt_or_ge e 1
      ·linarith only[E,m,F,B,Q,N,C,H,V,f,M]
      ·obtain P|P:=lt_or_ge w 1
       ·obtain L|L:=L
        ·linarith only[E,U,m,P,F,B,K,N,C,H,O,L]
        ·obtain n|n:=lt_or_ge ((r-e)/2) 1
         ·linarith only[n,K,L,G]
         ·linarith only[E,P,n,F,B,K,Q,N,C,d,H,O]
       ·linarith only[E,U,P,B,K,N,C,d,H,O,G,M]
     ·linarith only[T,C,S]
     ·linarith only[E,F,B,Q,T,C,H,V,S,G,f,M]
    ·obtain W|W:=lt_or_ge k 1
     ·linarith only[E,U,W,B,K,Q,T,N,H,A,f,M]
     ·obtain L|L:=L
      ·linarith only[E,U,W,F,B,K,T,N,L,A,G]
      ·obtain P|P:=lt_or_ge ((r-e)/2) 1
       ·linarith only[P,K,L,G]
       ·obtain b|b:=lt_or_ge k 3
        ·linarith only[E,P,b,F,B,K,Q,T,N,H,A,M]
        ·linarith only[E,P,b,F,B,K,T,N,d,A,G]
   ·linarith only[E,F,B,l,Q,H,O,A,S,G,M,o,j]
   ·linarith only[E,F,B,l,Q,H,O,A,S,G,M,j]
  ·obtain A|A|A|A:=A
   ·linarith only[E,F,B,Q,N,H,V,O,A,S,G,M]
   ·linarith only[E,F,B,Q,N,H,V,O,A,S,G,M]
   ·linarith only[E,F,B,l,Q,H,V,A,S,G,M,o,j]
   ·linarith only[E,F,B,l,d,H,V,A,S,G,M,j]
private theorem uDOy (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase370 i v k r e w g a c x D h)
 (V:256≤h) : 0≤uxn.value i v k r e g c x D:=by
 obtain ⟨B,W,C,b,E,d,f,M,F,N,G,O,j⟩:=T
 obtain ⟨Q,l,m,S,n,A,o,p,q,s,t,H,P,u,y⟩:=U
 have K:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[L,B,G,O,S,A,C,H,P,K,E,M,F]
 ·linarith only[L,B,G,Q,A,C,H,P,K,E,M,F,N]
 ·linarith only[L,B,G,O,Q,A,C,H,K,E,M,F,N]
 ·linarith only[L,B,G,O,S,A,C,H,P,K,E,F,N]
theorem uBUR (height:256≤h) : uxn.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOv base cur height
 ·exact uDOw base cur height
 ·exact uDOx base cur height
 ·exact uDOy base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_75231
