import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsEdge73row11_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvm : EdgeRate70 :=⟨0,1970,-1970,-1179,1541,-2400,786,0,590,134⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8E (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=64) (W:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨L,o,Q,p,M,m,n,f,q,G,O,S,N⟩:=j
 obtain ⟨F,V,b,A,s,t,u,B,C,H⟩:=l
 have E:0≤h-64 ∧ 0≤64-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - F d;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,N,M,m]
 ·obtain b|b:=b
  ·obtain C|C|C:=C
   ·linarith only[K,W,O,S,F,b,Q,C,E,M,n,f,G]
   ·obtain B|B|B|B:=B
    ·linarith only[K,P,T,L,O,N,F,V,Q,B,C,E,M,G]
    ·linarith only[B,C,E]
    ·obtain A|A:=A
     ·linarith only[K,P,T,L,O,S,N,F,V,A,B,E,M,G]
     ·linarith only[K,P,L,O,S,F,A,Q,B,E,M,G]
    ·obtain A|A:=A
     ·linarith only[K,P,T,L,S,N,F,V,A,B,C,E,M,G]
     ·linarith only[K,P,L,S,F,A,Q,B,C,E,M,G]
   ·obtain H|H|H:=H
    ·obtain A|A:=A
     ·linarith only[K,T,W,L,O,N,F,A,H,G]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,N,A,M]
      ·linarith only[K,U,W,L,O,N,F,Q,H,G]
    ·linarith only[C,H,E]
    ·linarith only[C,H,E]
  ·obtain C|C|C:=C
   ·linarith only[K,P,L,O,S,F,b,Q,C,E,M,f,G]
   ·obtain B|B|B|B:=B
    ·linarith only[K,P,T,L,O,N,F,V,Q,B,C,E,M,G]
    ·linarith only[B,C,E]
    ·obtain A|A:=A
     ·linarith only[K,P,T,L,O,S,N,F,V,A,B,E,M,G]
     ·linarith only[K,P,L,O,S,F,A,Q,B,E,M,G]
    ·obtain A|A:=A
     ·linarith only[K,P,T,L,S,N,F,V,A,B,C,E,M,G]
     ·linarith only[K,P,L,S,F,A,Q,B,C,E,M,G]
   ·obtain H|H|H:=H
    ·obtain A|A:=A
     ·linarith only[K,T,W,L,O,N,F,A,H,G]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,N,A,M]
      ·linarith only[K,U,W,L,O,N,F,Q,H,G]
    ·linarith only[C,H,E]
    ·linarith only[C,H,E]
private theorem uB8F (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-64 ∧ 0≤64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private theorem uB8G (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (l:h=64) (L:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨U,s,N,t,G,d,u,S,p,m,E,y,O⟩:=n
 obtain ⟨f,W,H,P,A,z,Ua,Ub,Uc,Ud,Ue,q,T,B,K,Uf,Ug,M⟩:=o
 have C:0≤h-64 ∧ 0≤64-h:=by clear * - l;omega
 have hg:0<g:=by clear * - f l;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain V|V:=lt_or_ge ((r-e)/2) 0
 ·linarith only[V,O,G,d]
 ·obtain M|M|M|M:=M
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·obtain K|K:=K
     ·linarith only[F,V,L,U,E,O,P,A,B,K,C]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,O,K,G]
      ·linarith only[F,j,L,U,E,O,P,A,N,B,C]
    ·linarith only[F,Q,L,E,P,A,N,T,B,C,G,S]
   ·linarith only[A,M,C]
   ·linarith only[F,Q,E,W,A,N,T,M,C,G,d,S]
  ·obtain K|K:=K
   ·obtain H|H:=H
    ·obtain A|A|A:=A
     ·obtain B|B:=B
      ·linarith only[F,V,L,U,E,O,P,A,B,K,C]
      ·linarith only[F,Q,L,E,P,A,N,T,B,C,G,S]
     ·linarith only[H,A,C]
     ·linarith only[F,Q,E,H,A,N,T,K,C,G,d,S]
    ·linarith only[F,V,L,U,E,O,H,P,K,M]
   ·obtain b|b:=lt_or_ge ((r-e)/2) 1
    ·linarith only[b,O,K,G]
    ·obtain H|H:=H
     ·obtain B|B:=B
      ·obtain A|A|A:=A
       ·linarith only[F,b,L,U,E,O,W,P,A,B,C,G]
       ·linarith only[H,A,C]
       ·linarith only[F,Q,E,W,H,A,N,T,K,C,G,S]
      ·linarith only[F,Q,L,E,H,P,N,T,B,C,G,S]
     ·linarith only[F,b,L,U,E,O,W,H,P,M,G]
  ·linarith only[F,Q,L,E,f,N,q,T,M,C,G,S,p,m]
  ·linarith only[F,Q,L,E,f,N,T,M,C,G,S,m]
private theorem uB8H (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase370 i v k r e w g a c x D h)
 (f:h=64) (K:0≤fund) (S:8*k-4*w-34-31*i≤fund) : 0≤uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨o,j,T,q,B,s,t,N,E,U,F,L,l⟩:=m
 obtain ⟨O,p,P,Q,u,A,y,z,Ua,Ub,Uc,G,V,W,Ud⟩:=n
 have C:0≤h-64 ∧ 0≤64-h:=by clear * - f;omega
 have hg:0<g:=by clear * - O f;omega
 suffices answer:0≤1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,S,K,F,L,Q,A,G,V,W,C,B,N,E]
 ·linarith only[H,S,K,F,O,A,G,V,W,C,B,N,E,U]
 ·obtain b|b:=lt_or_ge k 167
  ·obtain d|d:=lt_or_ge i 1
   ·linarith only[H,b,d,K,j,F,L,O,G,C,B,N,E,U]
   ·obtain M|M:=lt_or_ge w 334
    ·linarith only[H,d,M,K,F,L,O,T,G,C,B,E,U]
    ·linarith only[H,M,K,j,F,L,Q,A,T,G,C,B,N,E]
  ·obtain P|P:=P
   ·linarith only[H,S,K,F,L,P,Q,A,T,G,C,B,N,E]
   ·obtain M|M:=lt_or_ge ((r-e)/2) 90
    ·linarith only[b,M,l,O,A,G,C,B,E]
    ·linarith only[H,M,K,o,F,L,l,p,P,Q,C,B]
 ·linarith only[H,S,F,L,Q,A,T,G,V,W,C,B,E,U]
theorem uAuD (height:h=64) : uvm.Good72 34 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8E base cur height pos floor
 ·exact uB8F base cur height pos floor
 ·exact uB8G base cur height pos floor
 ·exact uB8H base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row11_94

section ProofsEdge73row9_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvo : EdgeRate70 :=⟨0,519,-518,-308,630,-630,206,0,154,36⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8f (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (j:h=32) (d:0≤fund) (L:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨M,p,V,q,O,l,o,f,s,H,Q,N,P⟩:=m
 obtain ⟨F,S,W,A,t,u,B,C,G,U⟩:=n
 have E:0≤h-32 ∧ 0≤32-h:=by clear * - j;omega
 have hg:¬0<g:=by clear * - F j;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,P,O,l]
 ·obtain W|W:=W
  ·obtain G|G|G:=G
   ·linarith only[K,d,Q,N,F,W,V,G,E,O,o,f,H]
   ·obtain C|C|C|C:=C
    ·linarith only[K,L,T,M,Q,P,F,S,V,C,G,E,O,H]
    ·linarith only[C,G,E]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[K,L,M,Q,N,F,S,A,B,C,E,O,H]
      ·linarith only[K,L,T,M,Q,N,P,F,S,A,B,C,E,H]
      ·linarith only[K,L,T,Q,N,P,F,S,A,B,C,E,O,H]
      ·linarith only[K,L,T,M,Q,N,P,F,S,A,B,C,E,H]
     ·linarith only[K,L,M,Q,N,F,A,V,C,E,O,H]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[K,L,M,N,F,S,A,B,C,G,E,O,H]
      ·linarith only[K,L,T,M,N,P,F,S,A,B,C,G,E,H]
      ·linarith only[K,L,T,N,P,F,S,A,B,C,G,E,O,H]
      ·linarith only[K,L,T,M,N,P,F,S,A,B,C,G,E,H]
     ·linarith only[K,L,M,N,F,A,V,C,G,E,O,H]
   ·obtain U|U|U:=U
    ·obtain A|A:=A
     ·linarith only[K,T,d,M,Q,P,F,W,A,G,U,f,H]
     ·obtain b|b:=lt_or_ge ((r-e)/2) 1
      ·linarith only[b,P,A,O]
      ·linarith only[K,b,d,M,Q,P,F,W,V,G,U,f,H]
    ·linarith only[G,U,E]
    ·linarith only[G,U,E]
  ·obtain G|G|G:=G
   ·linarith only[K,L,M,Q,N,F,W,V,G,E,O,f,H]
   ·obtain C|C|C|C:=C
    ·linarith only[K,L,T,M,Q,P,F,S,V,C,G,E,O,H]
    ·linarith only[C,G,E]
    ·obtain B|B|B|B:=B
     ·obtain A|A:=A
      ·linarith only[K,L,M,Q,N,F,S,A,B,C,E,O,H]
      ·linarith only[K,L,M,Q,N,F,A,B,V,C,E,O,H]
     ·obtain A|A:=A
      ·linarith only[K,L,T,M,Q,N,P,F,S,A,B,C,E,H]
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·linarith only[K,L,T,Q,N,P,F,S,A,B,C,E,O,H]
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·linarith only[K,L,T,M,Q,N,P,F,S,A,B,C,E,H]
      ·linarith only[K,L,M,Q,N,F,A,B,V,C,E,O,H]
    ·obtain B|B|B|B:=B
     ·obtain A|A:=A
      ·linarith only[K,L,M,N,F,S,A,B,C,G,E,O,H]
      ·linarith only[K,L,M,N,F,A,B,V,C,G,E,O,H]
     ·obtain A|A:=A
      ·linarith only[K,L,T,M,N,P,F,S,A,B,C,G,E,H]
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·linarith only[K,L,T,N,P,F,S,A,B,C,G,E,O,H]
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·linarith only[K,L,T,M,N,P,F,S,A,B,C,G,E,H]
      ·linarith only[K,L,M,N,F,A,B,V,C,G,E,O,H]
   ·obtain U|U|U:=U
    ·obtain A|A:=A
     ·linarith only[K,T,d,M,Q,P,F,A,U,l,H]
     ·obtain b|b:=lt_or_ge ((r-e)/2) 1
      ·linarith only[b,P,A,O]
      ·linarith only[K,b,d,M,Q,P,F,A,V,U,H]
    ·linarith only[G,U,E]
    ·linarith only[G,U,E]
private theorem uB8g (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-32 ∧ 0≤32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private theorem uB8h (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (f:h=32) (T:0≤fund) (O:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨L,p,P,q,G,W,s,Q,n,j,E,t,b⟩:=l
 obtain ⟨d,U,S,N,A,u,y,z,Ua,Ub,Uc,o,M,K,C,Ud,Ue,H⟩:=m
 have B:0≤h-32 ∧ 0≤32-h:=by clear * - f;omega
 have hg:0<g:=by clear * - d f;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain V|V:=lt_or_ge ((r-e)/2) 0
 ·linarith only[V,b,G,W]
 ·obtain H|H|H|H:=H
  ·obtain A|A|A:=A
   ·obtain K|K:=K
    ·obtain C|C:=C
     ·linarith only[F,V,T,L,E,b,N,A,M,K,C,B]
     ·linarith only[F,T,L,E,U,N,A,K,C,B,G]
    ·linarith only[F,O,L,E,N,A,P,M,K,B,G,Q]
   ·linarith only[A,H,B]
   ·linarith only[F,O,L,E,U,A,M,H,B,G,W,Q]
  ·obtain C|C:=C
   ·obtain A|A|A:=A
    ·linarith only[F,V,T,L,E,b,N,A,M,C,B,G]
    ·linarith only[F,V,T,L,E,b,N,A,C,H,B,W]
    ·linarith only[F,O,L,E,A,M,C,H,B,G,W,Q]
   ·obtain S|S:=S
    ·obtain K|K:=K
     ·obtain A|A|A:=A
      ·linarith only[F,T,L,E,N,A,P,K,C,B,G]
      ·linarith only[S,A,B]
      ·linarith only[F,O,L,E,S,A,P,M,C,B,G,Q]
     ·linarith only[F,O,E,U,S,N,P,M,K,B,G,Q]
    ·linarith only[F,T,L,E,S,N,P,C,H,B,G]
  ·linarith only[F,O,E,d,U,P,o,M,H,B,G,Q,n,j]
  ·linarith only[F,O,E,d,U,P,M,H,B,G,Q,j]
private theorem uB8i (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase370 i v k r e w g a c x D h)
 (b:h=32) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund) : 0≤uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨H,j,l,m,B,n,o,K,L,O,C,M,p⟩:=d
 obtain ⟨P,q,s,T,t,A,u,y,z,Ua,Ub,E,U,V,N⟩:=f
 have F:0≤h-32 ∧ 0≤32-h:=by clear * - b;omega
 have hg:0<g:=by clear * - P b;omega
 suffices answer:0≤519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,S,H,C,M,T,A,E,U,V,F,B,K,L]
 ·linarith only[G,S,H,C,P,A,E,U,V,F,B,K,L,O]
 ·obtain W|W:=lt_or_ge r 90
  ·linarith only[G,W,Q,j,C,M,P,A,E,F,B,K,L,O]
  ·obtain N|N:=N
   ·linarith only[G,W,Q,H,C,M,T,A,E,N,F,B,K,L]
   ·linarith only[G,Q,H,C,M,P,A,l,E,N,F,B,K,O]
 ·linarith only[G,S,H,C,M,T,A,E,U,V,F,B,L,O]
theorem uAuF (height:h=32) : uvo.Good72 9 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8f base cur height pos floor
 ·exact uB8g base cur height pos floor
 ·exact uB8h base cur height pos floor
 ·exact uB8i base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row9_94
