import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section
section ProofsEdge73row15_93
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyA : EdgeRate70 :=⟨0,176,-175,-105,213,-213,70,0,53,12⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8O (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:256≤h) (V:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨H,o,K,p,E,O,n,j,q,F,L,S,T⟩:=l
 obtain ⟨C,W,P,M,s,t,u,B,y,A⟩:=m
 have N:0≤h-256:=by clear * - f;omega
 have hg:¬0<g:=by clear * - C f;omega
 suffices answer:0≤176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain U|U:=lt_or_ge D 0
 ·obtain A|A|A:=A
  ·linarith only[U,A]
  ·obtain P|P:=P
   ·linarith only[G,V,L,S,C,P,K,A,N,E,n,j,F]
   ·linarith only[G,Q,H,L,S,C,P,K,A,N,E,j,F]
  ·obtain B|B|B|B:=B
   ·linarith only[G,Q,H,L,C,W,K,B,A,N,E,O,F]
   ·linarith only[B,A,N]
   ·linarith only[G,Q,H,L,S,C,W,K,B,N,E,O,F]
   ·linarith only[G,Q,H,S,C,W,K,B,A,N,E,O,F]
 ·obtain b|b:=lt_or_ge ((r-e)/2) 0
  ·linarith only[b,T,E,O]
  ·obtain M|M:=M
   ·linarith only[G,U,b,V,H,L,T,C,M,O,F]
   ·obtain d|d:=lt_or_ge ((r-e)/2) 1
    ·linarith only[d,T,M,E]
    ·linarith only[G,U,d,V,H,L,T,C,M,K,F]
private theorem uB8P (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:256≤h) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-256:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private theorem uB8Q (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (b:256≤h) (d:0≤fund) (K:8*k-4*w-34-31*i≤fund) : 0≤uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨C,o,U,p,E,S,q,L,m,f,F,s,M⟩:=j
 obtain ⟨V,O,t,T,A,u,y,z,Ua,Ub,Uc,n,N,Ud,P,Ue,Uf,B⟩:=l
 have H:0≤h-256:=by clear * - b;omega
 have hg:0<g:=by clear * - V b;omega
 suffices answer:0≤176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,M,E,S]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[G,K,Q,C,F,M,O,T,A,N,H,E,L]
   ·linarith only[A,B,H]
   ·linarith only[G,K,C,F,O,A,N,B,H,E,S,L]
  ·obtain A|A|A:=A
   ·linarith only[G,K,Q,C,F,M,O,T,A,N,H,E,L]
   ·obtain P|P:=P
    ·linarith only[G,Q,d,C,F,M,T,A,P,B,S]
    ·obtain W|W:=lt_or_ge ((r-e)/2) 1
     ·linarith only[W,M,P,E]
     ·linarith only[G,W,d,C,F,M,O,T,A,U,B]
   ·linarith only[G,K,C,F,O,A,N,B,H,E,S,L]
  ·linarith only[G,K,C,F,V,U,n,N,B,H,E,L,m,f]
  ·linarith only[G,K,C,F,V,U,N,B,H,E,L,f]
private theorem uB8R (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (T:256≤h) (d:0≤fund) (B:8*k-4*w-34-31*i≤fund) : 0≤uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨C,f,b,j,E,l,m,M,F,N,G,O,n⟩:=V
 obtain ⟨P,o,p,U,q,A,s,t,u,y,z,H,Q,S,Ua⟩:=W
 have K:0≤h-256:=by clear * - T;omega
 have hg:0<g:=by clear * - P T;omega
 suffices answer:0≤176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[L,B,C,G,O,U,A,H,Q,S,K,E,M,F]
 ·linarith only[L,B,C,G,P,A,H,Q,S,K,E,M,F,N]
 ·linarith only[L,B,C,G,O,P,A,b,H,K,E,M,F,N]
 ·linarith only[L,B,C,G,O,U,A,H,Q,S,K,E,F,N]
theorem uB8N (height:256≤h) : uyA.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8O base cur height pos floor
 ·exact uB8P base cur height pos floor
 ·exact uB8Q base cur height pos floor
 ·exact uB8R base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row15_93

section ProofsEdge73row12_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux9 : EdgeRate70 :=⟨0,45,-45,-27,55,-55,18,55,14,3⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8J (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=128) (W:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨K,o,M,p,L,b,n,j,q,G,N,T,P⟩:=l
 obtain ⟨F,U,d,O,s,t,u,B,A,C⟩:=m
 have E:0≤h-128 ∧ 0≤128-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0≤45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain V|V:=lt_or_ge ((r-e)/2) 0
 ·linarith only[V,P,L,b]
 ·obtain d|d:=d
  ·obtain A|A|A:=A
   ·linarith only[H,W,N,T,F,d,M,A,E,L,n,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,Q,K,N,F,U,M,B,A,E,L,b,G]
    ·linarith only[B,A,E]
    ·linarith only[H,Q,K,N,T,F,U,M,B,E,L,b,G]
    ·linarith only[H,Q,V,K,T,P,F,U,M,B,A,E,L,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,V,W,K,N,P,F,O,C,G]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,P,O,L]
      ·linarith only[H,S,W,K,N,P,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[H,Q,K,N,T,F,d,M,A,E,L,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,Q,K,N,F,U,M,B,A,E,L,b,G]
    ·linarith only[B,A,E]
    ·linarith only[H,Q,K,N,T,F,U,M,B,E,L,b,G]
    ·linarith only[H,Q,V,K,T,P,F,U,M,B,A,E,L,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,V,W,K,N,P,F,O,C,G]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,P,O,L]
      ·linarith only[H,S,W,K,N,P,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uB8K (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨G,U,H,V,W,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-128 ∧ 0≤128-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 linarith only[S,F,G,M,N,B,O,H,P,Q,K,L]
private theorem uB8L (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (W:h=128) (P:0≤fund) (M:8*k-4*w-34-31*i≤fund) : 0≤ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨K,n,L,o,j,N,p,O,l,T,C,q,b⟩:=d
 obtain ⟨U,E,s,Q,A,t,u,y,z,Ua,Ub,m,H,Uc,Ud,Ue,Uf,B⟩:=f
 have F:0≤h-128 ∧ 0≤128-h:=by clear * - W;omega
 have hg:0<g:=by clear * - U W;omega
 suffices answer:0≤45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain S|S:=lt_or_ge r 173
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[G,M,K,C,E,Q,A,L,H,F,N,O]
   ·linarith only[A,B,F]
   ·linarith only[G,M,K,C,E,A,L,H,B,F,N,O]
  ·obtain V|V:=lt_or_ge ((r-e)/2) 0
   ·linarith only[V,b,j,N]
   ·obtain A|A|A:=A
    ·linarith only[G,M,K,C,E,Q,A,L,H,F,N,O]
    ·linarith only[G,V,P,K,C,b,E,Q,A,B]
    ·linarith only[G,M,K,C,E,A,L,H,B,F,N,O]
  ·linarith only[G,M,S,P,C,U,E,m,H,B,F,O,l,T]
  ·linarith only[G,S,P,C,U,E,L,H,B,F,T]
 ·linarith only[G,S,P,K,C,E,Q,L,H,F,T]
private theorem uB8M (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (U:h=128) (G:0≤fund) (O:8*k-4*w-34-31*i≤fund) : 0≤ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,l,W,P,m,n,o,H,K,L,B,M,p⟩:=f
 obtain ⟨N,b,q,d,s,A,t,u,y,z,Ua,C,Q,S,E⟩:=j
 have T:0≤h-128 ∧ 0≤128-h:=by clear * - U;omega
 have hg:0<g:=by clear * - N U;omega
 suffices answer:0≤45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[F,O,G,B,M,d,A,C,Q,S,T,P,H,K]
 ·linarith only[F,O,G,B,N,A,C,Q,S,T,P,H,K,L]
 ·obtain E|E:=E
  ·linarith only[F,G,V,B,M,N,b,A,C,E,H,K,L]
  ·linarith only[F,G,V,B,M,N,b,A,W,C,E,H,L]
 ·linarith only[F,O,B,M,d,A,W,C,Q,S,T,P,K,L]
theorem uB8I (height:h=128) : ux9.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8J base cur height pos floor
 ·exact uB8K base cur height pos floor
 ·exact uB8L base cur height pos floor
 ·exact uB8M base cur height pos floor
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
 (l:h=4) (q:0≤fund) (s:8*k-4*w-34-31*i≤fund) : 0≤ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨H,t,P,u,K,m,p,b,y,F,M,N,O⟩:=n
 obtain ⟨E,d,W,A,V,z,Q,B,C,S⟩:=o
 have L:0≤h-4 ∧ 0≤4-h:=by clear * - l;omega
 have hg:¬0<g:=by clear * - E l;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,O,K,m]
 ·obtain C|C|C:=C
  ·obtain W|W:=W
   ·linarith only[G,M,N,E,W,P,C,L,K,p,b,F]
   ·obtain V|V|V:=V
    ·linarith only[G,H,M,N,E,W,V,C,L,K,b,F]
    ·linarith only[G,H,M,N,E,W,V,C,L,K,b,F]
    ·linarith only[G,H,M,N,E,V,P,C,L,K,b,F]
  ·obtain U|U:=lt_or_ge k 9
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[G,T,H,M,O,E,d,A,B,C,L,K,F]
     ·linarith only[G,H,M,E,A,P,B,C,L,K,F]
    ·linarith only[B,C,L]
    ·linarith only[G,T,U,M,N,O,E,d,P,B,L,K,F]
    ·obtain A|A:=A
     ·obtain Q|Q|Q|Q:=Q
      ·linarith only[G,H,N,E,d,A,Q,B,C,K,F]
      ·linarith only[G,T,H,N,O,E,d,A,Q,B,C,F]
      ·linarith only[G,H,N,E,d,A,Q,B,C,K,F]
      ·linarith only[G,T,H,N,O,E,A,Q,B,C,F]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,O,A,K]
      ·linarith only[G,f,H,N,O,E,A,P,B,C,F]
   ·obtain A|A:=A
    ·linarith only[G,T,U,H,M,N,O,E,A,L,K,F]
    ·obtain B|B|B|B:=B
     ·linarith only[G,U,H,M,E,A,P,B,K,F]
     ·linarith only[B,C,L]
     ·linarith only[G,H,M,N,E,A,P,B,L,K,F]
     ·linarith only[G,U,H,N,E,A,P,B,L,K,F]
  ·obtain S|S|S:=S
   ·obtain U|U:=lt_or_ge k 1
    ·linarith only[G,T,U,H,M,O,E,C,S,m,b,F]
    ·obtain A|A:=A
     ·linarith only[G,T,U,H,M,O,E,A,S,K,F]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,O,A,K]
      ·linarith only[G,j,H,M,O,E,A,P,C,S,F]
   ·linarith only[C,S,L]
   ·linarith only[C,S,L]
private theorem uB76 (N:EdgeCore70 i v k r e w g a c x D h) (O:EdgeCase170 i v k r e w g a c x D h)
 (C:h=4) (V:0≤fund) (W:8*k-4*w-34-31*i≤fund) : 0≤ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨E,b,P,d,F,f,Q,S,j,G,H,K,l⟩:=N
 obtain ⟨B,T,m,n,o,p,q,s,t,u,y,U,A,z,Ua,Ub⟩:=O
 have L:0≤h-4 ∧ 0≤4-h:=by clear * - C;omega
 have hg:0<g:=by clear * - B C;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain A|A:=A
 ·linarith only[M,E,H,K,B,T,U,A,L,F,S,G]
 ·linarith only[M,E,H,K,B,P,A,L,F,Q,G]
private theorem uB77 (u:EdgeCore70 i v k r e w g a c x D h) (y:EdgeCase270 i v k r e w g a c x D h)
 (s:h=4) (z:0≤fund) (Ua:8*k-4*w-34-31*i≤fund) : 0≤ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨G,t,N,Ub,M,o,Uc,K,n,b,E,Ud,L⟩:=u
 obtain ⟨U,V,d,P,A,Ue,Uf,Ug,Uh,Ui,Uj,H,O,S,W,Uk,f,B⟩:=y
 have C:0≤h-4 ∧ 0≤4-h:=by clear * - s;omega
 have hg:0<g:=by clear * - U s;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain m|m:=lt_or_ge ((r-e)/2) 0
 ·linarith only[m,L,M,o]
 ·obtain S|S:=S
  ·obtain B|B|B|B:=B
   ·obtain A|A|A:=A
    ·obtain W|W:=W
     ·linarith only[F,m,G,E,L,P,A,H,O,W,C,o,K]
     ·linarith only[F,G,E,P,A,N,H,S,W,C,M,K]
    ·linarith only[A,B,C]
    ·linarith only[F,m,G,E,L,V,A,H,O,B,C,M,K]
   ·obtain W|W:=W
    ·obtain A|A|A:=A
     ·linarith only[F,m,G,E,L,P,A,H,O,W,C,o,K]
     ·linarith only[F,m,G,E,L,P,A,H,W,B,C,o,K]
     ·linarith only[F,m,G,E,L,A,H,O,W,B,C,o,K]
    ·obtain A|A|A:=A
     ·linarith only[F,G,E,P,A,N,H,S,W,C,M,K]
     ·linarith only[F,G,E,P,A,N,H,W,B,C,M,K]
     ·linarith only[F,G,E,A,N,H,S,W,B,C,M,K]
   ·linarith only[F,G,E,U,N,H,S,B,C,M,K,n,b]
   ·linarith only[F,G,E,U,N,H,S,B,C,M,K,b]
  ·obtain Q|Q:=lt_or_ge ((r-e)/2) 2
   ·obtain B|B|B|B:=B
    ·obtain A|A|A:=A
     ·linarith only[F,Q,E,L,P,A,N,H,O,S,C,M,K]
     ·linarith only[A,B,C]
     ·linarith only[F,G,E,A,N,H,O,S,B,C,M,K]
    ·obtain A|A|A:=A
     ·linarith only[F,Q,E,L,P,A,N,H,O,S,C,M,K]
     ·linarith only[F,G,E,V,P,A,H,S,B,C,M,K]
     ·linarith only[F,G,E,A,N,H,O,S,B,C,M,K]
    ·linarith only[F,Q,E,L,U,N,H,O,B,C,M,K,n,b]
    ·linarith only[Q,t,L,U,N,B,C,M]
   ·obtain p|p:=lt_or_ge w 6
    ·obtain f|f:=f
     ·obtain A|A|A:=A
      ·linarith only[F,Q,G,E,L,V,P,A,N,H,O,C,K]
      ·linarith only[A,f,C]
      ·linarith only[F,Q,G,E,L,V,A,N,H,O,f,C,K]
     ·obtain j|j:=lt_or_ge k 5
      ·obtain T|T:=lt_or_ge v 1
       ·obtain B|B|B|B:=B
        ·linarith only[F,Q,T,G,E,L,P,H,O,S,B,C,K]
        ·obtain d|d:=d
         ·linarith only[F,Q,T,G,E,L,d,P,H,O,S,C,K]
         ·linarith only[F,Q,T,G,E,L,d,P,H,S,B,C,K]
        ·linarith only[F,T,G,E,U,H,f,B,C,M,K,n,b]
        ·linarith only[F,p,T,G,E,U,H,O,B,C,M,b]
       ·obtain l|l:=lt_or_ge c 8
        ·obtain q|q:=lt_or_ge ((r-e)/2) 4
         ·obtain B|B|B|B:=B
          ·linarith only[l,P,B,C]
          ·linarith only[F,Q,l,G,E,L,V,P,N,H,B,C,K]
          ·linarith only[F,j,G,E,U,H,f,B,C,M,K,n,b]
          ·linarith only[q,T,L,U,N,B,C,M]
         ·linarith only[q,j,T,L,V,N,H,K]
        ·obtain A|A|A:=A
         ·linarith only[F,Q,G,E,L,V,P,A,H,O,C,M,K]
         ·linarith only[F,Q,l,G,E,L,V,A,N,H,O,C,K]
         ·linarith only[F,Q,G,E,L,U,V,A,N,H,O,C,K]
      ·obtain T|T:=lt_or_ge v 1
       ·obtain B|B|B|B:=B
        ·linarith only[F,Q,j,T,G,E,L,P,O,B,C,M]
        ·linarith only[F,Q,j,T,G,E,L,P,O,S,B,C]
        ·linarith only[F,T,G,E,U,H,f,B,C,M,K,n,b]
        ·linarith only[F,j,T,G,E,U,O,B,C,M,b]
       ·obtain l|l:=lt_or_ge ((r-e)/2) 4
        ·obtain B|B|B|B:=B
         ·obtain A|A|A:=A
          ·linarith only[F,Q,j,G,E,L,P,A,N,O,C,M]
          ·linarith only[A,B,C]
          ·linarith only[F,Q,G,E,L,V,A,N,H,O,B,C,K]
         ·obtain A|A|A:=A
          ·linarith only[F,Q,j,G,E,L,P,A,N,O,C,M]
          ·linarith only[F,Q,j,G,E,L,V,P,A,N,B,C]
          ·linarith only[F,Q,G,E,L,V,A,N,H,O,B,C,K]
         ·linarith only[F,l,G,E,L,U,H,f,B,C,M,K,n,b]
         ·linarith only[T,l,L,U,N,B,C,M]
        ·obtain d|d:=d
         ·linarith only[F,l,G,E,L,V,d,P,H,O,C,M,K]
         ·linarith only[F,j,l,G,E,L,V,d,P,N,f,C]
    ·linarith only[F,p,t,E,P,N,H,O,C,M,K,b]
private theorem uB78 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (l:h=4) (q:0≤fund) (s:8*k-4*w-34-31*i≤fund) : 0≤ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨N,m,U,t,H,u,y,K,L,S,E,M,j⟩:=n
 obtain ⟨O,p,V,T,z,B,Ua,Ub,Uc,Ud,A,F,b,f,d⟩:=o
 have C:0≤h-4 ∧ 0≤4-h:=by clear * - l;omega
 have hg:0<g:=by clear * - O l;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain B|B|B|B:=B
 ·linarith only[G,N,E,M,T,B,F,b,f,C,H,K,L]
 ·linarith only[G,N,E,O,B,F,b,f,C,H,K,L,S]
 ·obtain P|P:=lt_or_ge r 12
  ·obtain W|W:=lt_or_ge i 1
   ·linarith only[P,W,m,O,B,F,C,K,L]
   ·obtain A|A|A|A:=A
    ·linarith only[G,P,W,E,M,T,B,A,F,C,H,K,L]
    ·linarith only[G,W,E,O,A,F,b,f,C,H,K,L,S]
    ·linarith only[G,P,W,E,M,O,A,F,C,H,K,L,S]
    ·obtain Q|Q:=lt_or_ge w 22
     ·linarith only[G,W,Q,E,M,O,U,A,F,C,H,L,S]
     ·linarith only[P,Q,m,B,U,C,K]
  ·obtain A|A|A|A:=A
   ·linarith only[G,N,E,M,T,B,U,A,F,C,H,K,L]
   ·linarith only[G,P,N,E,O,B,A,F,b,H,K,L,S]
   ·linarith only[G,N,E,M,O,U,A,F,C,H,K,L,S]
   ·obtain V|V:=V
    ·linarith only[G,N,E,M,V,T,B,U,F,C,H,K,L]
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 6
     ·linarith only[P,Q,j,H]
     ·obtain d|d:=d
      ·linarith only[G,P,Q,N,E,M,j,V,T,A,d,C,K]
      ·linarith only[G,Q,N,E,M,j,p,V,T,U,A,F,d,C]
 ·linarith only[G,N,E,M,T,B,F,b,f,C,H,L,S]
theorem uB74 (height:h=4) : ux7.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB75 base cur height pos floor
 ·exact uB76 base cur height pos floor
 ·exact uB77 base cur height pos floor
 ·exact uB78 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end
