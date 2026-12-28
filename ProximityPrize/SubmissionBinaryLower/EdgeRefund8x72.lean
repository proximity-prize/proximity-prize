import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsEdgeRefund8x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyY : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB99 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=32) (T:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,b,n,j,q,G,N,U,P⟩:=l
 obtain ⟨F,V,d,O,s,t,u,B,A,C⟩:=m
 have E:0≤h-32 ∧ 0≤32-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·linarith only[W,P,K,b]
 ·obtain d|d:=d
  ·obtain A|A|A:=A
   ·linarith only[H,T,N,U,F,d,M,A,E,K,n,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,Q,L,N,F,V,M,B,A,E,K,b,G]
    ·linarith only[B,A,E]
    ·linarith only[H,Q,L,N,U,F,V,M,B,E,K,b,G]
    ·linarith only[H,Q,W,L,U,P,F,V,M,B,A,E,K,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,W,T,L,N,P,F,O,C,G]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,P,O,K]
      ·linarith only[H,S,T,L,N,P,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[H,Q,T,N,U,F,d,M,A,E,K,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,Q,L,N,F,V,M,B,A,E,K,b,G]
    ·linarith only[B,A,E]
    ·linarith only[H,Q,L,N,U,F,V,M,B,E,K,b,G]
    ·linarith only[H,Q,W,L,U,P,F,V,M,B,A,E,K,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,W,T,L,N,P,F,O,C,G]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,P,O,K]
      ·linarith only[H,S,T,L,N,P,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uCAA (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-32 ∧ 0≤32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uCAB (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=32) (C:0≤fund) (L:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0≤h-32 ∧ 0≤32-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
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
private theorem uCAC (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (W:h=32) (B:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨b,l,d,m,G,n,o,H,K,Q,C,L,p⟩:=f
 obtain ⟨O,q,s,S,t,A,u,y,z,Ua,Ub,E,T,U,M⟩:=j
 have N:0≤h-32 ∧ 0≤32-h:=by clear * - W;omega
 have hg:0<g:=by clear * - O W;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[F,P,B,C,L,S,A,E,T,U,N,G,H,K]
 ·linarith only[F,P,B,C,O,A,E,T,U,N,G,H,K,Q]
 ·obtain V|V:=lt_or_ge r 90
  ·linarith only[F,V,B,l,C,L,O,A,E,N,G,H,K,Q]
  ·obtain M|M:=M
   ·linarith only[F,V,B,b,C,L,S,A,E,M,N,G,H,K]
   ·linarith only[F,B,b,C,L,O,A,d,E,M,G,H,Q]
 ·linarith only[F,P,B,C,L,S,A,d,E,T,U,N,m,K]
theorem uB98 (height:h=32) : uyY.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB99 base cur height pos floor
 ·exact uCAA base cur height pos floor
 ·exact uCAB base cur height pos floor
 ·exact uCAC base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund8x72

section ProofsEdgeRefund10x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyR : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9a (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=64) (U:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0≤h-64 ∧ 0≤64-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_neg hg]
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
private theorem uB9b (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-64 ∧ 0≤64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uB9c (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=64) (C:0≤fund) (L:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0≤h-64 ∧ 0≤64-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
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
private theorem uB9d (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (W:h=64) (E:0≤fund) (O:8*k-4*w-34-31*i≤fund) : 0≤uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨l,m,P,n,L,p,q,F,B,b,G,M,d⟩:=f
 obtain ⟨N,o,s,Q,t,A,u,y,z,Ua,Ub,C,S,T,Uc⟩:=j
 have H:0≤h-64 ∧ 0≤64-h:=by clear * - W;omega
 have hg:0<g:=by clear * - N W;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,O,E,G,M,Q,A,C,S,T,H,L,F,B]
 ·linarith only[K,O,E,G,N,A,C,S,T,H,L,F,B,b]
 ·obtain U|U:=lt_or_ge ((r-e)/2) 90
  ·obtain V|V:=lt_or_ge i 1
   ·linarith only[U,V,m,d,N,A,C,H,L,F,B]
   ·linarith only[K,V,E,G,M,N,A,P,C,L,F,B,b]
  ·linarith only[K,U,E,l,G,M,d,o,Q,A,P,C,H,F,B]
 ·linarith only[K,O,E,G,M,Q,A,P,C,S,T,H,n,B]
theorem uB9Z (height:h=64) : uyR.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9a base cur height pos floor
 ·exact uB9b base cur height pos floor
 ·exact uB9c base cur height pos floor
 ·exact uB9d base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund10x72

section ProofsEdgeRefund9x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyZ : EdgeRate70 :=⟨0,125,-125,-74,114,-152,50,0,37,8⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uCAE (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=32) (W:0≤fund) (S:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨O,o,N,p,L,m,n,f,q,H,P,T,M⟩:=j
 obtain ⟨G,V,b,B,s,t,u,C,A,E⟩:=l
 have F:0≤h-32 ∧ 0≤32-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - G d;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,M,L,m]
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·linarith only[K,W,P,T,G,b,N,A,F,L,n,f,H]
   ·obtain C|C|C|C:=C
    ·linarith only[K,S,Q,O,P,M,G,V,N,C,A,F,L,H]
    ·linarith only[C,A,F]
    ·linarith only[K,S,Q,O,P,T,M,G,V,N,C,F,L,H]
    ·obtain B|B:=B
     ·linarith only[K,S,Q,T,M,G,V,B,N,C,A,F,L,H]
     ·linarith only[K,S,O,T,G,B,N,C,A,F,L,H]
   ·obtain E|E|E:=E
    ·obtain B|B:=B
     ·linarith only[K,Q,W,O,P,M,G,B,E,H]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,M,B,L]
      ·linarith only[K,U,W,O,P,M,G,N,E,H]
    ·linarith only[A,E,F]
    ·linarith only[A,E,F]
  ·obtain A|A|A:=A
   ·linarith only[K,S,O,P,T,G,b,N,A,F,L,f,H]
   ·obtain C|C|C|C:=C
    ·linarith only[K,S,Q,O,P,M,G,V,N,C,A,F,L,H]
    ·linarith only[C,A,F]
    ·linarith only[K,S,Q,O,P,T,M,G,V,N,C,F,L,H]
    ·obtain B|B:=B
     ·linarith only[K,S,Q,T,M,G,V,B,N,C,A,F,L,H]
     ·linarith only[K,S,O,T,G,B,N,C,A,F,L,H]
   ·obtain E|E|E:=E
    ·obtain B|B:=B
     ·linarith only[K,Q,W,O,P,M,G,B,E,H]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,M,B,L]
      ·linarith only[K,U,W,O,P,M,G,N,E,H]
    ·linarith only[A,E,F]
    ·linarith only[A,E,F]
private theorem uCAF (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-32 ∧ 0≤32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uCAG (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (b:h=32) (K:0≤fund) (M:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨N,n,T,o,E,V,p,O,l,d,F,q,U⟩:=f
 obtain ⟨W,P,s,Q,A,t,u,y,z,Ua,Ub,m,L,Uc,H,Ud,Ue,B⟩:=j
 have C:0≤h-32 ∧ 0≤32-h:=by clear * - b;omega
 have hg:0<g:=by clear * - W b;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,U,E,V]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[G,S,K,N,F,U,P,Q,A,L,C,E]
   ·linarith only[A,B,C]
   ·linarith only[G,M,F,P,A,T,L,B,C,E,V,O]
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[G,S,K,N,F,U,Q,A,L,H,C,E]
    ·linarith only[G,S,K,N,F,U,Q,A,H,B,C]
    ·linarith only[G,M,K,F,A,L,H,B,C,E,V,O]
   ·obtain A|A|A:=A
    ·linarith only[G,K,N,F,P,Q,A,L,H,C,E]
    ·linarith only[G,K,N,F,P,Q,A,H,B,C,E]
    ·linarith only[G,M,F,P,A,T,L,H,B,C,E,O]
  ·linarith only[G,M,K,F,W,T,m,L,B,C,E,O,l,d]
  ·linarith only[G,M,K,F,W,T,L,B,C,E,O,d]
private theorem uCAH (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase370 i v k r e w g a c x D h)
 (U:h=32) (K:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨V,l,f,m,B,n,o,L,M,N,C,O,p⟩:=b
 obtain ⟨P,j,q,W,s,A,t,u,y,z,Ua,E,S,T,F⟩:=d
 have G:0≤h-32 ∧ 0≤32-h:=by clear * - U;omega
 have hg:0<g:=by clear * - P U;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,Q,K,C,O,W,A,E,S,T,G,B,L,M]
 ·linarith only[H,Q,K,C,P,A,E,S,T,G,B,L,M,N]
 ·obtain F|F:=F
  ·linarith only[H,K,V,C,O,P,A,E,F,G,B,L,M,N]
  ·linarith only[H,K,V,C,O,P,j,A,E,F,G,B,L,N]
 ·linarith only[H,Q,C,O,W,A,f,E,S,T,G,B,M,N]
theorem uCAD (height:h=32) : uyZ.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uCAE base cur height pos floor
 ·exact uCAF base cur height pos floor
 ·exact uCAG base cur height pos floor
 ·exact uCAH base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund9x72

section ProofsMoreEdge72row9_72316
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvJ : EdgeRate70 :=⟨10,66,-75,-44,96,-150,30,0,22,5⟩
private theorem uDPZ (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,l,m,b,q,E,O,N,L⟩:=f
 obtain ⟨F,U,d,A,s,t,G,B,C,V⟩:=j
 have T:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,L,M,l]
 ·obtain C|C|C:=C
  ·obtain d|d:=d
   ·linarith only[H,O,N,F,d,W,C,T,M,m,b,E]
   ·linarith only[H,K,O,N,F,d,W,C,T,M,b,E]
  ·obtain B|B|B|B:=B
   ·linarith only[H,Q,K,O,L,F,U,W,B,C,T,M,E]
   ·linarith only[B,C,T]
   ·obtain P|P:=lt_or_ge k 97
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[H,K,O,N,F,U,A,G,B,M,E]
      ·linarith only[H,Q,K,O,N,L,F,U,A,G,B,E]
      ·linarith only[H,K,O,N,F,U,A,G,B,M,E]
      ·linarith only[H,Q,K,O,N,L,F,U,A,G,B,E]
     ·linarith only[P,A,B,T]
    ·obtain A|A:=A
     ·linarith only[H,Q,P,K,O,N,L,F,A,T,M,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,O,N,L,F,A,W,B,E]
   ·obtain P|P:=lt_or_ge k 33
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[H,K,N,F,U,A,G,B,C,M,E]
      ·linarith only[H,Q,K,N,L,F,U,A,G,B,C,E]
      ·linarith only[H,K,N,F,U,A,G,B,C,M,E]
      ·linarith only[H,Q,K,N,L,F,U,A,G,B,C,E]
     ·linarith only[P,A,C,T]
    ·obtain A|A:=A
     ·linarith only[H,Q,P,K,N,L,F,A,B,T,M,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,N,L,F,A,W,B,C,E]
  ·obtain V|V|V:=V
   ·obtain P|P:=lt_or_ge w 1
    ·obtain A|A:=A
     ·linarith only[H,Q,P,K,O,L,F,A,C,V,b,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,P,S,K,O,L,F,W,C,V,b,E]
    ·linarith only[H,Q,P,O,L,F,W,C,V,M,b,E]
   ·linarith only[C,V,T]
   ·linarith only[C,V,T]
private theorem uDPa (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPb (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (l:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨F,m,P,n,C,b,o,G,d,T,H,p,U⟩:=f
 obtain ⟨V,W,q,Q,B,s,t,u,y,z,Ua,K,O,M,N,Ub,Uc,A⟩:=j
 have E:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,U,C,b]
 ·obtain M|M:=M
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·linarith only[L,S,F,H,U,W,Q,B,K,M,E,C,G]
    ·linarith only[B,A,E]
    ·linarith only[L,F,H,W,B,K,O,A,E,C,b,G]
   ·obtain N|N:=N
    ·obtain B|B|B:=B
     ·linarith only[L,S,F,H,U,Q,B,K,O,N,E,C,G]
     ·linarith only[L,S,F,H,U,Q,B,K,N,A,E,C,G]
     ·linarith only[L,F,H,B,K,O,N,A,E,C,b,G]
    ·obtain B|B|B:=B
     ·linarith only[L,F,H,Q,B,P,K,M,N,E,C,G]
     ·linarith only[L,F,H,Q,B,P,K,N,A,E,C,G]
     ·linarith only[L,F,H,B,P,K,O,N,A,E,C,G]
   ·linarith only[L,F,H,V,P,K,M,A,E,C,G,d,T]
   ·linarith only[L,F,H,V,P,K,M,A,E,C,G,T]
  ·obtain A|A|A|A:=A
   ·linarith only[L,F,H,W,Q,K,O,M,A,E,C,G]
   ·linarith only[L,F,H,W,Q,K,O,M,A,E,C,G]
   ·linarith only[L,F,H,V,P,K,O,A,E,C,G,d,T]
   ·linarith only[L,F,H,V,P,K,O,A,E,C,G,T]
private theorem uDPc (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase370 i v k r e w g a c x D h)
 (b:h=32) : 0≤uvJ.value i v k r e g c x D:=by
 obtain ⟨B,d,P,f,C,j,l,L,M,N,E,O,m⟩:=U
 obtain ⟨Q,W,n,T,o,A,p,q,s,t,u,F,S,y,G⟩:=V
 have H:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,B,E,O,T,A,P,F,S,H,C,L,M]
 ·linarith only[K,B,E,Q,W,A,F,S,H,C,L,M,N]
 ·obtain G|G:=G
  ·linarith only[K,B,E,O,Q,A,F,G,H,C,L,M,N]
  ·linarith only[K,B,E,O,Q,A,P,F,G,H,C,L,N]
 ·linarith only[K,B,E,O,T,A,P,F,S,H,C,M,N]
theorem uApd (height:h=32) : uvJ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPZ base cur height
 ·exact uDPa base cur height
 ·exact uDPb base cur height
 ·exact uDPc base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72316

section ProofsEdgeRefund11x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyS : EdgeRate70 :=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9f (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=64) (W:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨K,o,M,p,L,b,n,j,q,G,N,T,P⟩:=l
 obtain ⟨F,U,d,O,s,t,u,B,A,C⟩:=m
 have E:0≤h-64 ∧ 0≤64-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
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
private theorem uB9g (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-64 ∧ 0≤64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uB9h (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase270 i v k r e w g a c x D h)
 (T:h=64) (F:0≤fund) (K:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨d,m,L,n,C,O,o,M,f,U,G,p,V⟩:=W
 obtain ⟨P,j,q,Q,A,s,t,u,y,z,Ua,l,N,Ub,Uc,Ud,Ue,B⟩:=b
 have E:0≤h-64 ∧ 0≤64-h:=by clear * - T;omega
 have hg:0<g:=by clear * - P T;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,V,C,O]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[H,K,F,G,Q,A,L,N,E,C,O,M]
   ·linarith only[A,B,E]
   ·linarith only[H,K,F,G,A,L,N,B,E,C,O,M]
  ·obtain A|A|A:=A
   ·linarith only[H,K,F,G,Q,A,L,N,E,C,O,M]
   ·linarith only[H,S,F,d,G,V,j,Q,A,B,E,C]
   ·linarith only[H,K,F,G,A,L,N,B,E,C,O,M]
  ·linarith only[H,K,F,G,P,L,l,N,B,E,C,M,f,U]
  ·linarith only[H,K,F,G,P,L,N,B,E,C,M,U]
private theorem uB9i (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (n:h=64) (H:0≤fund) (Q:8*k-4*w-34-31*i≤fund) : 0≤uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t,o,b,y,C,z,Ua,L,K,S,E,M,p⟩:=q
 obtain ⟨N,u,U,T,Ub,A,Uc,Ud,Ue,Uf,O,F,d,j,V⟩:=s
 have B:0≤h-64 ∧ 0≤64-h:=by clear * - n;omega
 have hg:0<g:=by clear * - N n;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,Q,H,E,M,T,A,F,d,j,B,C,L,K]
 ·linarith only[G,Q,H,E,N,A,F,d,j,B,C,L,K,S]
 ·obtain W|W:=lt_or_ge k 167
  ·obtain f|f:=lt_or_ge c 1
   ·obtain V|V:=V
    ·obtain O|O|O|O:=O
     ·linarith only[f,T,O,B]
     ·linarith only[G,Q,H,E,N,A,O,F,d,B,C,L,K,S]
     ·linarith only[G,Q,H,E,M,N,b,O,F,B,C,L,K,S]
     ·obtain P|P:=lt_or_ge i 1
      ·linarith only[W,P,o,N,O,F,B,L,K]
      ·obtain l|l:=lt_or_ge w 334
       ·linarith only[G,P,l,H,E,M,N,F,V,B,C,K,S]
       ·linarith only[G,f,l,H,o,E,M,T,A,b,B,C,L]
    ·linarith only[G,W,H,E,M,N,A,F,V,B,C,L,S]
   ·linarith only[G,W,f,H,E,M,N,A,F,B,C,L,K]
  ·obtain m|m:=lt_or_ge r 180
   ·linarith only[W,m,N,A,F,B,K]
   ·obtain U|U:=U
    ·linarith only[G,Q,H,E,M,U,T,A,b,F,B,C,L,K]
    ·obtain P|P:=lt_or_ge ((r-e)/2) 90
     ·linarith only[m,P,p,C]
     ·linarith only[G,P,H,t,E,M,p,u,U,T,B,C]
 ·linarith only[G,Q,E,M,T,A,b,F,d,j,B,C,K,S]
theorem uB9e (height:h=64) : uyS.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9f base cur height pos floor
 ·exact uB9g base cur height pos floor
 ·exact uB9h base cur height pos floor
 ·exact uB9i base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund11x72

section ProofsMoreEdge72row9_72378
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvK : EdgeRate70 :=⟨752,4991,-5743,-3384,5239,-7000,2256,0,1692,376⟩
private theorem uDPd (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨L,o,V,p,M,l,m,d,q,E,P,N,F⟩:=f
 obtain ⟨G,W,b,A,s,t,H,B,C,U⟩:=j
 have T:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 obtain O|O:=lt_or_ge ((r-e)/2) 0
 ·linarith only[O,F,M,l]
 ·obtain C|C|C:=C
  ·obtain b|b:=b
   ·linarith only[K,P,N,G,b,V,C,T,M,m,d,E]
   ·linarith only[K,L,P,N,G,b,V,C,T,M,d,E]
  ·obtain B|B|B|B:=B
   ·linarith only[K,O,L,P,F,G,W,V,B,C,T,M,E]
   ·linarith only[B,C,T]
   ·obtain Q|Q:=lt_or_ge k 97
    ·obtain A|A:=A
     ·obtain H|H|H|H:=H
      ·linarith only[K,L,P,N,G,W,A,H,B,M,E]
      ·linarith only[K,O,L,P,N,F,G,W,A,H,B,E]
      ·linarith only[K,O,P,N,F,G,W,A,H,B,M,E]
      ·linarith only[K,O,L,P,N,F,G,A,H,B,E]
     ·linarith only[Q,A,B,T]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,P,N,F,G,A,T,M,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,F,A,M]
      ·linarith only[K,S,L,P,N,F,G,A,V,B,E]
   ·obtain Q|Q:=lt_or_ge k 33
    ·obtain A|A:=A
     ·obtain H|H|H|H:=H
      ·linarith only[K,L,N,G,W,A,H,B,C,M,E]
      ·linarith only[K,O,L,N,F,G,W,A,H,B,C,E]
      ·linarith only[K,O,N,F,G,W,A,H,B,C,M,E]
      ·linarith only[K,O,L,N,F,G,A,H,B,C,E]
     ·linarith only[Q,A,C,T]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,N,F,G,A,B,T,M,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,F,A,M]
      ·linarith only[K,S,L,N,F,G,A,V,B,C,E]
  ·obtain U|U|U:=U
   ·obtain Q|Q:=lt_or_ge w 1
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,P,F,G,A,C,U,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,F,A,M]
      ·linarith only[K,Q,S,L,P,F,G,V,C,U,E]
    ·linarith only[K,O,Q,P,F,G,V,C,U,M,d,E]
   ·linarith only[C,U,T]
   ·linarith only[C,U,T]
private theorem uDPe (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPf (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (t:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨N,u,S,y,E,W,z,H,s,f,B,Ua,O⟩:=p
 obtain ⟨o,j,L,M,A,Ub,Uc,Ud,Ue,Uf,Ug,G,T,F,K,Uh,Ui,P⟩:=q
 have Q:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 ·linarith only[U,O,E,W]
 ·obtain b|b:=lt_or_ge r 53
  ·obtain P|P|P|P:=P
   ·obtain A|A|A:=A
    ·obtain F|F:=F
     ·obtain V|V:=lt_or_ge e 1
      ·linarith only[C,V,N,B,j,M,A,G,T,W,H]
      ·obtain l|l:=lt_or_ge k 1
       ·linarith only[C,U,V,l,B,O,M,A,S,G,F,H]
       ·obtain K|K:=K
        ·linarith only[C,U,l,N,B,O,M,A,F,K,E]
        ·obtain m|m:=lt_or_ge ((r-e)/2) 1
         ·linarith only[m,O,K,E]
         ·linarith only[C,m,N,B,O,M,A,S,G,F,E,H]
     ·linarith only[C,N,B,M,A,S,G,T,F,Q,E,H]
    ·linarith only[A,P,Q]
    ·linarith only[C,N,B,A,S,G,T,P,Q,E,W,H]
   ·obtain K|K:=K
    ·obtain L|L:=L
     ·obtain F|F:=F
      ·obtain A|A|A:=A
       ·obtain n|n:=lt_or_ge w 1
        ·linarith only[C,U,n,N,B,O,M,A,G,F,K]
        ·linarith only[C,U,n,B,O,M,A,G,F,K,E,H]
       ·linarith only[L,A,Q]
       ·linarith only[C,N,B,L,A,G,T,K,Q,E,W,H]
      ·linarith only[C,B,L,M,S,G,T,F,K,Q,E,H]
     ·obtain V|V:=lt_or_ge k 1
      ·linarith only[C,U,V,B,O,L,M,G,K,P,W,H]
      ·linarith only[C,U,V,N,B,O,L,M,K,P,E]
    ·obtain d|d:=lt_or_ge ((r-e)/2) 1
     ·linarith only[d,O,K,E]
     ·obtain L|L:=L
      ·obtain F|F:=F
       ·obtain A|A|A:=A
        ·linarith only[C,d,N,B,O,M,A,S,G,F,E,H]
        ·linarith only[L,A,Q]
        ·linarith only[C,N,B,L,A,S,G,T,K,Q,E,H]
       ·linarith only[C,B,j,L,M,S,G,T,F,Q,E,H]
      ·linarith only[C,d,N,B,O,L,M,S,G,P,E,H]
   ·linarith only[C,b,B,o,S,G,T,P,Q,E,H,s,f]
   ·linarith only[C,b,B,o,S,G,T,P,Q,E,H,f]
  ·linarith only[C,b,N,B,j,M,G,T,Q,E,H,f]
private theorem uDPg (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (d:h=32) : 0≤uvK.value i v k r e g c x D:=by
 obtain ⟨K,f,b,j,B,l,m,L,M,O,C,N,n⟩:=V
 obtain ⟨P,o,p,Q,q,A,s,t,u,y,z,E,S,T,F⟩:=W
 have G:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,K,C,N,Q,A,E,S,T,G,B,L,M]
 ·linarith only[H,K,C,P,A,E,S,T,G,B,L,M,O]
 ·obtain F|F:=F
  ·obtain U|U:=lt_or_ge r 90
   ·linarith only[H,U,C,N,P,A,E,F,G,B,L,M,O]
   ·linarith only[H,U,K,C,N,Q,A,E,F,G,B,L,M]
  ·linarith only[H,K,C,N,P,A,b,E,F,G,B,L,O]
 ·linarith only[H,K,C,N,Q,A,E,S,T,G,B,M,O]
theorem uApe (height:h=32) : uvK.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPd base cur height
 ·exact uDPe base cur height
 ·exact uDPf base cur height
 ·exact uDPg base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72378
