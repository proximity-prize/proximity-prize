import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsEdgeRefund6x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyW : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9z (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=16) (U:0≤fund) (S:8*k-4*w-34-31*i≤fund) : 0≤uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨M,o,N,p,L,m,n,f,q,H,O,V,F⟩:=j
 obtain ⟨G,W,b,P,s,t,u,B,A,C⟩:=l
 have E:0≤h-16 ∧ 0≤16-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - G d;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,F,L,m]
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·linarith only[K,U,O,V,G,b,N,A,E,L,n,f,H]
   ·obtain B|B|B|B:=B
    ·linarith only[K,S,Q,M,O,F,G,W,N,B,A,E,L,H]
    ·linarith only[B,A,E]
    ·linarith only[K,S,Q,M,O,V,F,G,W,N,B,E,L,H]
    ·linarith only[K,S,Q,M,V,F,G,W,N,B,A,E,L,H]
   ·obtain C|C|C:=C
    ·obtain P|P:=P
     ·linarith only[K,Q,U,M,O,F,G,P,C,H]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,F,P,L]
      ·linarith only[K,T,U,M,O,F,G,N,C,H]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[K,S,U,O,V,G,b,N,A,E,L,f,H]
   ·obtain B|B|B|B:=B
    ·linarith only[K,S,Q,M,O,F,G,W,N,B,A,E,L,H]
    ·linarith only[B,A,E]
    ·linarith only[K,S,Q,M,O,V,F,G,W,N,B,E,L,H]
    ·linarith only[K,S,Q,M,V,F,G,W,N,B,A,E,L,H]
   ·obtain C|C|C:=C
    ·obtain P|P:=P
     ·linarith only[K,Q,U,M,O,F,G,P,C,H]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,F,P,L]
      ·linarith only[K,T,U,M,O,F,G,N,C,H]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uB90 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund) : 0≤uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-16 ∧ 0≤16-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uB91 (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (V:h=16) (C:0≤fund) (K:8*k-4*w-34-31*i≤fund) : 0≤uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨W,n,G,o,L,Q,p,M,l,b,E,q,S⟩:=f
 obtain ⟨U,d,s,T,A,t,u,y,z,Ua,Ub,m,N,Uc,O,Ud,Ue,B⟩:=j
 have H:0≤h-16 ∧ 0≤16-h:=by clear * - V;omega
 have hg:0<g:=by clear * - U V;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,S,L,Q]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[F,K,P,C,E,S,d,T,A,G,N,H,M]
   ·linarith only[A,B,H]
   ·linarith only[F,K,C,E,A,G,N,B,H,L,Q,M]
  ·obtain A|A|A:=A
   ·linarith only[F,K,P,C,E,S,d,T,A,G,N,H,M]
   ·obtain O|O:=O
    ·linarith only[F,P,C,W,E,S,T,A,O,B,Q]
    ·linarith only[F,C,W,E,T,A,G,O,B,L]
   ·linarith only[F,K,C,E,A,G,N,B,H,L,Q,M]
  ·linarith only[F,K,C,E,U,G,m,N,B,H,L,M,l,b]
  ·linarith only[F,K,C,E,U,G,N,B,H,L,M,b]
private theorem uB92 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (f:h=16) (C:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨Q,n,S,o,O,q,s,E,F,T,G,K,j⟩:=l
 obtain ⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0≤h-16 ∧ 0≤16-h:=by clear * - f;omega
 have hg:0<g:=by clear * - L f;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,P,C,G,K,U,A,B,V,W,N,O,E,F]
 ·linarith only[H,P,C,G,L,A,B,V,W,N,O,E,F,T]
 ·obtain b|b:=lt_or_ge e 1
  ·linarith only[H,b,C,Q,G,K,L,p,A,B,E,F,T]
  ·obtain d|d:=lt_or_ge ((r-e)/2) 22
   ·linarith only[d,n,j,L,A,S,B,N,O,E,F]
   ·obtain M|M:=M
    ·linarith only[H,b,d,C,Q,G,K,j,U,A,B,M,N,E,F]
    ·linarith only[H,C,Q,G,K,L,A,S,B,M,O,E,T]
 ·linarith only[H,P,C,G,K,U,A,S,B,V,W,N,o,F]
theorem uB9y (height:h=16) : uyW.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9z base cur height pos floor
 ·exact uB90 base cur height pos floor
 ·exact uB91 base cur height pos floor
 ·exact uB92 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund6x72

section ProofsEdgeRefund7x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyX : EdgeRate70 :=⟨0,56,-56,-33,51,-68,22,0,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB94 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=16) (W:0≤fund) (S:8*k-4*w-34-31*i≤fund) : 0≤uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨L,o,N,p,M,m,n,f,q,H,O,U,F⟩:=j
 obtain ⟨G,V,b,P,s,t,u,B,A,C⟩:=l
 have E:0≤h-16 ∧ 0≤16-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - G d;omega
 suffices answer:0≤56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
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
private theorem uB95 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund) : 0≤uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0≤h-16 ∧ 0≤16-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0≤56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uB96 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (d:h=16) (F:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨N,o,T,p,E,V,q,Q,m,f,G,s,M⟩:=j
 obtain ⟨W,b,t,O,A,u,y,z,Ua,Ub,Uc,n,L,Ud,B,Ue,Uf,C⟩:=l
 have K:0≤h-16 ∧ 0≤16-h:=by clear * - d;omega
 have hg:0<g:=by clear * - W d;omega
 suffices answer:0≤56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,M,E,V]
 ·obtain C|C|C|C:=C
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·linarith only[H,S,F,N,G,M,O,A,L,B,K,E]
    ·linarith only[H,F,N,G,b,O,A,L,B,K,E]
   ·linarith only[A,C,K]
   ·linarith only[H,P,F,G,A,T,L,C,K,E,V,Q]
  ·obtain B|B:=B
   ·obtain A|A|A:=A
    ·linarith only[H,S,F,N,G,M,O,A,L,B,K,E]
    ·linarith only[H,S,F,N,G,M,O,A,B,C]
    ·linarith only[H,P,F,G,A,L,B,C,K,E,V,Q]
   ·obtain U|U:=lt_or_ge ((r-e)/2) 1
    ·linarith only[U,M,B,E]
    ·obtain A|A|A:=A
     ·linarith only[H,U,F,N,G,M,b,O,A,L,K,E]
     ·linarith only[H,U,F,N,G,M,b,O,A,C,E]
     ·linarith only[H,P,F,G,A,T,L,B,C,K,E,Q]
  ·linarith only[H,P,F,G,W,T,n,L,C,K,E,Q,m,f]
  ·linarith only[H,P,F,G,W,T,L,C,K,E,Q,f]
private theorem uB97 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (b:h=16) (H:0≤fund) (P:8*k-4*w-34-31*i≤fund) : 0≤uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨d,n,Q,o,C,p,q,K,L,f,E,M,j⟩:=l
 obtain ⟨S,s,N,T,t,A,u,y,z,Ua,Ub,F,U,V,O⟩:=m
 have B:0≤h-16 ∧ 0≤16-h:=by clear * - b;omega
 have hg:0<g:=by clear * - S b;omega
 suffices answer:0≤56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,P,H,E,M,T,A,F,U,V,B,C,K,L]
 ·linarith only[G,P,H,E,S,A,F,U,V,B,C,K,L,f]
 ·obtain W|W:=lt_or_ge ((r-e)/2) 22
  ·linarith only[W,n,j,S,A,Q,F,B,C,K,L]
  ·obtain O|O:=O
   ·obtain N|N:=N
    ·linarith only[G,P,H,E,M,N,T,A,Q,F,B,C,K,L]
    ·linarith only[G,W,H,d,E,M,j,N,T,O,B]
   ·linarith only[G,H,d,E,M,S,A,Q,F,O,B,C,K,f]
 ·linarith only[G,P,E,M,T,A,Q,F,U,V,B,C,L]
theorem uB93 (height:h=16) : uyX.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB94 base cur height pos floor
 ·exact uB95 base cur height pos floor
 ·exact uB96 base cur height pos floor
 ·exact uB97 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund7x72

section ProofsTEdgeCost7x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNG (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (m:h=16) : 0≤ur7.value i v k r e g c x D:=by
 obtain ⟨M,n,Q,o,E,d,l,V,p,F,N,S,O⟩:=f
 obtain ⟨G,W,T,A,q,s,t,C,B,L⟩:=j
 have H:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*0+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*0+11*c+3*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,O,E,d]
 ·obtain B|B|B:=B
  ·obtain T|T:=T
   ·linarith only[K,N,S,G,T,Q,B,H,E,l,V,F]
   ·linarith only[K,M,N,S,G,T,Q,B,H,E,V,F]
  ·obtain C|C|C|C:=C
   ·linarith only[K,P,M,N,O,G,W,Q,C,B,H,E,F]
   ·linarith only[C,B,H]
   ·obtain A|A:=A
    ·linarith only[K,P,M,N,S,O,G,W,A,C,H,E,F]
    ·linarith only[K,M,N,S,G,A,Q,C,H,E,F]
   ·obtain A|A:=A
    ·linarith only[K,P,M,S,O,G,W,A,C,B,H,E,F]
    ·linarith only[K,M,S,G,A,Q,C,B,H,E,F]
  ·obtain L|L|L:=L
   ·obtain U|U:=lt_or_ge k 1
    ·obtain A|A:=A
     ·linarith only[K,P,U,N,O,G,A,B,L,d,V,F]
     ·linarith only[U,A,B]
    ·obtain A|A:=A
     ·linarith only[K,P,U,M,N,O,G,A,L,E,F]
     ·obtain b|b:=lt_or_ge ((r-e)/2) 1
      ·linarith only[b,O,A,E]
      ·linarith only[K,b,M,N,O,G,A,Q,B,L,F]
   ·linarith only[B,L,H]
   ·linarith only[B,L,H]
private theorem uDNH (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0≤ur7.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDNI (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (o:h=16) : 0≤ur7.value i v k r e g c x D:=by
 obtain ⟨O,p,M,q,C,V,s,G,l,d,E,t,Q⟩:=m
 obtain ⟨f,W,b,P,A,u,y,z,Ua,Ub,Uc,H,S,N,L,Ud,Ue,B⟩:=n
 have K:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,Q,C,V]
 ·obtain N|N:=N
  ·obtain B|B|B|B:=B
   ·obtain A|A|A:=A
    ·linarith only[F,T,O,E,Q,W,P,A,H,N,K,C,G]
    ·linarith only[A,B,K]
    ·linarith only[F,E,W,A,H,S,B,K,C,V,G]
   ·obtain U|U:=lt_or_ge k 1
    ·obtain A|A|A:=A
     ·linarith only[F,T,U,E,Q,P,A,M,H,N,K,V,G]
     ·obtain L|L:=L
      ·linarith only[F,T,U,E,Q,P,A,H,L,B,V,G]
      ·linarith only[F,U,E,P,A,M,H,L,B,C,G]
     ·linarith only[F,U,E,A,M,H,S,B,K,C,V,G]
    ·obtain L|L:=L
     ·obtain A|A|A:=A
      ·linarith only[F,T,U,O,E,Q,P,A,N,L,K,C]
      ·linarith only[F,T,U,O,E,Q,P,A,L,B,C]
      ·linarith only[F,O,E,A,H,S,L,B,K,C,V,G]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,Q,L,C]
      ·obtain A|A|A:=A
       ·linarith only[F,j,O,E,Q,W,P,A,H,N,K,C,G]
       ·linarith only[F,j,O,E,Q,P,A,M,H,B,C,G]
       ·linarith only[F,O,E,A,M,H,S,L,B,K,C,G]
   ·linarith only[F,O,E,f,M,H,N,B,K,C,G,l,d]
   ·linarith only[F,O,E,f,M,H,N,B,K,C,G,d]
  ·obtain B|B|B|B:=B
   ·linarith only[F,E,W,P,M,H,S,N,B,K,C,G]
   ·obtain b|b:=b
    ·linarith only[F,E,W,b,P,M,H,S,N,K,C,G]
    ·linarith only[F,E,W,b,P,M,H,N,B,K,C,G]
   ·linarith only[F,O,E,f,M,H,S,B,K,C,G,l,d]
   ·linarith only[F,O,E,f,M,H,S,B,K,C,G,d]
private theorem uDNJ (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=16) : 0≤ur7.value i v k r e g c x D:=by
 obtain ⟨H,m,M,p,K,q,s,L,N,T,B,O,d⟩:=j
 obtain ⟨U,f,P,Q,t,A,u,y,z,Ua,C,E,V,n,S⟩:=l
 have F:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,H,B,O,Q,A,M,E,V,F,K,L,N]
 ·linarith only[G,H,B,U,f,A,E,V,F,K,L,N,T]
 ·obtain W|W:=lt_or_ge r 45
  ·linarith only[W,m,U,A,M,E,F,L,N]
  ·obtain C|C|C|C:=C
   ·linarith only[G,H,B,O,Q,A,M,C,E,F,K,L,N]
   ·linarith only[G,W,H,B,M,C,E,V,K,L,N,T]
   ·linarith only[G,H,B,O,U,M,C,E,F,K,L,N,T]
   ·obtain P|P:=P
    ·linarith only[G,H,B,O,P,Q,A,M,E,F,K,L,N]
    ·obtain S|S:=S
     ·linarith only[G,W,H,B,O,P,Q,C,S,F,K,L]
     ·obtain b|b:=lt_or_ge ((r-e)/2) 23
      ·linarith only[G,b,B,O,d,U,A,M,E,S,F,K,L,T]
      ·linarith only[G,b,H,B,O,d,f,P,Q,M,C,E,S,F]
 ·linarith only[G,H,B,O,Q,A,E,V,n,F,K,N,T]
theorem uATE (height:h=16) : ur7.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNG base cur height
 ·exact uDNH base cur height
 ·exact uDNI base cur height
 ·exact uDNJ base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost7x70

section ProofsTEdgeCost5x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDM8 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16) : 0≤uyN.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*0+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*0+5*c+1*x):=by clear * - hn;omega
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
private theorem uDM9 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0≤uyN.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDNA (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (j:h=16) : 0≤uyN.value i v k r e g c x D:=by
 obtain ⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain ⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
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
private theorem uDNB (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (p:h=16) : 0≤uyN.value i v k r e g c x D:=by
 obtain ⟨F,n,o,S,q,s,t,G,M,O,B,H,j⟩:=l
 obtain ⟨Q,P,u,T,y,A,z,Ua,Ub,Uc,K,L,U,b,N⟩:=m
 have C:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[E,F,B,H,T,A,L,U,b,C,S,G,M]
 ·linarith only[E,F,B,Q,A,L,U,b,C,S,G,M,O]
 ·obtain N|N:=N
  ·obtain d|d:=lt_or_ge k 43
   ·obtain K|K|K|K:=K
    ·linarith only[E,d,F,B,H,P,T,A,K,L,C,G,M]
    ·linarith only[E,F,B,Q,P,A,K,L,U,C,G,M,O]
    ·linarith only[E,F,B,H,Q,P,K,L,N,C,G,M,O]
    ·obtain V|V:=lt_or_ge r 45
     ·linarith only[E,V,n,B,H,Q,A,L,C,S,G,M,O]
     ·obtain W|W:=lt_or_ge c 1
      ·obtain f|f:=lt_or_ge ((r-e)/2) 23
       ·linarith only[E,V,W,f,F,B,H,j,T,K,N,C,G]
       ·linarith only[E,W,f,F,B,H,j,P,T,K,C,S,G]
      ·linarith only[E,V,W,F,B,H,P,A,L,N,C,G,M]
   ·linarith only[E,d,F,B,H,Q,P,A,L,N,C,M,O]
  ·linarith only[E,F,B,H,Q,P,A,o,L,N,C,G,O]
 ·linarith only[E,F,B,H,T,A,L,U,b,C,S,M,O]
theorem uB9V (height:h=16) : uyN.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDM8 base cur height
 ·exact uDM9 base cur height
 ·exact uDNA base cur height
 ·exact uDNB base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost5x70

section ProofsTEdgeCost6x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNC (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16) : 0≤uyO.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+1*x):=by clear * - hn;omega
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
private theorem uDND (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0≤uyO.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDNE (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (j:h=16) : 0≤uyO.value i v k r e g c x D:=by
 obtain ⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain ⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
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
private theorem uDNF (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=16) : 0≤uyO.value i v k r e g c x D:=by
 obtain ⟨E,m,n,T,p,q,s,F,M,O,B,K,f⟩:=j
 obtain ⟨U,P,Q,S,t,A,u,y,z,Ua,G,L,V,b,N⟩:=l
 have H:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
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
theorem uB9W (height:h=16) : uyO.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNC base cur height
 ·exact uDND base cur height
 ·exact uDNE base cur height
 ·exact uDNF base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvH : EdgeRate70 :=⟨2022,13554,-15576,-9097,20000,-18899,6065,0,4549,1011⟩
private theorem uDPN (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16) : 0≤uvH.value i v k r e g c x D:=by
 obtain ⟨L,o,W,p,N,f,m,d,q,E,P,O,M⟩:=j
 obtain ⟨F,V,b,A,s,t,G,C,H,U⟩:=l
 have B:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,M,N,f]
 ·obtain H|H|H:=H
  ·obtain b|b:=b
   ·linarith only[K,P,O,F,b,W,H,B,N,m,d,E]
   ·linarith only[K,L,P,O,F,b,W,H,B,N,d,E]
  ·obtain C|C|C|C:=C
   ·linarith only[K,Q,L,P,M,F,V,W,C,H,B,N,E]
   ·linarith only[C,H,B]
   ·obtain S|S:=lt_or_ge k 49
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[K,L,P,O,F,V,A,G,C,B,N,E]
      ·linarith only[K,Q,L,P,O,M,F,V,A,G,C,B,E]
      ·linarith only[K,L,P,O,F,V,A,G,C,B,N,E]
      ·linarith only[K,Q,L,P,O,M,F,A,G,C,B,E]
     ·linarith only[S,A,C,B]
    ·obtain A|A:=A
     ·linarith only[K,Q,S,L,P,O,M,F,A,B,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,M,A,N]
      ·linarith only[K,T,L,P,O,M,F,A,W,C,B,E]
   ·obtain S|S:=lt_or_ge k 17
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[K,L,O,F,V,A,G,C,H,B,N,E]
      ·linarith only[K,Q,L,O,M,F,V,A,G,C,H,B,E]
      ·linarith only[K,L,O,F,V,A,G,C,H,B,N,E]
      ·linarith only[K,Q,L,O,M,F,A,G,C,H,B,E]
     ·linarith only[S,A,H,B]
    ·obtain A|A:=A
     ·linarith only[K,Q,S,L,O,M,F,A,C,B,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,M,A,N]
      ·linarith only[K,T,L,O,M,F,A,W,C,H,B,E]
  ·obtain U|U|U:=U
   ·obtain S|S:=lt_or_ge k 1
    ·linarith only[K,Q,S,L,P,M,F,H,U,f,d,E]
    ·obtain A|A:=A
     ·linarith only[K,Q,S,L,P,M,F,A,U,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,M,A,N]
      ·linarith only[K,T,L,P,M,F,A,W,H,U,E]
   ·linarith only[H,U,B]
   ·linarith only[H,U,B]
private theorem uDPO (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0≤uvH.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPP (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (q:h=16) : 0≤uvH.value i v k r e g c x D:=by
 obtain ⟨L,b,P,s,K,d,t,Q,p,f,F,u,S⟩:=n
 obtain ⟨m,y,E,M,A,z,Ua,Ub,Uc,Ud,Ue,H,T,C,N,Uf,Ug,O⟩:=o
 have B:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·linarith only[W,S,K,d]
 ·obtain j|j:=lt_or_ge w 18
  ·obtain O|O|O|O:=O
   ·obtain C|C:=C
    ·obtain A|A|A:=A
     ·obtain V|V:=lt_or_ge w 1
      ·obtain N|N:=N
       ·linarith only[G,W,V,L,F,S,M,A,H,C,N,B]
       ·obtain l|l:=lt_or_ge ((r-e)/2) 1
        ·linarith only[l,S,N,K]
        ·linarith only[G,V,l,L,F,S,M,A,P,H,C,B]
      ·linarith only[G,W,V,b,F,S,M,A,H,C,B,K,Q]
     ·linarith only[A,O,B]
     ·linarith only[G,L,F,A,P,H,T,O,B,K,d,Q]
    ·linarith only[G,L,F,M,P,H,T,C,O,B,K,Q]
   ·obtain U|U:=lt_or_ge w 1
    ·obtain N|N:=N
     ·obtain E|E:=E
      ·obtain C|C:=C
       ·obtain A|A|A:=A
        ·linarith only[G,W,U,L,F,S,M,A,H,C,N,B]
        ·linarith only[E,A,B]
        ·linarith only[G,L,F,E,A,H,T,N,B,K,d,Q]
       ·linarith only[G,U,L,F,E,M,H,T,C,N,B,K]
      ·linarith only[G,W,U,L,F,S,E,M,H,N,O,B]
     ·obtain V|V:=lt_or_ge ((r-e)/2) 1
      ·linarith only[V,S,N,K]
      ·obtain E|E:=E
       ·obtain C|C:=C
        ·obtain A|A|A:=A
         ·linarith only[G,U,V,L,F,S,M,A,P,H,C,B]
         ·linarith only[E,A,B]
         ·linarith only[G,L,F,E,A,P,H,T,N,B,K,Q]
        ·linarith only[G,U,L,F,E,M,P,H,T,C,B,K]
       ·linarith only[G,U,V,L,F,S,E,M,P,H,O,B]
    ·obtain E|E:=E
     ·obtain C|C:=C
      ·obtain A|A|A:=A
       ·linarith only[G,W,U,b,F,S,M,A,H,C,B,K,Q]
       ·linarith only[E,A,B]
       ·linarith only[G,U,F,E,A,P,H,T,B,K,d,Q]
      ·linarith only[G,L,F,E,M,P,H,T,C,B,K,Q]
     ·linarith only[G,W,U,b,F,S,E,M,H,O,B,K,Q]
   ·linarith only[G,j,L,F,m,P,T,O,B,K,Q,p,f]
   ·linarith only[G,L,F,m,P,H,T,O,B,K,Q,f]
  ·linarith only[G,j,b,F,M,P,H,T,B,K,Q,f]
private theorem uDPQ (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (f:h=16) : 0≤uvH.value i v k r e g c x D:=by
 obtain ⟨H,b,d,j,B,l,m,O,K,L,C,M,n⟩:=V
 obtain ⟨P,o,p,U,q,A,s,t,u,y,z,E,Q,S,N⟩:=W
 have F:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,H,C,M,U,A,E,Q,S,F,B,O,K]
 ·linarith only[G,H,C,P,A,E,Q,S,F,B,O,K,L]
 ·obtain N|N:=N
  ·obtain T|T:=lt_or_ge k 42
   ·linarith only[G,T,b,C,M,P,A,E,F,B,O,K,L]
   ·linarith only[G,T,H,C,M,P,A,E,N,F,B,K,L]
  ·linarith only[G,H,C,M,P,A,d,E,N,F,B,O,L]
 ·linarith only[G,H,C,M,U,A,E,Q,S,F,B,K,L]
theorem uApb (height:h=16) : uvH.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPN base cur height
 ·exact uDPO base cur height
 ·exact uDPP base cur height
 ·exact uDPQ base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost6x70
