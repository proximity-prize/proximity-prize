import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsTEdgeCost9x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNO (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (m:h=32) : 0≤uyQ.value i v k r e g c x D:=by
 obtain ⟨M,n,Q,o,E,d,l,U,p,F,N,S,O⟩:=f
 obtain ⟨G,V,T,B,q,s,t,C,A,H⟩:=j
 have K:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,O,E,d]
 ·obtain A|A|A:=A
  ·obtain T|T:=T
   ·linarith only[L,N,S,G,T,Q,A,K,E,l,U,F]
   ·linarith only[L,M,N,S,G,T,Q,A,K,E,U,F]
  ·obtain C|C|C|C:=C
   ·linarith only[L,P,M,N,O,G,V,Q,C,A,K,E,F]
   ·linarith only[C,A,K]
   ·obtain B|B:=B
    ·linarith only[L,P,M,N,S,O,G,V,B,C,K,E,F]
    ·linarith only[L,M,N,S,G,B,Q,C,K,E,F]
   ·linarith only[L,P,M,S,O,G,V,Q,C,A,K,E,F]
  ·obtain H|H|H:=H
   ·obtain W|W:=lt_or_ge k 1
    ·linarith only[L,P,W,M,N,O,G,A,H,d,U,F]
    ·obtain B|B:=B
     ·linarith only[L,P,W,M,N,O,G,B,H,E,F]
     ·obtain b|b:=lt_or_ge ((r-e)/2) 1
      ·linarith only[b,O,B,E]
      ·linarith only[L,b,M,N,O,G,B,Q,A,H,F]
   ·linarith only[A,H,K]
   ·linarith only[A,H,K]
private theorem uDNP (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0≤uyQ.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDNQ (y:EdgeCore70 i v k r e w g a c x D h) (z:EdgeCase270 i v k r e w g a c x D h)
 (Ub:h=32) : 0≤uyQ.value i v k r e g c x D:=by
 obtain ⟨G,n,S,Uc,C,W,Ud,H,Ua,d,A,Ue,K⟩:=y
 obtain ⟨f,b,U,L,E,Uf,Ug,Uh,Ui,Uj,Uk,F,T,N,M,Ul,Um,O⟩:=z
 have P:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have B:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 obtain V|V:=lt_or_ge ((r-e)/2) 0
 ·linarith only[V,K,C,W]
 ·obtain o|o:=lt_or_ge D 76
  ·linarith only[B,o,G,A,f,b,F,T,P,C,H,d]
  ·obtain j|j:=lt_or_ge w 34
   ·obtain l|l:=lt_or_ge ((r-e)/2) 26
    ·obtain m|m:=lt_or_ge D 77
     ·linarith only[B,j,l,m,A,K,f,S,F,T,P,C,d]
     ·obtain O|O|O|O:=O
      ·obtain N|N:=N
       ·obtain E|E|E:=E
        ·obtain p|p:=lt_or_ge e 1
         ·linarith only[B,p,G,A,b,L,E,F,T,W,H]
         ·obtain Q|Q:=lt_or_ge k 1
          ·linarith only[B,V,p,Q,n,A,K,L,E,F,N,H]
          ·obtain M|M:=M
           ·linarith only[B,V,Q,G,A,K,L,E,N,M,C]
           ·obtain q|q:=lt_or_ge ((r-e)/2) 1
            ·linarith only[q,K,M,C]
            ·linarith only[B,q,G,A,K,L,E,S,F,N,C,H]
        ·linarith only[E,O,P]
        ·linarith only[B,G,A,E,S,F,T,O,P,C,W,H]
       ·linarith only[B,G,A,L,S,F,T,N,O,P,C,H]
      ·obtain U|U:=U
       ·obtain N|N:=N
        ·obtain E|E|E:=E
         ·obtain Q|Q:=lt_or_ge e 1
          ·linarith only[B,Q,G,A,b,L,E,F,T,W,H]
          ·obtain s|s:=lt_or_ge k 1
           ·linarith only[B,V,s,Q,n,A,K,L,E,F,N,H]
           ·obtain M|M:=M
            ·linarith only[B,V,s,G,A,K,L,E,N,M,C]
            ·obtain t|t:=lt_or_ge ((r-e)/2) 1
             ·linarith only[t,K,M,C]
             ·linarith only[B,t,G,A,K,L,E,S,F,N,C,H]
         ·linarith only[U,E,P]
         ·linarith only[B,G,A,b,U,E,F,T,P,C,W,H]
        ·linarith only[B,G,A,U,L,S,F,T,N,P,C,H]
       ·obtain u|u:=lt_or_ge k 1
        ·linarith only[B,V,u,G,A,K,U,L,F,O,W,H]
        ·obtain M|M:=M
         ·linarith only[B,V,u,G,A,K,U,L,M,O,C]
         ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
          ·linarith only[Q,K,M,C]
          ·linarith only[B,Q,G,A,K,U,L,S,F,O,C,H]
      ·linarith only[B,m,G,A,f,b,F,O,P,C,H,Ua,d]
      ·linarith only[B,l,m,A,K,f,b,S,F,O,C,H,d]
    ·linarith only[B,o,j,l,G,A,K,L,S,F,T,P,C]
   ·linarith only[B,j,n,A,L,S,F,T,P,C,H,d]
private theorem uDNR (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (f:h=32) : 0≤uyQ.value i v k r e g c x D:=by
 obtain ⟨H,b,d,j,B,l,m,K,L,O,C,M,n⟩:=V
 obtain ⟨P,o,p,Q,q,A,s,t,u,y,z,E,S,T,N⟩:=W
 have F:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,H,C,M,Q,A,E,S,T,F,B,K,L]
 ·linarith only[G,H,C,P,A,E,S,T,F,B,K,L,O]
 ·obtain N|N:=N
  ·obtain U|U:=lt_or_ge r 90
   ·linarith only[G,U,b,C,M,P,A,E,F,B,K,L,O]
   ·linarith only[G,U,H,C,M,Q,A,E,N,F,B,K,L]
  ·linarith only[G,H,C,M,P,A,d,E,N,F,B,K,O]
 ·linarith only[G,H,C,M,Q,A,E,S,T,F,B,L,O]
theorem uB9Y (height:h=32) : uyQ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNO base cur height
 ·exact uDNP base cur height
 ·exact uDNQ base cur height
 ·exact uDNR base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxr : EdgeRate70 :=⟨82,541,-623,-367,800,-754,245,0,183,41⟩
private theorem uDPh (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32) : 0≤uxr.value i v k r e g c x D:=by
 obtain ⟨L,o,W,p,N,f,m,d,q,E,P,O,M⟩:=j
 obtain ⟨F,V,b,A,s,t,G,C,H,U⟩:=l
 have B:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,M,N,f]
 ·obtain H|H|H:=H
  ·obtain b|b:=b
   ·linarith only[K,P,O,F,b,W,H,B,N,m,d,E]
   ·linarith only[K,L,P,O,F,b,W,H,B,N,d,E]
  ·obtain C|C|C|C:=C
   ·linarith only[K,Q,L,P,M,F,V,W,C,H,B,N,E]
   ·linarith only[C,H,B]
   ·obtain S|S:=lt_or_ge k 97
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
   ·obtain S|S:=lt_or_ge k 33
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
private theorem uDPi (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0≤uxr.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPj (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (s:h=32) : 0≤uxr.value i v k r e g c x D:=by
 obtain ⟨H,f,S,t,C,j,u,N,p,l,E,y,Q⟩:=n
 obtain ⟨m,q,K,O,A,z,Ua,Ub,Uc,Ud,Ue,G,T,B,L,Uf,Ug,P⟩:=o
 have M:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 ·linarith only[U,Q,C,j]
 ·obtain W|W:=lt_or_ge w 34
  ·obtain P|P|P|P:=P
   ·obtain B|B:=B
    ·obtain A|A|A:=A
     ·obtain b|b:=lt_or_ge w 1
      ·obtain L|L:=L
       ·linarith only[F,U,b,H,E,Q,O,A,G,B,L]
       ·obtain V|V:=lt_or_ge ((r-e)/2) 1
        ·linarith only[V,Q,L,C]
        ·linarith only[F,b,V,H,E,Q,O,A,S,G,B]
      ·linarith only[F,U,b,f,E,Q,O,A,G,B,C,N]
     ·linarith only[A,P,M]
     ·linarith only[F,H,E,A,S,G,T,P,M,C,j,N]
    ·linarith only[F,H,E,O,S,G,T,B,P,M,C,N]
   ·obtain L|L:=L
    ·obtain K|K:=K
     ·obtain B|B:=B
      ·obtain A|A|A:=A
       ·obtain V|V:=lt_or_ge w 1
        ·linarith only[F,U,V,H,E,Q,O,A,G,B,L]
        ·linarith only[F,U,V,f,E,Q,O,A,G,B,C,N]
       ·linarith only[K,A,M]
       ·linarith only[F,H,E,K,A,G,T,L,M,C,j,N]
      ·linarith only[F,H,E,K,O,G,T,B,L,M,C,N]
     ·linarith only[F,U,H,E,Q,K,O,G,L,P,M,C,N]
    ·obtain d|d:=lt_or_ge ((r-e)/2) 1
     ·linarith only[d,Q,L,C]
     ·obtain K|K:=K
      ·obtain B|B:=B
       ·obtain A|A|A:=A
        ·linarith only[F,d,H,E,Q,O,A,S,G,B,C,N]
        ·linarith only[K,A,M]
        ·linarith only[F,H,E,K,A,S,G,T,L,M,C,N]
       ·linarith only[F,H,E,q,K,O,G,T,B,M,C,N]
      ·linarith only[F,d,H,E,Q,K,O,S,G,P,M,C,N]
   ·linarith only[F,W,H,E,m,S,T,P,M,C,N,p,l]
   ·linarith only[F,W,H,E,m,S,G,T,P,M,C,l]
  ·linarith only[F,W,f,E,O,S,G,T,M,C,N,l]
private theorem uDPk (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (f:h=32) : 0≤uxr.value i v k r e g c x D:=by
 obtain ⟨H,b,d,j,B,l,m,K,L,O,C,M,n⟩:=V
 obtain ⟨P,o,p,Q,q,A,s,t,u,y,z,E,S,T,N⟩:=W
 have F:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,H,C,M,Q,A,E,S,T,F,B,K,L]
 ·linarith only[G,H,C,P,A,E,S,T,F,B,K,L,O]
 ·obtain N|N:=N
  ·obtain U|U:=lt_or_ge r 90
   ·linarith only[G,U,b,C,M,P,A,E,F,B,K,L,O]
   ·linarith only[G,U,H,C,M,Q,A,E,N,F,B,K,L]
  ·linarith only[G,H,C,M,P,A,d,E,N,F,B,K,O]
 ·linarith only[G,H,C,M,Q,A,E,S,T,F,B,L,O]
theorem uBUV (height:h=32) : uxr.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPh base cur height
 ·exact uDPi base cur height
 ·exact uDPj base cur height
 ·exact uDPk base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost9x70

section ProofsTEdgeCost11x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMY (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=64) : 0≤uyF.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,L,M,f]
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·linarith only[H,O,N,E,b,W,G,T,M,m,d,C]
   ·linarith only[H,K,O,N,E,b,W,G,T,M,d,C]
  ·obtain B|B|B|B:=B
   ·linarith only[H,P,K,O,L,E,V,W,B,G,T,M,C]
   ·linarith only[B,G,T]
   ·obtain Q|Q:=lt_or_ge k 193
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
   ·obtain Q|Q:=lt_or_ge k 65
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
private theorem uDMZ (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=64) : 0≤uyF.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDMa (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (p:h=64) : 0≤uyF.value i v k r e g c x D:=by
 obtain ⟨K,l,Q,q,B,U,s,L,o,V,C,t,N⟩:=m
 obtain ⟨j,W,u,O,A,y,z,Ua,Ub,Uc,Ud,E,M,Ue,P,Uf,Ug,F⟩:=n
 have H:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,N,B,U]
 ·obtain b|b:=lt_or_ge w 67
  ·obtain d|d:=lt_or_ge D 155
   ·linarith only[G,b,d,K,C,j,W,E,M,H,B,V]
   ·obtain F|F|F|F:=F
    ·obtain A|A|A:=A
     ·linarith only[G,S,K,C,N,O,A,Q,E,M,H,B,L]
     ·linarith only[A,F,H]
     ·linarith only[G,K,C,W,A,E,M,F,H,B,U,L]
    ·obtain T|T:=lt_or_ge w 1
     ·obtain P|P:=P
      ·obtain A|A|A:=A
       ·linarith only[G,S,K,C,N,O,A,E,M,P,H,B,L]
       ·linarith only[G,S,T,K,C,N,O,A,E,P,F]
       ·linarith only[G,K,C,A,E,M,P,F,H,B,U,L]
      ·obtain f|f:=lt_or_ge ((r-e)/2) 1
       ·linarith only[f,N,P,B]
       ·obtain A|A|A:=A
        ·linarith only[G,f,K,C,N,O,A,Q,E,M,H,B,L]
        ·linarith only[G,T,f,K,C,N,O,A,Q,E,F]
        ·linarith only[G,K,C,W,A,E,M,P,F,H,B,L]
     ·obtain A|A|A:=A
      ·linarith only[G,S,T,C,N,O,A,Q,E,M,H,B,L]
      ·linarith only[G,S,T,l,C,N,O,A,E,F,B,L]
      ·linarith only[G,T,C,A,Q,E,M,F,H,B,U,L]
    ·linarith only[G,d,K,C,j,Q,E,F,H,B,L,o,V]
    ·linarith only[G,b,d,K,C,j,W,E,F,H,B,V]
  ·linarith only[G,b,l,C,O,Q,E,M,H,B,L,V]
private theorem uDMb (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=64) : 0≤uyF.value i v k r e g c x D:=by
 obtain ⟨L,b,P,p,E,q,s,F,G,d,H,M,f⟩:=j
 obtain ⟨S,m,t,N,u,A,y,z,Ua,Ub,Uc,B,T,n,O⟩:=l
 have C:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,L,H,M,N,A,P,B,T,C,E,F,G]
 ·linarith only[K,L,H,S,m,A,B,T,C,E,F,G,d]
 ·obtain U|U:=lt_or_ge r 179
  ·linarith only[U,b,S,A,P,B,C,F,G]
  ·obtain V|V:=lt_or_ge i 1
   ·obtain Q|Q:=lt_or_ge r 180
    ·linarith only[V,Q,b,S,A,B,C,F,G]
    ·obtain O|O:=O
     ·linarith only[K,Q,L,H,M,N,A,B,O,C,E,F,G]
     ·obtain W|W:=lt_or_ge ((r-e)/2) 90
      ·linarith only[Q,W,f,E]
      ·linarith only[K,W,L,H,M,f,N,A,P,B,O,C,E,F]
   ·linarith only[K,U,V,H,M,N,A,P,B,C,E,F,G]
 ·linarith only[K,L,H,M,N,A,B,T,n,C,E,G,d]
theorem uB9M (height:h=64) : uyF.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMY base cur height
 ·exact uDMZ base cur height
 ·exact uDMa base cur height
 ·exact uDMb base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxi : EdgeRate70 :=⟨102623,675697,-778316,-461795,1000000,-942298,307865,0,230898,51311⟩
private theorem uDOT (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=64) : 0≤uxi.value i v k r e g c x D:=by
 obtain ⟨L,o,W,p,N,f,m,d,q,E,P,O,M⟩:=j
 obtain ⟨F,U,b,A,s,t,G,C,H,V⟩:=l
 have B:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,M,N,f]
 ·obtain H|H|H:=H
  ·obtain b|b:=b
   ·linarith only[K,P,O,F,b,W,H,B,N,m,d,E]
   ·linarith only[K,L,P,O,F,b,W,H,B,N,d,E]
  ·obtain C|C|C|C:=C
   ·linarith only[K,Q,L,P,M,F,U,W,C,H,B,N,E]
   ·linarith only[C,H,B]
   ·obtain S|S:=lt_or_ge k 193
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[K,L,P,O,F,U,A,G,C,B,N,E]
      ·linarith only[K,Q,L,P,O,M,F,U,A,G,C,B,E]
      ·linarith only[K,L,P,O,F,U,A,G,C,B,N,E]
      ·linarith only[K,Q,L,P,O,M,F,U,A,G,C,B,E]
     ·linarith only[S,A,C,B]
    ·obtain A|A:=A
     ·linarith only[K,Q,S,L,P,O,M,F,A,B,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,M,A,N]
      ·linarith only[K,T,L,P,O,M,F,A,W,C,B,E]
   ·obtain S|S:=lt_or_ge k 65
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[K,L,O,F,U,A,G,C,H,B,N,E]
      ·linarith only[K,Q,L,O,M,F,U,A,G,C,H,B,E]
      ·linarith only[K,L,O,F,U,A,G,C,H,B,N,E]
      ·linarith only[K,Q,L,O,M,F,U,A,G,C,H,B,E]
     ·linarith only[S,A,H,B]
    ·obtain A|A:=A
     ·linarith only[K,Q,S,L,O,M,F,A,C,B,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,M,A,N]
      ·linarith only[K,T,L,O,M,F,A,W,C,H,B,E]
  ·obtain V|V|V:=V
   ·obtain S|S:=lt_or_ge k 1
    ·linarith only[K,Q,S,L,P,M,F,H,V,f,d,E]
    ·obtain A|A:=A
     ·linarith only[K,Q,S,L,P,M,F,A,V,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,M,A,N]
      ·linarith only[K,T,L,P,M,F,A,W,H,V,d,E]
   ·linarith only[H,V,B]
   ·linarith only[H,V,B]
private theorem uDOU (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=64) : 0≤uxi.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDOV (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (s:h=64) : 0≤uxi.value i v k r e g c x D:=by
 obtain ⟨K,f,N,t,H,b,u,L,n,V,E,y,S⟩:=p
 obtain ⟨W,j,d,P,A,z,Ua,Ub,Uc,Ud,Ue,G,T,M,Q,Uf,Ug,B⟩:=q
 have C:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 ·linarith only[U,S,H,b]
 ·obtain l|l:=lt_or_ge w 67
  ·obtain M|M:=M
   ·obtain O|O:=lt_or_ge w 1
    ·obtain B|B|B|B:=B
     ·obtain A|A|A:=A
      ·obtain Q|Q:=Q
       ·linarith only[F,U,O,K,E,S,P,A,G,M,Q,C,L]
       ·obtain o|o:=lt_or_ge ((r-e)/2) 1
        ·linarith only[o,S,Q,H]
        ·linarith only[F,O,o,K,E,S,j,P,A,N,G,M,C]
      ·linarith only[A,B,C]
      ·linarith only[F,K,E,A,N,G,T,B,C,H,b,L]
     ·obtain Q|Q:=Q
      ·obtain A|A|A:=A
       ·linarith only[F,U,O,K,E,S,P,A,G,M,Q,C,L]
       ·linarith only[F,U,O,K,E,S,P,A,G,Q,B,C,L]
       ·linarith only[F,K,E,A,G,T,Q,B,C,H,b,L]
      ·obtain m|m:=lt_or_ge ((r-e)/2) 1
       ·linarith only[m,S,Q,H]
       ·obtain A|A|A:=A
        ·linarith only[F,O,m,K,E,S,j,P,A,N,G,M,C]
        ·linarith only[F,O,m,K,E,S,j,P,A,N,G,B,C]
        ·linarith only[F,K,E,A,N,G,T,Q,B,C,H,L]
     ·clear * - O K E W N G M B C H n V F; omega
     ·linarith only[F,O,K,E,W,N,G,M,B,C,H,V]
    ·obtain B|B|B|B:=B
     ·obtain A|A|A:=A
      ·linarith only[F,U,O,f,E,S,P,A,G,M,C,H,L]
      ·linarith only[A,B,C]
      ·linarith only[F,O,E,A,N,G,T,B,C,H,b,L]
     ·obtain A|A|A:=A
      ·linarith only[F,U,O,f,E,S,P,A,G,M,C,H,L]
      ·linarith only[F,U,O,f,E,S,P,A,G,B,C,H,L]
      ·linarith only[F,O,K,E,A,G,T,B,C,H,b,L]
     ·linarith only[F,K,E,W,N,G,M,B,C,H,L,n,V]
     ·linarith only[F,K,E,W,N,G,M,B,C,H,L,V]
   ·obtain B|B|B|B:=B
    ·linarith only[F,K,E,P,N,G,T,M,B,C,H,L]
    ·obtain d|d:=d
     ·linarith only[F,K,E,d,P,N,G,T,M,C,H,L]
     ·linarith only[F,K,E,d,P,N,G,M,B,C,H,L]
    ·linarith only[F,l,K,E,W,N,T,B,C,H,L,n,V]
    ·linarith only[F,l,K,E,W,j,G,T,B,C,H,V]
  ·linarith only[F,l,f,E,P,N,G,T,C,H,L,V]
private theorem uDOW (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (q:h=64) : 0≤uxi.value i v k r e g c x D:=by
 obtain ⟨M,l,O,s,E,t,u,F,G,U,H,N,m⟩:=n
 obtain ⟨V,p,Q,P,y,A,z,Ua,Ub,Uc,K,B,W,b,S⟩:=o
 have C:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[L,M,H,N,P,A,B,W,b,C,E,F,G]
 ·linarith only[L,M,H,V,A,B,W,b,C,E,F,G,U]
 ·obtain d|d:=lt_or_ge r 179
  ·linarith only[d,l,V,A,O,B,C,F,G]
  ·obtain f|f:=lt_or_ge i 1
   ·obtain T|T:=lt_or_ge r 180
    ·linarith only[f,T,l,V,A,B,C,F,G]
    ·obtain K|K|K|K:=K
     ·clear * - M H N P A O K B C E F G L; omega
     ·linarith only[L,T,M,H,O,K,B,W,E,F,G,U]
     ·linarith only[L,M,H,N,V,O,K,B,C,E,F,G,U]
     ·obtain Q|Q:=Q
      ·clear * - M H N Q P A O B C E F G L; omega
      ·obtain S|S:=S
       ·linarith only[L,T,M,H,N,Q,P,K,S,C,E,F]
       ·obtain j|j:=lt_or_ge ((r-e)/2) 90
        ·linarith only[T,j,m,E]
        ·linarith only[L,j,M,H,N,m,p,Q,P,O,K,B,S,C]
   ·linarith only[L,d,f,H,N,P,A,O,B,C,E,F,G]
 ·linarith only[L,M,H,N,P,A,B,W,b,C,E,G,U]
theorem uBUM (height:h=64) : uxi.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOT base cur height
 ·exact uDOU base cur height
 ·exact uDOV base cur height
 ·exact uDOW base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost11x70

section ProofsTEdgeCost10x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMU (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=64) : 0≤uyE.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,L,M,f]
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·linarith only[H,O,N,E,b,W,G,T,M,m,d,C]
   ·linarith only[H,K,O,N,E,b,W,G,T,M,d,C]
  ·obtain B|B|B|B:=B
   ·linarith only[H,P,K,O,L,E,V,W,B,G,T,M,C]
   ·linarith only[B,G,T]
   ·obtain Q|Q:=lt_or_ge k 193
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
   ·obtain Q|Q:=lt_or_ge k 65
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
private theorem uDMV (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=64) : 0≤uyE.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDMW (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (j:h=64) : 0≤uyE.value i v k r e g c x D:=by
 obtain ⟨C,l,T,m,E,P,n,F,f,U,G,o,V⟩:=b
 obtain ⟨W,Q,A,M,p,q,s,t,u,y,z,H,N,Ua,K,Ub,Uc,B⟩:=d
 have O:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 obtain B|B|B|B:=B
 ·linarith only[L,C,G,Q,M,H,N,B,O,E,P,F]
 ·obtain S|S:=lt_or_ge ((r-e)/2) 0
  ·linarith only[S,V,E,P]
  ·obtain K|K:=K
   ·obtain A|A:=A
    ·linarith only[L,C,G,A,M,H,N,K,O,E,P,F]
    ·linarith only[L,S,C,G,V,A,M,H,K,B,P,F]
   ·obtain A|A:=A
    ·linarith only[L,C,G,A,M,T,H,N,K,O,E,F]
    ·linarith only[L,C,G,A,M,T,H,K,B,E,F]
 ·linarith only[L,C,G,W,Q,H,N,B,O,E,F,f,U]
 ·linarith only[L,C,G,W,Q,H,N,B,O,E,F,U]
private theorem uDMX (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (n:h=64) : 0≤uyE.value i v k r e g c x D:=by
 obtain ⟨K,b,P,l,L,o,p,F,B,M,G,N,d⟩:=f
 obtain ⟨Q,m,q,O,s,A,t,u,y,z,Ua,C,S,T,Ub⟩:=j
 have E:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,K,G,N,O,A,C,S,T,E,L,F,B]
 ·linarith only[H,K,G,Q,A,C,S,T,E,L,F,B,M]
 ·obtain U|U:=lt_or_ge r 179
  ·linarith only[U,b,Q,A,P,C,E,F,B]
  ·obtain V|V:=lt_or_ge i 1
   ·obtain W|W:=lt_or_ge ((r-e)/2) 90
    ·linarith only[V,W,b,d,Q,A,C,E,L,F,B]
    ·linarith only[H,W,K,G,N,d,m,O,P,C,E,F,B,M]
   ·linarith only[H,U,V,G,N,O,P,C,E,L,F,B,M]
 ·linarith only[H,K,G,N,O,A,C,S,T,E,l,B,M]
theorem uB9L (height:h=64) : uyE.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMU base cur height
 ·exact uDMV base cur height
 ·exact uDMW base cur height
 ·exact uDMX base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxg : EdgeRate70 :=⟨10,65,-75,-44,96,-150,30,140,22,5⟩
private theorem uDOL (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (n:h=64) : 0≤uxg.value i v k r e g c x D:=by
 obtain ⟨K,o,V,p,M,l,m,d,q,E,O,N,L⟩:=f
 obtain ⟨F,W,b,A,s,t,G,B,C,U⟩:=j
 have T:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,L,M,l]
 ·obtain C|C|C:=C
  ·obtain b|b:=b
   ·linarith only[H,O,N,F,b,V,C,T,M,m,d,E]
   ·linarith only[H,K,O,N,F,b,V,C,T,M,d,E]
  ·obtain B|B|B|B:=B
   ·linarith only[H,Q,K,O,L,F,W,V,B,C,T,M,E]
   ·linarith only[B,C,T]
   ·obtain P|P:=lt_or_ge k 193
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[H,K,O,N,F,W,A,G,B,M,E]
      ·linarith only[H,Q,K,O,N,L,F,W,A,G,B,E]
      ·linarith only[H,K,O,N,F,W,A,G,B,M,E]
      ·linarith only[H,Q,K,O,N,L,F,A,G,B,E]
     ·linarith only[P,A,B,T]
    ·obtain A|A:=A
     ·linarith only[H,Q,P,K,O,N,L,F,A,T,M,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,O,N,L,F,A,V,B,E]
   ·obtain P|P:=lt_or_ge k 65
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[H,K,N,F,W,A,G,B,C,M,E]
      ·linarith only[H,Q,K,N,L,F,W,A,G,B,C,E]
      ·linarith only[H,K,N,F,W,A,G,B,C,M,E]
      ·linarith only[H,Q,K,N,L,F,A,G,B,C,E]
     ·linarith only[P,A,C,T]
    ·obtain A|A:=A
     ·linarith only[H,Q,P,K,N,L,F,A,B,T,M,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,N,L,F,A,V,B,C,E]
  ·obtain U|U|U:=U
   ·obtain P|P:=lt_or_ge w 1
    ·obtain A|A:=A
     ·linarith only[H,Q,P,K,O,L,F,A,C,U,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,P,S,K,O,L,F,V,C,U,E]
    ·linarith only[H,Q,P,O,L,F,V,C,U,M,d,E]
   ·linarith only[C,U,T]
   ·linarith only[C,U,T]
private theorem uDOM (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=64) : 0≤uxg.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDON (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase270 i v k r e w g a c x D h)
 (b:h=64) : 0≤uxg.value i v k r e g c x D:=by
 obtain ⟨E,d,N,f,Q,O,j,F,W,S,G,l,m⟩:=U
 obtain ⟨T,H,n,P,A,o,p,q,s,t,u,K,M,y,z,Ua,Ub,B⟩:=V
 have C:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 obtain B|B|B|B:=B
 ·obtain A|A|A:=A
  ·linarith only[L,E,G,H,P,A,N,K,M,C,O,F]
  ·linarith only[A,B,C]
  ·linarith only[L,E,G,H,A,N,K,M,B,C,O,F]
 ·obtain A|A|A:=A
  ·linarith only[L,E,G,H,P,A,K,M,C,Q,O,F]
  ·linarith only[L,E,G,H,P,A,N,K,B,C,O,F]
  ·linarith only[L,E,G,H,A,N,K,M,B,C,O,F]
 ·linarith only[L,E,G,T,H,N,K,M,B,C,F,W,S]
 ·linarith only[L,E,G,T,H,K,M,B,C,Q,F,S]
private theorem uDOO (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase370 i v k r e w g a c x D h)
 (W:h=64) : 0≤uxg.value i v k r e g c x D:=by
 obtain ⟨B,b,V,L,d,f,j,M,C,N,E,O,l⟩:=T
 obtain ⟨Q,F,m,S,n,A,o,p,q,s,t,G,P,u,y⟩:=U
 have H:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,B,E,O,F,S,A,G,P,H,L,M,C]
 ·linarith only[K,B,E,Q,F,A,G,P,H,L,M,C,N]
 ·linarith only[K,B,E,O,Q,F,A,V,G,H,M,C,N]
 ·linarith only[K,B,E,O,F,S,A,G,P,H,L,C,N]
theorem uBUK (height:h=64) : uxg.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOL base cur height
 ·exact uDOM base cur height
 ·exact uDON base cur height
 ·exact uDOO base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxh : EdgeRate70 :=⟨5162,33754,-38916,-23229,50000,-47115,15486,41953,11615,2581⟩
private theorem uDOP (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=64) : 0≤uxh.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,L,M,f]
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·linarith only[H,O,N,E,b,W,G,T,M,m,d,C]
   ·linarith only[H,K,O,N,E,b,W,G,T,M,d,C]
  ·obtain B|B|B|B:=B
   ·linarith only[H,P,K,O,L,E,V,W,B,G,T,M,C]
   ·linarith only[B,G,T]
   ·obtain Q|Q:=lt_or_ge k 193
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
   ·obtain Q|Q:=lt_or_ge k 65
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
private theorem uDOQ (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=64) : 0≤uxh.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDOR (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (m:h=64) : 0≤uxh.value i v k r e g c x D:=by
 obtain ⟨M,n,N,j,l,T,o,C,b,U,E,p,q⟩:=d
 obtain ⟨V,F,S,O,B,s,t,u,y,z,Ua,G,P,Q,H,Ub,Uc,A⟩:=f
 have K:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 obtain W|W:=lt_or_ge r 102
 ·obtain Q|Q:=Q
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·obtain H|H:=H
     ·linarith only[L,M,E,F,O,B,G,P,H,K,T,C]
     ·linarith only[L,M,E,F,O,B,N,G,Q,H,K,C]
    ·linarith only[B,A,K]
    ·linarith only[L,M,E,F,B,N,G,P,A,K,T,C]
   ·obtain S|S:=S
    ·obtain B|B|B:=B
     ·obtain H|H:=H
      ·linarith only[L,M,E,F,O,B,G,P,H,K,T,C]
      ·linarith only[L,M,E,F,O,B,N,G,Q,H,K,C]
     ·linarith only[S,B,K]
     ·linarith only[L,M,E,F,S,B,N,G,P,K,T,C]
    ·obtain H|H:=H
     ·linarith only[L,M,E,F,S,O,G,H,A,T,C]
     ·linarith only[L,M,E,F,S,O,N,G,H,A,C]
   ·linarith only[L,M,E,V,F,N,G,Q,A,K,C,b,U]
   ·linarith only[L,M,E,V,F,G,Q,A,K,l,C,U]
  ·obtain A|A|A|A:=A
   ·linarith only[L,M,E,F,O,N,G,P,Q,A,K,C]
   ·linarith only[L,M,E,F,O,N,G,P,Q,A,K,C]
   ·linarith only[L,W,E,V,F,G,P,j,A,K,C,b,U]
   ·linarith only[L,W,E,V,F,N,G,P,A,K,C,U]
 ·linarith only[L,W,M,E,F,O,N,G,P,K,C,U]
private theorem uDOS (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (t:h=64) : 0≤uxh.value i v k r e g c x D:=by
 obtain ⟨L,b,d,f,j,u,y,E,F,U,G,M,p⟩:=q
 obtain ⟨S,N,P,O,z,A,Ua,Ub,Uc,Ud,H,C,V,l,T⟩:=s
 have B:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,L,G,M,O,A,C,V,l,B,f,E,F]
 ·linarith only[K,L,G,S,A,C,V,l,B,f,E,F,U]
 ·obtain m|m:=lt_or_ge r 179
  ·linarith only[m,b,S,A,d,C,B,E,F]
  ·obtain W|W:=lt_or_ge i 1
   ·obtain Q|Q:=lt_or_ge r 180
    ·linarith only[W,Q,b,S,A,C,B,E,F]
    ·obtain H|H|H|H:=H
     ·linarith only[K,L,G,M,N,O,A,H,C,B,j,E,F]
     ·linarith only[K,Q,L,G,S,N,A,H,C,V,E,F,U]
     ·linarith only[K,L,G,M,S,N,H,C,B,j,E,F,U]
     ·obtain n|n:=lt_or_ge k 167
      ·linarith only[W,Q,n,b,H,B,E]
      ·obtain o|o:=lt_or_ge ((r-e)/2) 90
       ·linarith only[Q,o,p,j]
       ·obtain P|P:=P
        ·linarith only[K,L,G,M,N,P,O,A,d,C,B,E,F]
        ·obtain T|T:=T
         ·linarith only[K,Q,n,L,G,M,N,P,O,T,B]
         ·linarith only[K,o,L,G,M,p,N,P,O,H,C,T,B]
   ·linarith only[K,m,W,G,M,N,O,A,d,C,B,E,F]
 ·linarith only[K,L,G,M,O,A,C,V,l,B,f,F,U]
theorem uBUL (height:h=64) : uxh.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOP base cur height
 ·exact uDOQ base cur height
 ·exact uDOR base cur height
 ·exact uDOS base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost10x70

section ProofsTEdgeCost8x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNK (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (m:h=32) : 0≤uyP.value i v k r e g c x D:=by
 obtain ⟨M,n,P,o,E,V,l,U,p,F,N,S,O⟩:=f
 obtain ⟨G,W,T,B,q,s,t,C,A,H⟩:=j
 have K:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,O,E,V]
 ·obtain A|A|A:=A
  ·obtain T|T:=T
   ·linarith only[L,N,S,G,T,P,A,K,E,l,U,F]
   ·linarith only[L,M,N,S,G,T,P,A,K,E,U,F]
  ·obtain C|C|C|C:=C
   ·linarith only[L,Q,M,N,O,G,W,P,C,A,K,E,F]
   ·linarith only[C,A,K]
   ·obtain B|B:=B
    ·linarith only[L,Q,M,N,S,O,G,W,B,C,K,E,F]
    ·linarith only[L,M,N,S,G,B,P,C,K,E,F]
   ·linarith only[L,M,S,G,W,P,C,A,K,E,V,F]
  ·obtain H|H|H:=H
   ·obtain b|b:=lt_or_ge k 1
    ·linarith only[L,Q,b,M,N,O,G,A,H,V,U,F]
    ·obtain B|B:=B
     ·linarith only[L,Q,b,M,N,O,G,B,H,E,F]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,O,B,E]
      ·linarith only[L,d,M,N,O,G,B,P,A,H,U,F]
   ·linarith only[A,H,K]
   ·linarith only[A,H,K]
private theorem uDNL (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0≤uyP.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDNM (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (n:h=32) : 0≤uyP.value i v k r e g c x D:=by
 obtain ⟨C,o,M,p,b,S,q,E,f,T,F,s,j⟩:=l
 obtain ⟨U,G,V,P,B,t,u,y,z,Ua,Ub,H,Q,N,O,Uc,Ud,A⟩:=m
 have L:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 obtain W|W:=lt_or_ge D 77
 ·linarith only[K,W,C,F,U,G,M,H,Q,L,E,T]
 ·obtain N|N:=N
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·obtain O|O:=O
     ·linarith only[K,C,F,G,P,B,H,Q,O,L,S,E]
     ·linarith only[K,C,F,G,P,B,M,H,N,O,L,E]
    ·linarith only[B,A,L]
    ·linarith only[K,C,F,G,B,M,H,Q,A,L,S,E]
   ·obtain d|d:=lt_or_ge ((r-e)/2) 0
    ·linarith only[d,j,b,S]
    ·obtain B|B|B:=B
     ·linarith only[K,d,C,F,j,G,P,B,M,H,N,L,E]
     ·obtain O|O:=O
      ·linarith only[K,C,F,G,P,B,H,O,A,S,E]
      ·linarith only[K,C,F,G,P,B,M,H,O,A,E]
     ·linarith only[K,C,F,G,B,M,H,Q,A,L,S,E]
   ·linarith only[K,C,F,U,G,M,H,N,A,L,E,f,T]
   ·linarith only[K,C,F,U,G,H,N,A,L,b,E,T]
  ·obtain A|A|A|A:=A
   ·linarith only[K,C,F,G,P,M,H,Q,N,A,L,E]
   ·obtain V|V:=V
    ·linarith only[K,C,F,G,V,P,M,H,Q,N,L,E]
    ·linarith only[K,C,F,G,V,P,M,H,N,A,L,E]
   ·linarith only[K,W,C,F,U,G,M,H,A,L,E,f,T]
   ·linarith only[K,W,C,F,U,G,H,A,L,b,E,T]
private theorem uDNN (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase370 i v k r e w g a c x D h)
 (m:h=32) : 0≤uyP.value i v k r e g c x D:=by
 obtain ⟨G,f,j,O,l,n,o,H,K,N,B,L,V⟩:=b
 obtain ⟨P,W,p,Q,q,A,s,t,u,y,z,C,S,T,M⟩:=d
 have E:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[F,G,B,L,Q,A,C,S,T,E,O,H,K]
 ·linarith only[F,G,B,P,A,C,S,T,E,O,H,K,N]
 ·obtain M|M:=M
  ·obtain U|U:=lt_or_ge ((r-e)/2) 45
   ·linarith only[F,U,f,B,L,V,P,A,C,E,l,H,K,N]
   ·linarith only[F,U,G,B,L,V,W,Q,A,C,M,E,H,K]
  ·linarith only[F,G,B,L,P,W,A,j,C,M,E,H,N]
 ·linarith only[F,G,B,L,Q,A,C,S,T,E,O,K,N]
theorem uB9X (height:h=32) : uyP.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNK base cur height
 ·exact uDNL base cur height
 ·exact uDNM base cur height
 ·exact uDNN base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxq : EdgeRate70 :=⟨878,5734,-6612,-3949,6101,-8000,2633,8000,1975,439⟩
private theorem uDPR (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32) : 0≤uxq.value i v k r e g c x D:=by
 obtain ⟨M,o,W,p,N,f,m,d,q,E,Q,O,F⟩:=j
 obtain ⟨G,V,b,A,s,t,H,C,K,U⟩:=l
 have B:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,F,N,f]
 ·obtain K|K|K:=K
  ·obtain b|b:=b
   ·linarith only[L,Q,O,G,b,W,K,B,N,m,d,E]
   ·linarith only[L,M,Q,O,G,b,W,K,B,N,d,E]
  ·obtain C|C|C|C:=C
   ·linarith only[L,P,M,Q,F,G,V,W,C,K,B,N,E]
   ·linarith only[C,K,B]
   ·obtain S|S:=lt_or_ge k 97
    ·obtain A|A:=A
     ·obtain H|H|H|H:=H
      ·linarith only[L,M,Q,O,G,V,A,H,C,B,N,E]
      ·linarith only[L,P,M,Q,O,F,G,V,A,H,C,B,E]
      ·linarith only[L,P,Q,O,F,G,V,A,H,C,B,N,E]
      ·linarith only[L,P,M,Q,O,F,G,A,H,C,B,E]
     ·linarith only[S,A,C,B]
    ·obtain A|A:=A
     ·linarith only[L,P,S,M,Q,O,F,G,A,B,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,F,A,N]
      ·linarith only[L,T,M,Q,O,F,G,A,W,C,B,E]
   ·obtain S|S:=lt_or_ge k 33
    ·obtain A|A:=A
     ·obtain H|H|H|H:=H
      ·linarith only[L,M,O,G,V,A,H,C,K,B,N,E]
      ·linarith only[L,P,M,O,F,G,V,A,H,C,K,B,E]
      ·linarith only[L,P,O,F,G,V,A,H,C,K,B,N,E]
      ·linarith only[L,P,M,O,F,G,A,H,C,K,B,E]
     ·linarith only[S,A,K,B]
    ·obtain A|A:=A
     ·linarith only[L,P,S,M,O,F,G,A,C,B,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,F,A,N]
      ·linarith only[L,T,M,O,F,G,A,W,C,K,B,E]
  ·obtain U|U|U:=U
   ·obtain S|S:=lt_or_ge k 1
    ·linarith only[L,P,S,M,Q,F,G,K,U,f,d,E]
    ·obtain A|A:=A
     ·linarith only[L,P,S,M,Q,F,G,A,U,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,F,A,N]
      ·linarith only[L,T,M,Q,F,G,A,W,K,U,E]
   ·linarith only[K,U,B]
   ·linarith only[K,U,B]
private theorem uDPS (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0≤uxq.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDPT (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (o:h=32) : 0≤uxq.value i v k r e g c x D:=by
 obtain ⟨K,p,N,q,m,S,s,C,n,U,E,t,d⟩:=j
 obtain ⟨f,F,P,Q,A,u,y,z,Ua,Ub,Uc,G,O,M,T,Ud,Ue,L⟩:=l
 have B:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 obtain V|V:=lt_or_ge r 52
 ·obtain W|W:=lt_or_ge D 77
  ·linarith only[H,V,W,E,f,F,N,G,O,B,C,U]
  ·obtain L|L|L|L:=L
   ·obtain M|M:=M
    ·obtain A|A|A:=A
     ·obtain T|T:=T
      ·linarith only[H,K,E,F,Q,A,G,O,T,B,S,C]
      ·linarith only[H,K,E,F,Q,A,N,G,M,T,B,C]
     ·linarith only[A,L,B]
     ·linarith only[H,K,E,F,A,N,G,O,L,B,S,C]
    ·linarith only[H,K,E,F,Q,N,G,O,M,L,B,C]
   ·obtain b|b:=lt_or_ge ((r-e)/2) 0
    ·linarith only[b,d,m,S]
    ·obtain P|P:=P
     ·obtain M|M:=M
      ·obtain A|A|A:=A
       ·linarith only[H,b,K,E,d,F,Q,A,G,O,M,B,C]
       ·linarith only[P,A,B]
       ·linarith only[H,K,E,F,P,A,N,G,O,B,S,C]
      ·linarith only[H,K,E,F,P,Q,N,G,O,M,B,C]
     ·linarith only[H,b,K,E,d,F,P,Q,G,L,B,S,C]
   ·linarith only[H,W,K,E,f,F,N,G,L,B,C,n,U]
   ·linarith only[H,V,W,K,E,f,F,N,G,L,C,U]
 ·linarith only[H,V,K,E,F,Q,N,G,O,B,C,U]
private theorem uDPU (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=32) : 0≤uxq.value i v k r e g c x D:=by
 obtain ⟨F,m,T,U,n,p,q,K,L,N,B,M,b⟩:=j
 obtain ⟨P,O,Q,S,s,A,t,u,y,z,G,C,V,d,Ua⟩:=l
 have H:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[E,F,B,M,S,A,C,V,d,H,U,K,L]
 ·linarith only[E,F,B,P,A,C,V,d,H,U,K,L,N]
 ·obtain W|W:=lt_or_ge ((r-e)/2) 45
  ·linarith only[E,W,m,B,M,b,P,A,C,H,n,K,L,N]
  ·obtain G|G|G|G:=G
   ·linarith only[E,F,B,M,O,S,A,T,G,C,H,K,L]
   ·linarith only[E,W,F,B,b,P,O,A,G,C,V,K,L,N]
   ·linarith only[E,F,B,M,P,O,T,G,C,H,K,L,N]
   ·obtain f|f:=lt_or_ge a 1
    ·obtain Q|Q:=Q
     ·linarith only[E,F,B,M,O,Q,S,A,T,C,H,K,L]
     ·linarith only[E,W,f,F,B,M,b,O,Q,S,G,C,H,U]
    ·linarith only[E,f,F,B,M,P,O,A,T,C,H,K,N]
 ·linarith only[E,F,B,M,S,A,C,V,d,H,U,L,N]
theorem uBUU (height:h=32) : uxq.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPR base cur height
 ·exact uDPS base cur height
 ·exact uDPT base cur height
 ·exact uDPU base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvI : EdgeRate70 :=⟨19912,130089,-150000,-89602,73500,-300000,59735,300000,44801,9956⟩
private theorem uDPV (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32) : 0≤uvI.value i v k r e g c x D:=by
 obtain ⟨M,o,W,p,N,f,m,d,q,F,Q,O,G⟩:=j
 obtain ⟨H,U,b,A,s,t,K,C,E,V⟩:=l
 have B:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,G,N,f]
 ·obtain E|E|E:=E
  ·obtain b|b:=b
   ·linarith only[L,Q,O,H,b,W,E,B,N,m,d,F]
   ·linarith only[L,M,Q,O,H,b,W,E,B,N,d,F]
  ·obtain C|C|C|C:=C
   ·linarith only[L,P,M,Q,G,H,U,W,C,E,B,N,F]
   ·linarith only[C,E,B]
   ·obtain S|S:=lt_or_ge k 97
    ·obtain A|A:=A
     ·obtain K|K|K|K:=K
      ·linarith only[L,M,Q,O,H,U,A,K,C,B,N,F]
      ·linarith only[L,P,M,Q,O,G,H,U,A,K,C,B,F]
      ·linarith only[L,P,Q,O,G,H,U,A,K,C,B,N,F]
      ·linarith only[L,P,M,Q,O,G,H,U,A,K,C,B,F]
     ·linarith only[S,A,C,B]
    ·obtain A|A:=A
     ·linarith only[L,P,S,M,Q,O,G,H,A,B,N,F]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,G,A,N]
      ·linarith only[L,T,M,Q,O,G,H,A,W,C,B,F]
   ·obtain S|S:=lt_or_ge k 33
    ·obtain A|A:=A
     ·obtain K|K|K|K:=K
      ·linarith only[L,M,O,H,U,A,K,C,E,B,N,F]
      ·linarith only[L,P,M,O,G,H,U,A,K,C,E,B,F]
      ·linarith only[L,P,O,G,H,U,A,K,C,E,B,N,F]
      ·linarith only[L,P,M,O,G,H,U,A,K,C,E,B,F]
     ·linarith only[S,A,E,B]
    ·obtain A|A:=A
     ·linarith only[L,P,S,M,O,G,H,A,C,B,N,F]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,G,A,N]
      ·linarith only[L,T,M,O,G,H,A,W,C,E,B,F]
  ·obtain V|V|V:=V
   ·obtain S|S:=lt_or_ge k 1
    ·obtain A|A:=A
     ·linarith only[L,P,S,Q,G,H,A,E,V,f,d,F]
     ·linarith only[S,A,E]
    ·obtain A|A:=A
     ·linarith only[L,P,S,M,Q,G,H,A,V,N,F]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,G,A,N]
      ·linarith only[L,T,M,Q,G,H,A,W,E,V,d,F]
   ·linarith only[E,V,B]
   ·linarith only[E,V,B]
private theorem uDPW (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0≤uvI.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDPX (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (m:h=32) : 0≤uvI.value i v k r e g c x D:=by
 obtain ⟨P,n,N,o,V,T,p,C,l,b,E,q,W⟩:=f
 obtain ⟨d,F,O,Q,A,s,t,u,y,z,Ua,G,M,H,S,Ub,Uc,K⟩:=j
 have B:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 obtain K|K|K|K:=K
 ·obtain A|A|A:=A
  ·obtain S|S:=S
   ·obtain H|H:=H
    ·linarith only[L,E,F,Q,A,G,M,H,S,B,T,C]
    ·linarith only[L,E,F,Q,A,N,G,M,H,S,B,C]
   ·linarith only[L,E,F,Q,A,N,G,M,S,B,V,C]
  ·linarith only[A,K,B]
  ·linarith only[L,P,E,F,A,N,G,M,K,B,T,C]
 ·obtain U|U:=lt_or_ge ((r-e)/2) 0
  ·linarith only[U,W,V,T]
  ·obtain O|O:=O
   ·obtain H|H:=H
    ·obtain A|A|A:=A
     ·linarith only[L,U,P,E,W,F,Q,A,G,M,H,B,C]
     ·linarith only[O,A,B]
     ·linarith only[L,P,E,F,O,A,N,G,M,B,T,C]
    ·linarith only[L,P,E,F,O,Q,N,G,M,H,B,C]
   ·linarith only[L,U,P,E,W,F,O,Q,G,K,B,T,C]
 ·linarith only[L,P,E,d,F,N,G,M,K,B,C,l,b]
 ·linarith only[L,E,d,F,N,G,M,K,B,V,C,b]
private theorem uDPY (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (m:h=32) : 0≤uvI.value i v k r e g c x D:=by
 obtain ⟨V,l,P,K,n,o,p,L,M,O,B,N,W⟩:=f
 obtain ⟨Q,F,S,T,q,A,s,t,u,y,G,C,b,z,Ua⟩:=j
 have H:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[E,V,B,N,F,T,A,C,b,H,K,L,M]
 ·linarith only[E,V,B,Q,F,A,C,b,H,K,L,M,O]
 ·obtain U|U:=lt_or_ge ((r-e)/2) 45
  ·linarith only[E,U,l,B,N,W,Q,A,P,C,H,L,M,O]
  ·obtain G|G|G|G:=G
   ·linarith only[E,B,N,F,T,A,P,G,C,H,K,L,M]
   ·linarith only[E,U,B,W,Q,F,A,G,C,b,K,L,M,O]
   ·linarith only[E,B,N,Q,F,P,G,C,H,K,L,M,O]
   ·obtain d|d:=lt_or_ge a 1
    ·obtain S|S:=S
     ·linarith only[E,B,N,F,S,T,A,P,C,H,K,L,M]
     ·linarith only[E,U,d,V,B,N,W,F,S,T,G,C,H,K]
    ·linarith only[E,U,d,B,N,W,Q,F,A,P,C,H,L,O]
 ·linarith only[E,V,B,N,F,T,A,C,b,H,K,M,O]
theorem uApc (height:h=32) : uvI.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPV base cur height
 ·exact uDPW base cur height
 ·exact uDPX base cur height
 ·exact uDPY base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost8x70
