import ProximityPrize.SubmissionBinaryLower.ExtraEdge74
import ProximityPrize.SubmissionBinaryLower.Edge73row15_93
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row5_72345
import ProximityPrize.SubmissionBinaryLower.TEdgeCost3x70
import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row15_72275
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row13_72043
import ProximityPrize.SubmissionBinaryLower.Edge73row6_94
import ProximityPrize.SubmissionBinaryLower.EdgeRefund6x72
import ProximityPrize.SubmissionBinaryLower.Edge73row11_94
import ProximityPrize.SubmissionBinaryLower.Edge73row10_51
import ProximityPrize.SubmissionBinaryLower.EdgeRefund8x72
import ProximityPrize.SubmissionBinaryLower.TEdgeCost9x70
set_option Elab.async false
set_option linter.all false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 6200000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h fund:ℤ}
def Q75E1150 : EdgeRate70 :=⟨1,5002,-4999,-3073,4754,-9999,2049,4753,1538,415⟩
private theorem Q75E1150x0 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase070 i v k r e w g a c x D h)
 (L:h=8) (d:0≤fund) (P:8*k-4*w-34-31*i≤fund):0≤Q75E1150.value i v k r e g c x D+105*fund:=by
 obtain ⟨N,q,V,s,M,j,n,m,t,F,S,T,B⟩:=o
 obtain ⟨E,U,f,A,u,y,C,G,W,H⟩:=p
 have hg:¬0<g:=by clear * - E L;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*0+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have K:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*0+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
 obtain f|f:=f
 ·obtain H|H|H:=H
  ·obtain l|l:=lt_or_ge ((r-e)/2) 0
   ·linarith only[l,B,M,j]
   ·obtain W|W|W:=W
    ·linarith only[K,L,d,S,E,f,V,W,H,M,n,m,F]
    ·obtain A|A:=A
     ·linarith only[K,P,L,l,N,S,B,E,U,A,W,H,M,F]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,B,A,M]
      ·linarith only[K,P,L,O,N,S,B,E,A,V,W,H,F]
    ·obtain A|A:=A
     ·linarith only[K,l,d,N,S,B,E,U,f,A,H,m,F]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,B,A,M]
      ·linarith only[K,O,d,N,S,B,E,f,V,W,H,m,F]
  ·linarith only[K,L,d,S,T,E,f,V,H,M,n,m,F]
  ·obtain G|G|G|G:=G
   ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    ·linarith only[Q,B,M,j]
    ·obtain A|A:=A
     ·linarith only[K,P,L,Q,N,S,B,E,U,A,G,H,M,F]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,B,A,M]
      ·linarith only[K,P,L,O,N,S,B,E,A,V,G,H,F]
   ·linarith only[L,G,H]
   ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    ·linarith only[Q,B,M,j]
    ·obtain A|A:=A
     ·obtain C|C|C|C:=C
      ·linarith only[K,P,L,N,S,T,E,U,A,C,G,M,F]
      ·linarith only[K,P,L,Q,N,S,T,B,E,U,A,C,G,F]
      ·linarith only[K,P,L,S,T,E,U,A,C,V,G,M,F]
      ·linarith only[K,P,L,Q,N,S,T,B,E,U,A,C,G,F]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,B,A,M]
      ·linarith only[K,P,L,O,N,S,T,B,E,A,V,G,F]
   ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    ·linarith only[Q,B,M,j]
    ·obtain C|C|C|C:=C
     ·obtain A|A:=A
      ·linarith only[K,P,L,N,T,E,U,A,C,G,H,M,F]
      ·obtain b|b:=lt_or_ge ((r-e)/2) 1
       ·linarith only[b,B,C,M]
       ·linarith only[K,P,L,b,N,T,B,E,A,C,V,G,H,F]
     ·obtain A|A:=A
      ·linarith only[K,P,L,Q,N,T,B,E,U,A,C,G,H,F]
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·linarith only[K,L,d,T,E,U,A,C,V,G,H,M,F]
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·linarith only[K,P,L,Q,N,T,B,E,U,A,C,G,H,F]
      ·obtain b|b:=lt_or_ge ((r-e)/2) 1
       ·linarith only[b,B,A,M]
       ·linarith only[K,P,L,b,N,T,B,E,A,C,V,G,H,F]
 ·obtain H|H|H:=H
  ·obtain l|l:=lt_or_ge ((r-e)/2) 0
   ·linarith only[l,B,M,j]
   ·obtain W|W|W:=W
    ·linarith only[K,L,d,N,S,E,f,V,W,H,M,m,F]
    ·obtain A|A:=A
     ·linarith only[K,P,L,l,N,S,B,E,U,A,W,H,M,F]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,B,A,M]
      ·linarith only[K,P,L,O,N,S,B,E,A,V,W,H,F]
    ·obtain A|A:=A
     ·linarith only[K,l,d,N,S,B,E,f,A,H,j,m,F]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,B,A,M]
      ·linarith only[K,O,d,N,S,B,E,A,V,W,H,m,F]
  ·linarith only[K,L,d,N,S,T,E,f,V,H,M,m,F]
  ·obtain G|G|G|G:=G
   ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    ·linarith only[Q,B,M,j]
    ·obtain A|A:=A
     ·linarith only[K,P,L,Q,N,S,B,E,U,A,G,H,M,F]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,B,A,M]
      ·linarith only[K,P,L,O,N,S,B,E,A,V,G,H,F]
   ·linarith only[L,G,H]
   ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    ·linarith only[Q,B,M,j]
    ·obtain A|A:=A
     ·obtain C|C|C|C:=C
      ·linarith only[K,P,L,N,S,T,E,U,A,C,G,M,F]
      ·linarith only[K,P,L,Q,N,S,T,B,E,U,A,C,G,F]
      ·linarith only[K,P,L,S,T,E,U,A,C,V,G,M,F]
      ·linarith only[K,P,L,Q,N,S,T,B,E,U,A,C,G,F]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,B,A,M]
      ·linarith only[K,P,L,O,N,S,T,B,E,A,V,G,F]
   ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    ·linarith only[Q,B,M,j]
    ·obtain C|C|C|C:=C
     ·obtain A|A:=A
      ·linarith only[K,P,L,N,T,E,U,A,C,G,H,M,F]
      ·obtain b|b:=lt_or_ge ((r-e)/2) 1
       ·linarith only[b,B,C,M]
       ·linarith only[K,P,L,b,N,T,B,E,A,C,V,G,H,F]
     ·obtain A|A:=A
      ·linarith only[K,P,L,Q,N,T,B,E,U,A,C,G,H,F]
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·linarith only[K,L,d,T,E,U,A,C,V,G,H,M,F]
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·linarith only[K,P,L,Q,N,T,B,E,U,A,C,G,H,F]
      ·obtain b|b:=lt_or_ge ((r-e)/2) 1
       ·linarith only[b,B,A,M]
       ·linarith only[K,P,L,b,N,T,B,E,A,C,V,G,H,F]
private theorem Q75E1150x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=8) (F:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E1150.value i v k r e g c x D+105*fund:=by
 obtain ⟨G,T,H,U,K,V,L,W,b,M,N,O,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,P,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have Q:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
 linarith only[Q,A,F,G,N,O,B,H,P,K,L,M]
private theorem Q75E1150x2 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (B:h=8) (C:0≤fund) (p:8*k-4*w-34-31*i≤fund):0≤Q75E1150.value i v k r e g c x D+105*fund:=by
 obtain ⟨L,q,V,s,N,W,t,E,o,l,F,u,P⟩:=m
 obtain ⟨f,b,M,T,A,y,z,Ua,Ub,Uc,Ud,G,S,Q,H,Ue,Uf,O⟩:=n
 have hg:0<g:=by clear * - f B;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have K:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
 obtain O|O|O|O:=O
 ·obtain A|A|A:=A
  ·obtain Q|Q:=Q
   ·obtain U|U:=lt_or_ge ((r-e)/2) 0
    ·linarith only[U,P,N,W]
    ·obtain H|H:=H
     ·linarith only[K,B,U,C,L,F,P,T,A,G,S,H,W,E]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,P,H,N]
      ·linarith only[K,B,j,C,L,F,P,b,T,A,V,G,Q,E]
   ·linarith only[K,B,C,L,F,T,A,V,G,S,Q,N,E]
  ·linarith only[B,A,O]
  ·linarith only[K,B,C,L,F,b,A,G,S,O,N,W,E]
 ·obtain d|d:=lt_or_ge ((r-e)/2) 0
  ·linarith only[d,P,N,W]
  ·obtain H|H:=H
   ·obtain M|M:=M
    ·obtain A|A|A:=A
     ·linarith only[K,B,d,C,L,F,P,T,A,G,S,H,W,E]
     ·linarith only[B,M,A]
     ·linarith only[K,B,C,L,F,M,A,G,S,H,N,W,E]
    ·linarith only[K,B,d,C,L,F,P,M,T,G,H,O,W,E]
   ·obtain U|U:=lt_or_ge ((r-e)/2) 1
    ·linarith only[U,P,H,N]
    ·obtain M|M:=M
     ·obtain A|A|A:=A
      ·obtain Q|Q:=Q
       ·linarith only[K,B,U,C,L,F,P,b,T,A,V,G,Q,E]
       ·linarith only[K,B,C,L,F,T,A,V,G,S,Q,N,E]
      ·linarith only[B,M,A]
      ·linarith only[K,B,C,L,F,M,A,V,G,S,H,N,E]
     ·linarith only[K,B,U,C,L,F,P,b,M,T,V,G,O,E]
 ·linarith only[K,B,C,L,F,f,b,G,S,O,N,E,o,l]
 ·linarith only[K,B,C,F,f,b,V,G,S,O,N,E,l]
private theorem Q75E1150x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (B:h=8) (P:0≤fund) (j:8*k-4*w-34-31*i≤fund):0≤Q75E1150.value i v k r e g c x D+105*fund:=by
 obtain ⟨T,n,K,u,U,y,z,C,L,f,F,M,N⟩:=q
 obtain ⟨W,l,O,Q,Ua,G,Ub,Uc,Ud,Ue,A,E,m,t,S⟩:=s
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
 obtain G|G|G|G:=G
 ·linarith only[H,j,B,T,F,M,Q,G,K,E,m,U,C,L]
 ·linarith only[H,B,P,T,F,W,G,K,E,m,U,C,L,f]
 ·obtain b|b:=lt_or_ge ((r-e)/2) 12
  ·obtain d|d:=lt_or_ge e 1
   ·obtain V|V:=lt_or_ge i 1
    ·linarith only[B,b,d,V,n,N,W,G,E,C,L]
    ·obtain A|A|A|A:=A
     ·linarith only[H,B,b,d,P,F,M,N,Q,G,K,A,E,C,L]
     ·linarith only[H,B,d,V,P,F,W,l,A,E,m,C,L,f]
     ·linarith only[H,B,d,V,P,F,M,W,K,A,E,C,L,f]
     ·obtain o|o:=lt_or_ge ((r-e)/2) 11
      ·linarith only[B,d,o,n,N,W,G,K,E,C,L]
      ·obtain O|O:=O
       ·linarith only[H,B,b,d,P,F,M,N,O,Q,G,K,E,C,L]
       ·linarith only[H,B,d,V,o,P,F,M,N,l,O,Q,A,C]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 11
    ·linarith only[B,V,n,N,W,G,K,E,U,C,L]
    ·obtain A|A|A|A:=A
     ·linarith only[H,B,b,P,F,M,N,Q,G,K,A,E,U,C,L]
     ·linarith only[H,V,P,T,F,N,l,K,A,E,m,C,L,f]
     ·linarith only[H,j,B,T,F,M,W,K,A,E,U,C,L,f]
     ·obtain S|S:=S
      ·obtain O|O:=O
       ·linarith only[H,B,b,P,F,M,N,O,Q,G,K,E,U,C,L]
       ·linarith only[H,B,d,V,P,T,F,M,N,O,Q,A,S,C]
      ·obtain p|p:=lt_or_ge i 1
       ·linarith only[H,B,b,p,P,F,M,N,W,G,E,S,U,C,f]
       ·linarith only[H,B,d,V,p,P,F,M,N,Q,G,K,E,S,C]
  ·obtain A|A|A|A:=A
   ·linarith only[H,j,B,T,F,M,Q,G,K,A,E,U,C,L]
   ·linarith only[H,B,b,P,T,F,N,l,Q,G,K,A,E,C,L]
   ·linarith only[H,j,B,T,F,M,W,K,A,E,U,C,L,f]
   ·obtain S|S:=S
    ·linarith only[H,B,b,P,T,F,M,N,l,Q,G,E,S,C,L]
    ·obtain O|O:=O
     ·linarith only[H,j,B,T,F,M,O,Q,G,K,E,S,U,C]
     ·linarith only[H,j,B,b,T,F,M,N,l,O,Q,K,A,E,S]
 ·linarith only[H,j,B,F,M,Q,G,K,E,m,t,U,L,f]
theorem Q75E1150good (height:h=8):Q75E1150.Good72 105 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E1150x0 base cur height pos floor
 ·exact Q75E1150x1 base cur height pos floor
 ·exact Q75E1150x2 base cur height pos floor
 ·exact Q75E1150x3 base cur height pos floor

def Q75E1188 : EdgeRate70 :=⟨1,891846,-891843,-525550,833787,-999999,350367,1,262776,70961⟩
private theorem Q75E1188x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (K:h=8) (W:0≤fund) (N:8*k-4*w-34-31*i≤fund):0≤Q75E1188.value i v k r e g c x D+17740*fund:=by
 obtain ⟨M,p,T,q,L,b,m,j,s,E,P,S,Q⟩:=n
 obtain ⟨C,U,d,A,t,u,B,F,V,G⟩:=o
 have hg:¬0<g:=by clear * - C K;omega
 suffices ans:0≤(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*0+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*0+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
 obtain d|d:=d
 ·obtain G|G|G:=G
  ·obtain f|f:=lt_or_ge ((r-e)/2) 0
   ·linarith only[f,Q,L,b]
   ·obtain V|V|V:=V
    ·linarith only[H,K,W,P,C,d,T,V,G,L,m,j,E]
    ·obtain A|A:=A
     ·linarith only[H,N,K,f,M,P,Q,C,U,A,V,G,L,E]
     ·linarith only[H,N,K,M,P,C,A,T,V,G,L,E]
    ·obtain A|A:=A
     ·linarith only[H,f,W,M,P,Q,C,d,A,G,b,j,E]
     ·obtain l|l:=lt_or_ge ((r-e)/2) 1
      ·linarith only[l,Q,A,L]
      ·linarith only[H,l,W,M,P,Q,C,d,T,V,G,j,E]
  ·linarith only[H,K,W,P,S,C,d,T,G,L,m,j,E]
  ·obtain F|F|F|F:=F
   ·obtain O|O:=lt_or_ge ((r-e)/2) 0
    ·linarith only[O,Q,L,b]
    ·obtain A|A:=A
     ·linarith only[H,N,K,O,M,P,Q,C,U,A,F,G,L,E]
     ·linarith only[H,N,K,M,P,C,A,T,F,G,L,E]
   ·linarith only[K,F,G]
   ·obtain O|O:=lt_or_ge ((r-e)/2) 0
    ·linarith only[O,Q,L,b]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[H,N,K,M,P,S,C,U,A,B,F,L,E]
      ·linarith only[H,N,K,O,M,P,S,Q,C,U,A,B,F,E]
      ·linarith only[H,N,K,P,S,C,U,A,B,T,F,L,E]
      ·linarith only[H,N,K,O,M,P,S,Q,C,U,A,B,F,E]
     ·linarith only[H,N,K,M,P,S,C,A,T,F,L,E]
   ·obtain O|O:=lt_or_ge ((r-e)/2) 0
    ·linarith only[O,Q,L,b]
    ·obtain B|B|B|B:=B
     ·obtain A|A:=A
      ·linarith only[H,N,K,M,S,C,U,A,B,F,G,L,E]
      ·linarith only[H,N,K,M,S,C,A,B,T,F,G,L,E]
     ·obtain A|A:=A
      ·linarith only[H,N,K,O,M,S,Q,C,U,A,B,F,G,E]
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·linarith only[H,K,W,S,C,U,A,B,T,F,G,L,E]
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·linarith only[H,N,K,O,M,S,Q,C,U,A,B,F,G,E]
      ·linarith only[H,N,K,M,S,C,A,B,T,F,G,L,E]
 ·obtain G|G|G:=G
  ·obtain f|f:=lt_or_ge ((r-e)/2) 0
   ·linarith only[f,Q,L,b]
   ·obtain V|V|V:=V
    ·linarith only[H,K,W,M,P,C,d,T,V,G,L,j,E]
    ·obtain A|A:=A
     ·linarith only[H,N,K,f,M,P,Q,C,U,A,V,G,L,E]
     ·linarith only[H,N,K,M,P,C,A,T,V,G,L,E]
    ·obtain A|A:=A
     ·linarith only[H,f,W,M,P,Q,C,d,A,G,b,j,E]
     ·obtain l|l:=lt_or_ge ((r-e)/2) 1
      ·linarith only[l,Q,A,L]
      ·linarith only[H,l,W,M,P,Q,C,A,T,V,G,j,E]
  ·linarith only[H,K,W,M,P,S,C,d,T,G,L,j,E]
  ·obtain F|F|F|F:=F
   ·obtain O|O:=lt_or_ge ((r-e)/2) 0
    ·linarith only[O,Q,L,b]
    ·obtain A|A:=A
     ·linarith only[H,N,K,O,M,P,Q,C,U,A,F,G,L,E]
     ·linarith only[H,N,K,M,P,C,A,T,F,G,L,E]
   ·linarith only[K,F,G]
   ·obtain O|O:=lt_or_ge ((r-e)/2) 0
    ·linarith only[O,Q,L,b]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[H,N,K,M,P,S,C,U,A,B,F,L,E]
      ·linarith only[H,N,K,O,M,P,S,Q,C,U,A,B,F,E]
      ·linarith only[H,N,K,P,S,C,U,A,B,T,F,L,E]
      ·linarith only[H,N,K,O,M,P,S,Q,C,U,A,B,F,E]
     ·linarith only[H,N,K,M,P,S,C,A,T,F,L,E]
   ·obtain O|O:=lt_or_ge ((r-e)/2) 0
    ·linarith only[O,Q,L,b]
    ·obtain B|B|B|B:=B
     ·obtain A|A:=A
      ·linarith only[H,N,K,M,S,C,U,A,B,F,G,L,E]
      ·linarith only[H,N,K,M,S,C,A,B,T,F,G,L,E]
     ·obtain A|A:=A
      ·linarith only[H,N,K,O,M,S,Q,C,U,A,B,F,G,E]
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·linarith only[H,K,W,S,C,U,A,B,T,F,G,L,E]
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·linarith only[H,N,K,O,M,S,Q,C,U,A,B,F,G,E]
      ·linarith only[H,N,K,M,S,C,A,B,T,F,G,L,E]
private theorem Q75E1188x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=8) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E1188.value i v k r e g c x D+17740*fund:=by
 obtain ⟨G,U,H,V,K,W,L,M,b,N,O,P,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,O,P,B,H,Q,K,L,M,N]
private theorem Q75E1188x2 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (B:h=8) (M:0≤fund) (l:8*k-4*w-34-31*i≤fund):0≤Q75E1188.value i v k r e g c x D+17740*fund:=by
 obtain ⟨O,q,U,s,E,W,t,F,p,m,G,u,Q⟩:=n
 obtain ⟨f,b,N,T,A,y,z,Ua,Ub,Uc,Ud,H,S,C,K,Ue,Uf,P⟩:=o
 have hg:0<g:=by clear * - f B;omega
 suffices ans:0≤(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have L:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
 obtain P|P|P|P:=P
 ·obtain A|A|A:=A
  ·obtain C|C:=C
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,Q,E,W]
    ·obtain K|K:=K
     ·linarith only[L,B,V,M,O,G,Q,T,A,H,S,C,K,F]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,Q,K,E]
      ·linarith only[L,B,j,M,O,G,Q,b,T,A,U,H,C,F]
   ·linarith only[L,B,M,O,G,T,A,U,H,S,C,E,F]
  ·linarith only[B,A,P]
  ·linarith only[L,B,M,O,G,A,U,H,S,P,E,W,F]
 ·obtain d|d:=lt_or_ge ((r-e)/2) 0
  ·linarith only[d,Q,E,W]
  ·obtain K|K:=K
   ·obtain N|N:=N
    ·obtain A|A|A:=A
     ·obtain C|C:=C
      ·linarith only[L,B,d,M,O,G,Q,T,A,H,S,C,K,F]
      ·linarith only[L,B,M,G,T,A,U,H,S,C,K,E,F]
     ·linarith only[B,N,A]
     ·linarith only[L,B,M,O,G,N,A,H,S,K,E,W,F]
    ·linarith only[L,B,d,M,O,G,Q,N,T,H,K,P,W,F]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 1
    ·linarith only[V,Q,K,E]
    ·obtain N|N:=N
     ·obtain A|A|A:=A
      ·obtain C|C:=C
       ·linarith only[L,B,V,M,O,G,Q,b,T,A,H,C,E,F]
       ·linarith only[L,B,M,O,G,T,A,U,H,S,C,E,F]
      ·linarith only[B,N,A]
      ·linarith only[L,l,B,O,G,N,A,U,H,S,K,E,F]
     ·linarith only[L,B,V,M,O,G,Q,b,N,T,H,P,E,F]
 ·linarith only[L,l,B,M,G,f,U,H,S,P,E,F,p,m]
 ·linarith only[L,B,M,G,f,b,U,H,S,P,E,F,m]
private theorem Q75E1188x3 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (B:h=8) (L:0≤fund) (m:8*k-4*w-34-31*i≤fund):0≤Q75E1188.value i v k r e g c x D+17740*fund:=by
 obtain ⟨M,n,U,o,E,p,q,F,N,V,G,O,S⟩:=j
 obtain ⟨T,s,P,Q,t,A,u,y,z,Ua,Ub,C,W,b,H⟩:=l
 have hg:0<g:=by clear * - T B;omega
 suffices ans:0≤(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have K:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,B,L,M,G,O,Q,A,C,W,b,E,F,N]
 ·linarith only[K,B,L,M,G,T,A,C,W,b,E,F,N,V]
 ·obtain d|d:=lt_or_ge ((r-e)/2) 11
  ·linarith only[B,d,n,S,T,A,U,C,E,F,N]
  ·obtain H|H:=H
   ·obtain P|P:=P
    ·linarith only[K,B,L,M,G,O,P,Q,A,C,H,E,F,N]
    ·linarith only[K,B,d,L,M,G,O,S,P,Q,A,C,H,F,N]
   ·obtain f|f:=lt_or_ge ((r-e)/2) 12
    ·linarith only[K,B,f,L,M,G,O,S,T,A,C,H,E,F,V]
    ·linarith only[K,B,f,L,M,G,O,S,Q,A,U,C,H,E,F]
 ·linarith only[K,m,B,G,O,Q,A,U,C,W,b,E,N,V]
theorem Q75E1188good (height:h=8):Q75E1188.Good72 17740 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E1188x0 base cur height pos floor
 ·exact Q75E1188x1 base cur height pos floor
 ·exact Q75E1188x2 base cur height pos floor
 ·exact Q75E1188x3 base cur height pos floor

def Q75E1089 : EdgeRate70 :=⟨727,4642,-5362,-3264,6856,-6488,2177,10001,1633,364⟩
private theorem Q75E1089x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (N:h=16) (n:0≤fund) (o:8*k-4*w-34-31*i≤fund):0≤Q75E1089.value i v k r e g c x D+0*fund:=by
 obtain ⟨K,p,S,q,L,f,j,V,s,E,P,Q,M⟩:=l
 obtain ⟨C,U,W,A,t,u,B,O,T,G⟩:=m
 have hg:¬0<g:=by clear * - C N;omega
 suffices ans:0≤(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*0+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*0+(1633)*c+(364)*x≤0:=by clear * - hn;omega
 obtain G|G|G:=G
 ·obtain d|d:=lt_or_ge ((r-e)/2) 0
  ·linarith only[d,M,L,f]
  ·obtain T|T|T:=T
   ·obtain W|W:=W
    ·linarith only[F,N,P,C,W,S,T,G,L,j,V,E]
    ·linarith only[F,N,K,P,C,W,S,T,G,L,V,E]
   ·linarith only[F,N,d,K,P,M,C,U,S,T,G,L,E]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,K,P,C,A,B,T,G,L,V,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,B,L]
      ·linarith only[F,H,K,P,M,C,A,S,T,G,V,E]
    ·obtain A|A:=A
     ·linarith only[F,d,K,P,M,C,A,B,T,G,V,E]
     ·linarith only[A,B]
    ·linarith only[F,P,C,U,B,S,T,G,L,V,E]
    ·obtain A|A:=A
     ·linarith only[F,d,K,P,M,C,A,B,T,G,V,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,A,L]
      ·linarith only[F,H,K,P,M,C,B,S,T,G,V,E]
 ·obtain W|W:=W
  ·linarith only[F,N,P,Q,C,W,S,G,L,j,V,E]
  ·linarith only[F,N,K,P,Q,C,W,S,G,L,V,E]
 ·obtain O|O|O|O:=O
  ·obtain A|A:=A
   ·linarith only[F,N,K,P,C,U,A,O,G,L,f,E]
   ·linarith only[F,N,K,P,C,A,S,O,G,L,E]
  ·linarith only[N,O,G]
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,M,L,f]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,N,K,P,Q,C,U,A,B,O,L,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,B,L]
      ·linarith only[F,N,H,K,P,Q,M,C,A,B,S,O,E]
    ·obtain A|A:=A
     ·linarith only[F,N,b,K,P,Q,M,C,U,A,B,O,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,K,P,Q,C,U,A,B,O,L,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,b,K,P,Q,M,C,U,A,B,O,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,A,L]
      ·linarith only[F,N,H,K,P,Q,M,C,A,B,S,O,E]
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,M,L,f]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,N,K,Q,C,U,A,B,O,G,L,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,B,L]
      ·linarith only[F,N,H,K,Q,M,C,A,B,S,O,G,E]
    ·obtain A|A:=A
     ·linarith only[F,N,b,K,Q,M,C,U,A,B,O,G,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,K,Q,C,U,A,B,O,G,L,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,b,K,Q,M,C,U,A,B,O,G,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,A,L]
      ·linarith only[F,N,H,K,Q,M,C,A,B,S,O,G,E]
private theorem Q75E1089x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E1089.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,V,W,H,b,d,K,L,M,f⟩:=C
 obtain ⟨B,N,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have P:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x≤0:=by clear * - hn;omega
 linarith only[P,A,F,L,M,B,N,G,O,H,K]
private theorem Q75E1089x2 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (j:0≤fund) (l:8*k-4*w-34-31*i≤fund):0≤Q75E1089.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,m,Q,b,d,S,n,G,f,U,H,o,p⟩:=V
 obtain ⟨T,K,O,P,A,q,s,t,u,y,z,L,N,Ua,B,Ub,Uc,E⟩:=W
 have hg:0<g:=by clear * - T C;omega
 suffices ans:0≤(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have M:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 ·obtain A|A|A:=A
  ·obtain B|B:=B
   ·linarith only[M,C,F,H,K,P,A,L,N,B,S,G]
   ·linarith only[M,C,F,H,K,P,A,Q,L,N,B,G]
  ·linarith only[C,A,E]
  ·linarith only[M,C,F,H,K,A,Q,L,N,E,S,G]
 ·obtain O|O:=O
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·linarith only[M,C,F,H,K,P,A,L,N,B,S,G]
    ·linarith only[M,C,F,H,K,P,A,Q,L,N,B,G]
   ·linarith only[C,O,A]
   ·linarith only[M,C,F,H,K,O,A,Q,L,N,S,G]
  ·obtain B|B:=B
   ·linarith only[M,C,F,H,K,O,P,L,B,E,S,G]
   ·linarith only[M,C,F,H,K,O,P,Q,L,B,E,G]
 ·linarith only[M,C,F,H,T,K,L,N,b,E,G,f,U]
 ·linarith only[M,C,F,H,T,K,L,N,E,d,G,U]
private theorem Q75E1089x3 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (q:0≤fund) (s:8*k-4*w-34-31*i≤fund):0≤Q75E1089.value i v k r e g c x D+0*fund:=by
 obtain ⟨H,d,o,P,p,t,u,E,L,Q,F,M,O⟩:=m
 obtain ⟨T,V,N,S,y,C,z,Ua,Ub,Uc,A,K,f,j,b⟩:=n
 have hg:0<g:=by clear * - T B;omega
 suffices ans:0≤(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x≤0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 ·linarith only[G,B,H,F,M,S,C,K,f,j,P,E,L]
 ·linarith only[G,B,H,F,T,C,K,f,j,P,E,L,Q]
 ·obtain l|l:=lt_or_ge ((r-e)/2) 22
  ·linarith only[G,B,l,d,F,M,O,T,C,K,p,E,L,Q]
  ·obtain U|U:=lt_or_ge ((r-e)/2) 23
   ·obtain W|W:=lt_or_ge e 1
    ·linarith only[B,U,W,d,O,T,C,o,K,E,L]
    ·obtain A|A|A|A:=A
     ·linarith only[G,B,U,H,d,F,M,O,S,C,A,K,E,L]
     ·linarith only[G,l,W,H,F,O,A,K,f,j,E,L,Q]
     ·linarith only[G,B,W,H,F,M,T,V,A,K,E,L,Q]
     ·obtain b|b:=b
      ·obtain N|N:=N
       ·linarith only[G,B,U,H,d,F,M,O,N,S,C,K,E,L]
       ·linarith only[G,B,l,W,H,F,M,O,N,S,A,b,E]
      ·linarith only[G,B,U,W,H,F,M,O,T,C,K,b,E,Q]
   ·obtain A|A|A|A:=A
    ·linarith only[G,B,H,F,M,V,S,C,A,K,P,E,L]
    ·linarith only[G,B,U,H,F,O,V,C,A,K,P,E,L,Q]
    ·linarith only[G,B,H,F,M,T,V,A,K,P,E,L,Q]
    ·obtain N|N:=N
     ·linarith only[G,B,H,F,M,V,N,S,C,K,P,E,L]
     ·linarith only[G,B,U,H,F,M,O,V,N,S,A,P,E]
 ·linarith only[G,B,H,F,M,S,C,K,f,j,P,L,Q]
theorem Q75E1089good (height:h=16):Q75E1089.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E1089x0 base cur height pos floor
 ·exact Q75E1089x1 base cur height pos floor
 ·exact Q75E1089x2 base cur height pos floor
 ·exact Q75E1089x3 base cur height pos floor

def Q75E532 : EdgeRate70 :=⟨1,5002,-4999,-3079,4517,-6088,2054,10001,1541,377⟩
private theorem Q75E532x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (K:h=16) (l:0≤fund) (M:8*k-4*w-34-31*i≤fund):0≤Q75E532.value i v k r e g c x D+94*fund:=by
 obtain ⟨N,p,U,q,L,b,m,f,s,F,O,P,Q⟩:=n
 obtain ⟨E,S,W,A,t,u,B,C,V,G⟩:=o
 have hg:¬0<g:=by clear * - E K;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain W|W:=W
 ·obtain G|G|G:=G
  ·obtain d|d:=lt_or_ge ((r-e)/2) 0
   ·linarith only[d,Q,L,b]
   ·obtain V|V|V:=V
    ·linarith only[H,K,l,O,E,W,U,V,G,L,m,f,F]
    ·linarith only[H,M,K,d,N,O,Q,E,S,U,V,G,L,F]
    ·obtain A|A:=A
     ·linarith only[H,d,l,N,O,Q,E,S,W,A,G,f,F]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,Q,A,L]
      ·linarith only[H,j,l,N,O,Q,E,W,U,V,G,f,F]
  ·linarith only[H,K,l,O,P,E,W,U,G,L,m,f,F]
  ·obtain C|C|C|C:=C
   ·obtain A|A:=A
    ·linarith only[H,M,K,N,O,E,S,A,C,G,L,b,F]
    ·linarith only[H,M,K,N,O,E,A,U,C,G,L,F]
   ·linarith only[K,C,G]
   ·obtain T|T:=lt_or_ge ((r-e)/2) 0
    ·linarith only[T,Q,L,b]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[H,M,K,N,O,P,E,S,A,B,C,L,F]
      ·linarith only[H,M,K,T,N,O,P,Q,E,S,A,B,C,F]
      ·linarith only[H,M,K,O,P,E,S,A,B,U,C,L,F]
      ·linarith only[H,M,K,T,N,O,P,Q,E,S,A,B,C,F]
     ·linarith only[H,M,K,N,O,P,E,A,U,C,L,F]
   ·obtain T|T:=lt_or_ge ((r-e)/2) 0
    ·linarith only[T,Q,L,b]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[H,M,K,N,P,E,S,A,B,C,G,L,F]
      ·linarith only[H,M,K,T,N,P,Q,E,S,A,B,C,G,F]
      ·linarith only[H,M,K,P,E,S,A,B,U,C,G,L,F]
      ·linarith only[H,M,K,T,N,P,Q,E,S,A,B,C,G,F]
     ·linarith only[H,M,K,N,P,E,A,U,C,G,L,F]
 ·obtain G|G|G:=G
  ·obtain d|d:=lt_or_ge ((r-e)/2) 0
   ·linarith only[d,Q,L,b]
   ·obtain V|V|V:=V
    ·linarith only[H,M,K,N,O,E,W,U,V,G,L,f,F]
    ·linarith only[H,M,K,d,N,O,Q,E,S,U,V,G,L,F]
    ·obtain A|A:=A
     ·linarith only[H,d,l,N,O,Q,E,W,A,G,b,f,F]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,Q,A,L]
      ·linarith only[H,j,l,N,O,Q,E,A,U,V,G,f,F]
  ·linarith only[H,M,K,N,O,P,E,W,U,G,L,f,F]
  ·obtain C|C|C|C:=C
   ·obtain A|A:=A
    ·linarith only[H,M,K,N,O,E,S,A,C,G,L,b,F]
    ·linarith only[H,M,K,N,O,E,A,U,C,G,L,F]
   ·linarith only[K,C,G]
   ·obtain T|T:=lt_or_ge ((r-e)/2) 0
    ·linarith only[T,Q,L,b]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[H,M,K,N,O,P,E,S,A,B,C,L,F]
      ·linarith only[H,M,K,T,N,O,P,Q,E,S,A,B,C,F]
      ·linarith only[H,M,K,O,P,E,S,A,B,U,C,L,F]
      ·linarith only[H,M,K,T,N,O,P,Q,E,S,A,B,C,F]
     ·linarith only[H,M,K,N,O,P,E,A,U,C,L,F]
   ·obtain T|T:=lt_or_ge ((r-e)/2) 0
    ·linarith only[T,Q,L,b]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[H,M,K,N,P,E,S,A,B,C,G,L,F]
      ·linarith only[H,M,K,T,N,P,Q,E,S,A,B,C,G,F]
      ·linarith only[H,M,K,P,E,S,A,B,U,C,G,L,F]
      ·linarith only[H,M,K,T,N,P,Q,E,S,A,B,C,G,F]
     ·linarith only[H,M,K,N,P,E,A,U,C,G,L,F]
private theorem Q75E532x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund):0≤Q75E532.value i v k r e g c x D+94*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 linarith only[S,G,A,F,H,N,O,B,P,Q,K,L,M]
private theorem Q75E532x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (F:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75E532.value i v k r e g c x D+94*fund:=by
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - U C;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have M:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 ·obtain A|A|A:=A
  ·obtain B|B:=B
   ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,S,G]
   ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,W,G]
  ·linarith only[C,A,E]
  ·linarith only[M,V,C,F,H,K,A,T,L,O,E,S,G]
 ·obtain P|P:=P
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,S,G]
    ·linarith only[M,C,F,N,H,K,Q,A,T,L,O,B,G]
   ·linarith only[C,P,A]
   ·linarith only[M,V,C,F,H,K,P,A,T,L,O,S,G]
  ·obtain B|B:=B
   ·linarith only[M,C,F,N,H,K,P,Q,L,B,E,S,G]
   ·linarith only[M,C,F,N,H,K,P,Q,L,B,E,W,G]
 ·linarith only[M,C,F,N,H,U,K,L,O,j,E,G,l,b]
 ·linarith only[M,C,F,N,H,U,K,T,L,O,E,G,b]
private theorem Q75E532x3 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (K:0≤fund) (q:8*k-4*w-34-31*i≤fund):0≤Q75E532.value i v k r e g c x D+94*fund:=by
 obtain ⟨N,m,b,Q,s,t,u,E,L,U,F,M,P⟩:=o
 obtain ⟨V,d,O,S,y,C,z,Ua,Ub,Uc,A,G,j,n,f⟩:=p
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 ·linarith only[H,B,K,N,F,M,S,C,G,j,n,Q,E,L]
 ·linarith only[H,B,K,N,F,V,C,G,j,n,Q,E,L,U]
 ·obtain W|W:=lt_or_ge ((r-e)/2) 23
  ·obtain T|T:=lt_or_ge e 1
   ·linarith only[B,W,T,m,P,V,C,b,G,E,L]
   ·obtain l|l:=lt_or_ge ((r-e)/2) 22
    ·linarith only[B,l,m,P,V,C,b,G,s,E,L]
    ·obtain A|A|A|A:=A
     ·linarith only[H,B,W,T,K,F,M,P,S,C,b,A,G,E,L]
     ·linarith only[H,T,l,K,N,F,P,A,G,j,n,E,L,U]
     ·linarith only[H,B,T,K,N,F,M,V,d,A,G,E,L,U]
     ·obtain f|f:=f
      ·obtain O|O:=O
       ·linarith only[H,B,W,T,K,F,M,P,O,S,C,b,G,E,L]
       ·linarith only[H,B,T,l,K,N,F,M,P,O,S,A,f,E]
      ·linarith only[H,B,W,T,K,F,M,P,V,C,b,G,f,E,U]
  ·obtain A|A|A|A:=A
   ·linarith only[H,B,K,N,F,M,d,S,C,A,G,Q,E,L]
   ·linarith only[H,B,W,K,N,F,P,d,C,A,G,Q,E,L,U]
   ·linarith only[H,B,K,N,F,M,V,d,A,G,Q,E,L,U]
   ·obtain O|O:=O
    ·linarith only[H,B,K,N,F,M,d,O,S,C,G,Q,E,L]
    ·linarith only[H,B,W,K,N,F,M,P,d,O,S,A,Q,E]
 ·linarith only[H,q,B,m,F,M,S,C,b,G,j,Q,L,U]
theorem Q75E532good (height:h=16):Q75E532.Good72 94 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E532x0 base cur height pos floor
 ·exact Q75E532x1 base cur height pos floor
 ·exact Q75E532x2 base cur height pos floor
 ·exact Q75E532x3 base cur height pos floor

def Q75E572 : EdgeRate70 :=⟨1,5002,-4999,-3079,4509,-6095,2054,10001,1541,377⟩
private theorem Q75E572x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (K:h=16) (l:0≤fund) (M:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 obtain ⟨N,p,U,q,L,b,m,f,s,F,O,P,Q⟩:=n
 obtain ⟨E,S,W,A,t,u,B,C,V,G⟩:=o
 have hg:¬0<g:=by clear * - E K;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain W|W:=W
 ·obtain G|G|G:=G
  ·obtain d|d:=lt_or_ge ((r-e)/2) 0
   ·linarith only[d,Q,L,b]
   ·obtain V|V|V:=V
    ·linarith only[H,K,l,O,E,W,U,V,G,L,m,f,F]
    ·linarith only[H,M,K,d,N,O,Q,E,S,U,V,G,L,F]
    ·obtain A|A:=A
     ·linarith only[H,d,l,N,O,Q,E,S,W,A,G,f,F]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,Q,A,L]
      ·linarith only[H,j,l,N,O,Q,E,W,U,V,G,f,F]
  ·linarith only[H,K,l,O,P,E,W,U,G,L,m,f,F]
  ·obtain C|C|C|C:=C
   ·obtain A|A:=A
    ·linarith only[H,M,K,N,O,E,S,A,C,G,L,b,F]
    ·linarith only[H,M,K,N,O,E,A,U,C,G,L,F]
   ·linarith only[K,C,G]
   ·obtain T|T:=lt_or_ge ((r-e)/2) 0
    ·linarith only[T,Q,L,b]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[H,M,K,N,O,P,E,S,A,B,C,L,F]
      ·linarith only[H,M,K,T,N,O,P,Q,E,S,A,B,C,F]
      ·linarith only[H,M,K,O,P,E,S,A,B,U,C,L,F]
      ·linarith only[H,M,K,T,N,O,P,Q,E,S,A,B,C,F]
     ·linarith only[H,M,K,N,O,P,E,A,U,C,L,F]
   ·obtain T|T:=lt_or_ge ((r-e)/2) 0
    ·linarith only[T,Q,L,b]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[H,M,K,N,P,E,S,A,B,C,G,L,F]
      ·linarith only[H,M,K,T,N,P,Q,E,S,A,B,C,G,F]
      ·linarith only[H,M,K,P,E,S,A,B,U,C,G,L,F]
      ·linarith only[H,M,K,T,N,P,Q,E,S,A,B,C,G,F]
     ·linarith only[H,M,K,N,P,E,A,U,C,G,L,F]
 ·obtain G|G|G:=G
  ·obtain d|d:=lt_or_ge ((r-e)/2) 0
   ·linarith only[d,Q,L,b]
   ·obtain V|V|V:=V
    ·linarith only[H,M,K,N,O,E,W,U,V,G,L,f,F]
    ·linarith only[H,M,K,d,N,O,Q,E,S,U,V,G,L,F]
    ·obtain A|A:=A
     ·linarith only[H,d,l,N,O,Q,E,W,A,G,b,f,F]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,Q,A,L]
      ·linarith only[H,j,l,N,O,Q,E,A,U,V,G,f,F]
  ·linarith only[H,M,K,N,O,P,E,W,U,G,L,f,F]
  ·obtain C|C|C|C:=C
   ·obtain A|A:=A
    ·linarith only[H,M,K,N,O,E,S,A,C,G,L,b,F]
    ·linarith only[H,M,K,N,O,E,A,U,C,G,L,F]
   ·linarith only[K,C,G]
   ·obtain T|T:=lt_or_ge ((r-e)/2) 0
    ·linarith only[T,Q,L,b]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[H,M,K,N,O,P,E,S,A,B,C,L,F]
      ·linarith only[H,M,K,T,N,O,P,Q,E,S,A,B,C,F]
      ·linarith only[H,M,K,O,P,E,S,A,B,U,C,L,F]
      ·linarith only[H,M,K,T,N,O,P,Q,E,S,A,B,C,F]
     ·linarith only[H,M,K,N,O,P,E,A,U,C,L,F]
   ·obtain T|T:=lt_or_ge ((r-e)/2) 0
    ·linarith only[T,Q,L,b]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[H,M,K,N,P,E,S,A,B,C,G,L,F]
      ·linarith only[H,M,K,T,N,P,Q,E,S,A,B,C,G,F]
      ·linarith only[H,M,K,P,E,S,A,B,U,C,G,L,F]
      ·linarith only[H,M,K,T,N,P,Q,E,S,A,B,C,G,F]
     ·linarith only[H,M,K,N,P,E,A,U,C,G,L,F]
private theorem Q75E572x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 linarith only[S,G,A,F,H,N,O,B,P,Q,K,L,M]
private theorem Q75E572x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (F:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - U C;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have M:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 ·obtain A|A|A:=A
  ·obtain B|B:=B
   ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,S,G]
   ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,W,G]
  ·linarith only[C,A,E]
  ·linarith only[M,V,C,F,H,K,A,T,L,O,E,S,G]
 ·obtain P|P:=P
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,S,G]
    ·linarith only[M,C,F,N,H,K,Q,A,T,L,O,B,G]
   ·linarith only[C,P,A]
   ·linarith only[M,V,C,F,H,K,P,A,T,L,O,S,G]
  ·obtain B|B:=B
   ·linarith only[M,C,F,N,H,K,P,Q,L,B,E,S,G]
   ·linarith only[M,C,F,N,H,K,P,Q,L,B,E,W,G]
 ·linarith only[M,C,F,N,H,U,K,L,O,j,E,G,l,b]
 ·linarith only[M,C,F,N,H,U,K,T,L,O,E,G,b]
private theorem Q75E572x3 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (K:0≤fund) (q:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 obtain ⟨N,m,b,Q,s,t,u,E,L,U,F,M,P⟩:=o
 obtain ⟨V,d,O,S,y,C,z,Ua,Ub,Uc,A,G,j,n,f⟩:=p
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 ·linarith only[H,B,K,N,F,M,S,C,G,j,n,Q,E,L]
 ·linarith only[H,B,K,N,F,V,C,G,j,n,Q,E,L,U]
 ·obtain W|W:=lt_or_ge ((r-e)/2) 23
  ·obtain T|T:=lt_or_ge e 1
   ·linarith only[B,W,T,m,P,V,C,b,G,E,L]
   ·obtain l|l:=lt_or_ge ((r-e)/2) 22
    ·linarith only[B,l,m,P,V,C,b,G,s,E,L]
    ·obtain A|A|A|A:=A
     ·linarith only[H,B,W,T,K,F,M,P,S,C,b,A,G,E,L]
     ·linarith only[H,T,l,K,N,F,P,A,G,j,n,E,L,U]
     ·linarith only[H,B,T,K,N,F,M,V,d,A,G,E,L,U]
     ·obtain f|f:=f
      ·obtain O|O:=O
       ·linarith only[H,B,W,T,K,F,M,P,O,S,C,b,G,E,L]
       ·linarith only[H,B,T,l,K,N,F,M,P,O,S,A,f,E]
      ·linarith only[H,B,W,T,K,F,M,P,V,C,b,G,f,E,U]
  ·obtain A|A|A|A:=A
   ·linarith only[H,B,K,N,F,M,d,S,C,A,G,Q,E,L]
   ·linarith only[H,B,W,K,N,F,P,d,C,A,G,Q,E,L,U]
   ·linarith only[H,B,K,N,F,M,V,d,A,G,Q,E,L,U]
   ·obtain O|O:=O
    ·linarith only[H,B,K,N,F,M,d,O,S,C,G,Q,E,L]
    ·linarith only[H,B,W,K,N,F,M,P,d,O,S,A,Q,E]
 ·linarith only[H,q,B,m,F,M,S,C,b,G,j,Q,L,U]
theorem Q75E572good (height:h=16):Q75E572.Good72 94 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E572x0 base cur height pos floor
 ·exact Q75E572x1 base cur height pos floor
 ·exact Q75E572x2 base cur height pos floor
 ·exact Q75E572x3 base cur height pos floor

def Q75E614 : EdgeRate70 :=⟨2088,498961,-501043,-308566,455142,-610751,205711,1000001,154284,37515⟩
private theorem Q75E614x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (L:h=16) (d:0≤fund) (O:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=by clear * - C L;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*0+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*0+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 obtain j|j:=j
 ·obtain F|F|F:=F
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,P,K,f]
   ·obtain S|S|S:=S
    ·linarith only[G,L,d,N,C,j,T,S,F,K,m,W,E]
    ·linarith only[G,O,L,b,M,N,P,C,U,T,S,F,K,E]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,d,M,N,C,A,B,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
      ·linarith only[G,b,d,N,P,C,B,T,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
     ·obtain l|l:=lt_or_ge ((r-e)/2) 1
      ·linarith only[l,P,A,K]
      ·linarith only[G,l,d,M,N,P,C,A,T,S,F,W,E]
  ·linarith only[G,L,d,N,Q,C,j,T,F,K,m,W,E]
  ·obtain H|H|H|H:=H
   ·obtain A|A:=A
    ·linarith only[G,O,L,M,N,C,U,A,H,F,K,f,E]
    ·linarith only[G,O,L,M,N,C,A,T,H,F,K,E]
   ·linarith only[L,H,F]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,N,Q,C,U,A,B,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
      ·linarith only[G,O,L,N,Q,C,U,A,B,T,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
     ·linarith only[G,O,L,M,N,Q,C,A,T,H,K,E]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,Q,C,U,A,B,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
      ·linarith only[G,O,L,Q,C,U,A,B,T,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
     ·linarith only[G,O,L,M,Q,C,A,T,H,F,K,E]
 ·obtain F|F|F:=F
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,P,K,f]
   ·obtain S|S|S:=S
    ·linarith only[G,O,L,M,N,C,j,T,S,F,K,W,E]
    ·linarith only[G,O,L,b,M,N,P,C,U,T,S,F,K,E]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,d,M,N,C,A,B,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
      ·linarith only[G,b,d,N,P,C,B,T,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
     ·obtain l|l:=lt_or_ge ((r-e)/2) 1
      ·linarith only[l,P,A,K]
      ·linarith only[G,l,d,M,N,P,C,A,T,S,F,W,E]
  ·linarith only[G,O,L,M,N,Q,C,j,T,F,K,W,E]
  ·obtain H|H|H|H:=H
   ·obtain A|A:=A
    ·linarith only[G,O,L,M,N,C,U,A,H,F,K,f,E]
    ·linarith only[G,O,L,M,N,C,A,T,H,F,K,E]
   ·linarith only[L,H,F]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,N,Q,C,U,A,B,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
      ·linarith only[G,O,L,N,Q,C,U,A,B,T,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
     ·linarith only[G,O,L,M,N,Q,C,A,T,H,K,E]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,Q,C,U,A,B,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
      ·linarith only[G,O,L,Q,C,U,A,B,T,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
     ·linarith only[G,O,L,M,Q,C,A,T,H,F,K,E]
private theorem Q75E614x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 linarith only[S,G,A,F,H,N,O,B,P,Q,K,L,M]
private theorem Q75E614x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (F:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - U C;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have M:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 ·obtain A|A|A:=A
  ·obtain B|B:=B
   ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,S,G]
   ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,W,G]
  ·linarith only[C,A,E]
  ·linarith only[M,V,C,F,H,K,A,T,L,O,E,S,G]
 ·obtain P|P:=P
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,S,G]
    ·linarith only[M,C,F,N,H,K,Q,A,T,L,O,B,G]
   ·linarith only[C,P,A]
   ·linarith only[M,V,C,F,H,K,P,A,T,L,O,S,G]
  ·obtain B|B:=B
   ·linarith only[M,C,F,N,H,K,P,Q,L,B,E,S,G]
   ·linarith only[M,C,F,N,H,K,P,Q,L,B,E,W,G]
 ·linarith only[M,C,F,N,H,U,K,L,O,j,E,G,l,b]
 ·linarith only[M,C,F,N,H,U,K,T,L,O,E,G,b]
private theorem Q75E614x3 (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (L:0≤fund) (s:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 obtain ⟨N,n,V,P,t,u,y,F,G,Q,H,M,O⟩:=p
 obtain ⟨S,W,d,T,z,C,Ua,Ub,Uc,Ud,A,E,l,o,f⟩:=q
 have hg:0<g:=by clear * - S B;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have K:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 ·linarith only[K,B,L,N,H,M,T,C,E,l,o,P,F,G]
 ·linarith only[K,B,L,N,H,S,C,E,l,o,P,F,G,Q]
 ·obtain b|b:=lt_or_ge ((r-e)/2) 23
  ·obtain U|U:=lt_or_ge e 1
   ·linarith only[B,b,U,n,O,S,C,V,E,F,G]
   ·obtain j|j:=lt_or_ge ((r-e)/2) 22
    ·linarith only[B,j,n,O,S,C,V,E,t,F,G]
    ·obtain A|A|A|A:=A
     ·linarith only[K,B,b,U,L,H,M,O,T,C,V,A,E,F,G]
     ·linarith only[K,U,j,L,N,H,O,A,E,l,o,F,G,Q]
     ·linarith only[K,B,U,L,N,H,M,S,W,A,E,F,G,Q]
     ·obtain m|m:=lt_or_ge k 42
      ·linarith only[K,B,U,j,m,L,H,M,O,T,V,A,E,F,G]
      ·obtain f|f:=f
       ·linarith only[K,B,U,j,m,L,N,H,M,O,C,E,f,G,Q]
       ·linarith only[K,B,b,m,L,H,M,O,S,C,V,E,f,F,Q]
  ·obtain A|A|A|A:=A
   ·linarith only[K,B,L,N,H,M,W,T,C,A,E,P,F,G]
   ·linarith only[K,B,b,L,N,H,O,W,C,A,E,P,F,G,Q]
   ·linarith only[K,B,L,N,H,M,S,W,A,E,P,F,G,Q]
   ·obtain d|d:=d
    ·linarith only[K,B,L,N,H,M,W,d,T,C,E,P,F,G]
    ·linarith only[K,B,b,L,N,H,M,O,W,d,T,A,P,F]
 ·linarith only[K,s,B,n,H,M,T,C,V,E,l,P,G,Q]
theorem Q75E614good (height:h=16):Q75E614.Good72 9118 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E614x0 base cur height pos floor
 ·exact Q75E614x1 base cur height pos floor
 ·exact Q75E614x2 base cur height pos floor
 ·exact Q75E614x3 base cur height pos floor

def Q75E651 : EdgeRate70 :=⟨18,8000,-8010,-4853,7283,-9765,3236,10001,2428,592⟩
private theorem Q75E651x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (L:h=16) (d:0≤fund) (O:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=by clear * - C L;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*0+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*0+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 obtain j|j:=j
 ·obtain F|F|F:=F
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,P,K,f]
   ·obtain S|S|S:=S
    ·linarith only[G,L,d,N,C,j,T,S,F,K,m,W,E]
    ·linarith only[G,O,L,b,M,N,P,C,U,T,S,F,K,E]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,d,M,N,C,A,B,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
      ·linarith only[G,b,d,N,P,C,B,T,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
     ·obtain l|l:=lt_or_ge ((r-e)/2) 1
      ·linarith only[l,P,A,K]
      ·linarith only[G,l,d,M,N,P,C,A,T,S,F,W,E]
  ·linarith only[G,L,d,N,Q,C,j,T,F,K,m,W,E]
  ·obtain H|H|H|H:=H
   ·obtain A|A:=A
    ·linarith only[G,O,L,M,N,C,U,A,H,F,K,f,E]
    ·linarith only[G,O,L,M,N,C,A,T,H,F,K,E]
   ·linarith only[L,H,F]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,N,Q,C,U,A,B,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
      ·linarith only[G,O,L,N,Q,C,U,A,B,T,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
     ·linarith only[G,O,L,M,N,Q,C,A,T,H,K,E]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,Q,C,U,A,B,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
      ·linarith only[G,O,L,Q,C,U,A,B,T,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
     ·linarith only[G,O,L,M,Q,C,A,T,H,F,K,E]
 ·obtain F|F|F:=F
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,P,K,f]
   ·obtain S|S|S:=S
    ·linarith only[G,O,L,M,N,C,j,T,S,F,K,W,E]
    ·linarith only[G,O,L,b,M,N,P,C,U,T,S,F,K,E]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,d,M,N,C,A,B,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
      ·linarith only[G,b,d,N,P,C,B,T,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
     ·obtain l|l:=lt_or_ge ((r-e)/2) 1
      ·linarith only[l,P,A,K]
      ·linarith only[G,l,d,M,N,P,C,A,T,S,F,W,E]
  ·linarith only[G,O,L,M,N,Q,C,j,T,F,K,W,E]
  ·obtain H|H|H|H:=H
   ·obtain A|A:=A
    ·linarith only[G,O,L,M,N,C,U,A,H,F,K,f,E]
    ·linarith only[G,O,L,M,N,C,A,T,H,F,K,E]
   ·linarith only[L,H,F]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,N,Q,C,U,A,B,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
      ·linarith only[G,O,L,N,Q,C,U,A,B,T,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
     ·linarith only[G,O,L,M,N,Q,C,A,T,H,K,E]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,Q,C,U,A,B,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
      ·linarith only[G,O,L,Q,C,U,A,B,T,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
     ·linarith only[G,O,L,M,Q,C,A,T,H,F,K,E]
private theorem Q75E651x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,N,O,B,P,H,Q,K,L,M]
private theorem Q75E651x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=16) (N:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 obtain ⟨O,m,Q,n,j,T,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,P,U,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have L:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 ·obtain A|A|A:=A
  ·obtain U|U:=U
   ·obtain C|C:=C
    ·linarith only[L,B,N,O,F,G,S,A,K,P,C,T,E]
    ·linarith only[L,B,N,O,F,G,S,A,Q,K,U,C,E]
   ·linarith only[L,V,B,N,F,G,S,A,Q,K,P,U,E]
  ·linarith only[B,A,M]
  ·linarith only[L,V,B,O,F,G,A,Q,K,P,M,T,E]
 ·obtain C|C:=C
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,O,F,G,S,A,K,P,C,T,E]
    ·linarith only[B,H,A]
    ·linarith only[L,B,N,O,F,G,H,A,K,P,C,T,E]
   ·linarith only[L,B,N,O,F,G,H,S,K,C,M,T,E]
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,O,F,G,S,A,Q,K,P,C,E]
    ·linarith only[B,H,A]
    ·linarith only[L,V,B,O,F,G,H,A,Q,K,P,C,E]
   ·linarith only[L,B,N,O,F,G,H,S,K,C,M,j,E]
 ·linarith only[L,V,B,N,F,W,G,Q,K,P,M,E,l,b]
 ·linarith only[L,B,N,O,F,W,G,Q,K,P,M,E,b]
private theorem Q75E651x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (K:0≤fund) (l:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 obtain ⟨U,o,O,p,m,t,u,C,F,V,G,M,N⟩:=q
 obtain ⟨P,b,W,Q,y,A,z,Ua,Ub,Uc,L,E,d,n,S⟩:=s
 have hg:0<g:=by clear * - P B;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,B,K,U,G,M,b,Q,A,E,d,n,C,F]
 ·linarith only[H,B,K,U,G,P,A,E,d,n,p,C,F,V]
 ·obtain T|T:=lt_or_ge ((r-e)/2) 23
  ·obtain f|f:=lt_or_ge e 1
   ·linarith only[B,T,f,o,N,P,A,O,E,C,F]
   ·obtain j|j:=lt_or_ge ((r-e)/2) 22
    ·linarith only[B,j,o,N,P,A,O,E,m,C,F]
    ·obtain L|L|L|L:=L
     ·linarith only[H,B,T,K,G,M,N,Q,A,O,L,E,m,C,F]
     ·linarith only[H,f,j,K,U,G,N,b,L,E,d,C,F,V]
     ·linarith only[H,l,B,K,G,M,P,b,O,L,E,C,F,V]
     ·obtain S|S:=S
      ·obtain W|W:=W
       ·linarith only[H,l,B,T,K,G,M,N,W,Q,A,E,S,C,F]
       ·linarith only[H,B,f,j,K,U,G,M,N,W,Q,L,S,C]
      ·linarith only[H,B,T,K,G,M,N,P,A,O,E,S,m,C,V]
  ·linarith only[H,B,T,K,U,G,M,N,b,Q,A,O,E,C,F]
 ·linarith only[H,l,B,G,M,Q,A,O,E,d,n,p,F,V]
theorem Q75E651good (height:h=16):Q75E651.Good72 146 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E651x0 base cur height pos floor
 ·exact Q75E651x1 base cur height pos floor
 ·exact Q75E651x2 base cur height pos floor
 ·exact Q75E651x3 base cur height pos floor

def Q75E210 : EdgeRate70 :=⟨1,8229,-8226,-4957,8959,-9999,3305,10001,2480,577⟩
private theorem Q75E210x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=32) (f:0≤fund) (Q:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 obtain ⟨M,o,T,p,H,j,l,b,q,C,O,V,P⟩:=m
 obtain ⟨B,W,U,A,s,t,L,N,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*0+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*0+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 ·obtain U|U:=U
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,j]
   ·obtain S|S|S:=S
    ·linarith only[F,G,f,O,B,U,T,S,E,H,l,b,C]
    ·linarith only[F,Q,G,K,M,O,P,B,W,T,S,E,H,C]
    ·obtain A|A:=A
     ·linarith only[F,K,f,M,O,P,B,W,U,A,E,b,C]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,P,A,H]
      ·linarith only[F,d,f,M,O,P,B,U,T,S,E,b,C]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,j]
   ·obtain S|S|S:=S
    ·linarith only[F,Q,G,M,O,B,U,T,S,E,H,b,C]
    ·linarith only[F,Q,G,K,M,O,P,B,W,T,S,E,H,C]
    ·obtain A|A:=A
     ·linarith only[F,K,f,M,O,P,B,U,A,E,j,b,C]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,P,A,H]
      ·linarith only[F,d,f,M,O,P,B,A,T,S,E,b,C]
 ·obtain U|U:=U
  ·linarith only[F,G,f,O,V,B,U,T,E,H,l,b,C]
  ·linarith only[F,Q,G,M,O,V,B,U,T,E,H,b,C]
 ·obtain N|N|N|N:=N
  ·linarith only[F,Q,G,M,O,B,W,T,N,E,H,j,C]
  ·linarith only[G,N,E]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,j]
   ·obtain A|A:=A
    ·obtain L|L|L|L:=L
     ·linarith only[F,Q,G,M,O,V,B,W,A,L,N,H,C]
     ·linarith only[F,Q,G,K,M,O,V,P,B,W,A,L,N,C]
     ·linarith only[F,Q,G,O,V,B,W,A,L,T,N,H,C]
     ·linarith only[F,Q,G,K,M,O,V,P,B,W,A,L,N,C]
    ·linarith only[F,Q,G,M,O,V,B,A,T,N,H,C]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,j]
   ·obtain A|A:=A
    ·obtain L|L|L|L:=L
     ·linarith only[F,Q,G,M,V,B,W,A,L,N,E,H,C]
     ·linarith only[F,Q,G,K,M,V,P,B,W,A,L,N,E,C]
     ·linarith only[F,Q,G,V,B,W,A,L,T,N,E,H,C]
     ·linarith only[F,Q,G,K,M,V,P,B,W,A,L,N,E,C]
    ·linarith only[F,Q,G,M,V,B,A,T,N,E,H,C]
private theorem Q75E210x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,N,O,B,P,H,Q,K,L,M]
private theorem Q75E210x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (P:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,C,Ub,Uc,L⟩:=f
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have M:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain L|L|L|L:=L
 ·obtain A|A|A:=A
  ·obtain C|C:=C
   ·linarith only[M,B,P,N,G,H,Q,A,K,O,C,U,F]
   ·linarith only[M,B,P,N,G,H,Q,A,K,O,C,W,F]
  ·linarith only[B,A,L]
  ·linarith only[M,S,B,N,G,H,A,T,K,O,L,U,F]
 ·obtain C|C:=C
  ·obtain E|E:=E
   ·obtain A|A|A:=A
    ·linarith only[M,B,P,N,G,H,Q,A,K,O,C,U,F]
    ·linarith only[B,E,A]
    ·linarith only[M,S,B,P,G,H,E,A,K,O,C,U,F]
   ·linarith only[M,B,P,N,G,H,E,Q,K,C,L,U,F]
  ·obtain E|E:=E
   ·obtain A|A|A:=A
    ·linarith only[M,B,P,N,G,H,Q,A,T,K,O,C,F]
    ·linarith only[B,E,A]
    ·linarith only[M,S,B,N,G,H,E,A,T,K,O,C,F]
   ·linarith only[M,B,P,N,G,H,E,Q,K,C,L,W,F]
 ·linarith only[M,S,B,P,G,V,H,T,K,O,L,F,j,b]
 ·linarith only[M,S,B,N,G,V,H,T,K,O,L,F,b]
private theorem Q75E210x3 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (G:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 obtain ⟨T,n,U,V,o,p,q,H,K,O,C,M,f⟩:=l
 obtain ⟨W,N,P,Q,s,A,t,u,y,z,E,L,b,j,Ua⟩:=m
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[F,B,G,T,C,M,N,Q,A,L,b,j,H,K]
 ·linarith only[F,B,G,T,C,W,A,L,b,j,V,H,K,O]
 ·obtain d|d:=lt_or_ge ((r-e)/2) 45
  ·linarith only[F,B,d,G,n,C,M,f,W,A,L,o,H,K,O]
  ·obtain E|E|E|E:=E
   ·linarith only[F,S,B,G,C,M,N,Q,A,U,E,L,H,K]
   ·linarith only[F,d,G,T,C,f,N,E,L,b,V,H,K,O]
   ·linarith only[F,S,B,G,C,M,W,N,U,E,L,H,K,O]
   ·obtain P|P:=P
    ·linarith only[F,S,B,G,C,M,N,P,Q,A,U,L,H,K]
    ·linarith only[F,B,d,G,T,C,M,f,N,P,Q,E,V,H]
 ·linarith only[F,S,B,C,M,Q,A,U,L,b,j,V,K,O]
theorem Q75E210good (height:h=32):Q75E210.Good72 144 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E210x0 base cur height pos floor
 ·exact Q75E210x1 base cur height pos floor
 ·exact Q75E210x2 base cur height pos floor
 ·exact Q75E210x3 base cur height pos floor

def Q75E249 : EdgeRate70 :=⟨0,82344,-82344,-48957,97943,-100000,32638,0,24479,5692⟩
private theorem Q75E249x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (H:h=32) (f:0≤fund) (N:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 obtain ⟨L,p,P,q,K,j,m,l,s,E,O,Q,S⟩:=n
 obtain ⟨C,U,V,A,t,u,B,M,T,G⟩:=o
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 obtain G|G|G:=G
 ·obtain V|V:=V
  ·obtain T|T|T:=T
   ·linarith only[F,H,f,O,C,V,P,T,G,K,m,l,E]
   ·linarith only[F,N,H,L,O,C,U,V,P,T,G,K,E]
   ·obtain b|b:=lt_or_ge ((r-e)/2) 0
    ·linarith only[b,S,K,j]
    ·obtain A|A:=A
     ·linarith only[F,b,f,L,O,S,C,A,G,E]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,S,A,K]
      ·linarith only[F,d,f,L,O,S,C,P,G,E]
  ·obtain T|T|T:=T
   ·linarith only[F,N,H,L,O,C,V,P,T,G,K,l,E]
   ·linarith only[F,N,H,L,O,C,U,P,T,G,K,j,E]
   ·obtain b|b:=lt_or_ge ((r-e)/2) 0
    ·linarith only[b,S,K,j]
    ·obtain A|A:=A
     ·linarith only[F,b,f,L,O,S,C,A,G,E]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,S,A,K]
      ·linarith only[F,d,f,L,O,S,C,P,G,E]
 ·obtain V|V:=V
  ·linarith only[F,H,f,O,Q,C,V,P,G,K,m,l,E]
  ·linarith only[F,N,H,L,O,Q,C,V,P,G,K,l,E]
 ·obtain M|M|M|M:=M
  ·linarith only[F,N,H,L,O,C,U,P,M,G,K,j,E]
  ·linarith only[H,M,G]
  ·obtain W|W:=lt_or_ge ((r-e)/2) 0
   ·linarith only[W,S,K,j]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,N,H,L,O,Q,C,U,A,B,M,K,E]
     ·linarith only[F,N,H,L,O,Q,C,A,B,P,M,K,E]
    ·obtain A|A:=A
     ·linarith only[F,N,H,W,L,O,Q,S,C,U,A,B,M,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,H,O,Q,C,U,A,B,P,M,K,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,H,W,L,O,Q,S,C,U,A,B,M,E]
     ·linarith only[F,N,H,L,O,Q,C,A,B,P,M,K,E]
  ·obtain W|W:=lt_or_ge ((r-e)/2) 0
   ·linarith only[W,S,K,j]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,N,H,L,Q,C,U,A,B,M,G,K,E]
     ·linarith only[F,N,H,L,Q,C,A,B,P,M,G,K,E]
    ·obtain A|A:=A
     ·linarith only[F,N,H,W,L,Q,S,C,U,A,B,M,G,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,H,Q,C,U,A,B,P,M,G,K,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,H,W,L,Q,S,C,U,A,B,M,G,E]
     ·linarith only[F,N,H,L,Q,C,A,B,P,M,G,K,E]
private theorem Q75E249x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (S:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 obtain ⟨G,T,H,U,K,V,W,L,b,M,N,O,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,P,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have Q:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 linarith only[Q,F,A,G,N,O,B,H,P,K,L,M]
private theorem Q75E249x2 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (C:h=32) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 obtain ⟨K,s,U,t,E,W,u,T,p,m,F,y,N⟩:=n
 obtain ⟨f,V,L,O,A,z,Ua,Ub,Uc,Ud,Ue,q,P,B,G,Uf,Ug,M⟩:=o
 have hg:0<g:=by clear * - f C;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 ·obtain A|A|A:=A
  ·obtain j|j:=lt_or_ge ((r-e)/2) 0
   ·linarith only[j,N,E,W]
   ·obtain G|G:=G
    ·obtain B|B:=B
     ·linarith only[H,C,j,Q,K,F,N,O,A,B,G]
     ·linarith only[H,C,Q,K,F,O,A,P,B,G,E]
    ·obtain B|B:=B
     ·obtain l|l:=lt_or_ge ((r-e)/2) 1
      ·linarith only[l,N,G,E]
      ·linarith only[H,C,l,Q,K,F,N,O,A,U,B]
     ·linarith only[H,S,C,K,F,O,A,U,P,B,E,T]
  ·linarith only[C,A,M]
  ·linarith only[H,S,C,K,F,V,A,P,M,E,W,T]
 ·obtain b|b:=lt_or_ge ((r-e)/2) 0
  ·linarith only[b,N,E,W]
  ·obtain G|G:=G
   ·obtain L|L:=L
    ·obtain A|A|A:=A
     ·obtain B|B:=B
      ·linarith only[H,C,b,Q,K,F,N,O,A,B,G]
      ·linarith only[H,C,Q,K,F,O,A,P,B,G,E]
     ·linarith only[C,L,A]
     ·linarith only[H,S,C,K,F,L,A,P,G,E,W,T]
    ·linarith only[H,b,Q,K,F,N,L,O,G,M]
   ·obtain d|d:=lt_or_ge ((r-e)/2) 1
    ·linarith only[d,N,G,E]
    ·obtain L|L:=L
     ·obtain A|A|A:=A
      ·obtain B|B:=B
       ·linarith only[H,C,d,Q,K,F,N,V,O,A,B,E]
       ·linarith only[H,S,C,K,F,O,A,U,P,B,E,T]
      ·linarith only[C,L,A]
      ·linarith only[H,S,C,K,F,L,A,U,P,G,E,T]
     ·linarith only[H,d,Q,K,F,N,V,L,O,M,E]
 ·linarith only[H,S,C,F,f,V,U,q,P,M,E,T,p,m]
 ·linarith only[H,S,C,F,f,V,U,P,M,E,T,m]
private theorem Q75E249x3 (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (H:0≤fund) (W:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 obtain ⟨O,l,m,n,C,o,p,S,K,P,E,M,d⟩:=f
 obtain ⟨Q,q,s,T,t,A,u,y,z,Ua,L,F,U,V,N⟩:=j
 have hg:0<g:=by clear * - Q B;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,B,H,O,E,M,T,A,F,U,V,C,K]
 ·linarith only[G,B,H,O,E,Q,A,F,U,V,C,K,P]
 ·obtain N|N:=N
  ·obtain L|L|L|L:=L
   ·linarith only[G,W,B,H,E,M,T,A,L,F,N,C,S,K]
   ·linarith only[G,B,H,O,E,Q,L,F,U,V,C,K,P]
   ·linarith only[G,W,B,H,E,M,Q,L,F,N,C,S,K,P]
   ·obtain b|b:=lt_or_ge ((r-e)/2) 45
    ·linarith only[G,B,b,H,l,E,M,d,Q,A,F,C,S,K,P]
    ·linarith only[G,B,b,H,O,E,M,d,T,A,F,N,C,S,K]
  ·linarith only[G,B,H,O,E,M,Q,A,m,F,N,C,S,P]
 ·linarith only[G,W,B,O,E,M,T,A,F,U,V,C,K,P]
theorem Q75E249good (height:h=32):Q75E249.Good72 1423 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E249x0 base cur height pos floor
 ·exact Q75E249x1 base cur height pos floor
 ·exact Q75E249x2 base cur height pos floor
 ·exact Q75E249x3 base cur height pos floor

def Q75E290 : EdgeRate70 :=⟨1,8215,-8212,-4949,7502,-9999,3300,10001,2476,563⟩
private theorem Q75E290x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (H:h=64) (j:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 obtain ⟨L,o,T,p,E,b,l,d,q,F,O,U,P⟩:=m
 obtain ⟨C,V,Q,A,s,t,W,M,N,B⟩:=n
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain B|B|B:=B
 ·obtain Q|Q:=Q
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,E,b]
   ·obtain N|N|N:=N
    ·linarith only[G,H,j,O,C,Q,T,N,B,E,l,d,F]
    ·linarith only[G,S,H,L,O,C,V,T,N,B,E,b,F]
    ·obtain A|A:=A
     ·linarith only[G,K,j,L,O,P,C,V,Q,A,B,d,F]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,P,A,E]
      ·linarith only[G,f,j,L,O,P,C,Q,T,N,B,d,F]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,E,b]
   ·obtain N|N|N:=N
    ·linarith only[G,S,H,L,O,C,Q,T,N,B,E,d,F]
    ·linarith only[G,S,H,L,O,C,V,T,N,B,E,b,F]
    ·obtain A|A:=A
     ·linarith only[G,K,j,L,O,P,C,Q,A,B,b,d,F]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,P,A,E]
      ·linarith only[G,f,j,L,O,P,C,A,T,N,B,d,F]
 ·obtain Q|Q:=Q
  ·linarith only[G,H,j,O,U,C,Q,T,B,E,l,d,F]
  ·linarith only[G,S,H,L,O,U,C,Q,T,B,E,d,F]
 ·obtain M|M|M|M:=M
  ·linarith only[G,S,H,L,O,C,V,T,M,B,E,b,F]
  ·linarith only[H,M,B]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,E,b]
   ·obtain A|A:=A
    ·linarith only[G,S,H,K,L,O,U,P,C,V,A,M,E,F]
    ·linarith only[G,S,H,L,O,U,C,A,T,M,E,F]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,E,b]
   ·obtain A|A:=A
    ·obtain W|W|W|W:=W
     ·linarith only[G,S,H,L,U,C,V,A,W,M,B,E,F]
     ·linarith only[G,S,H,K,L,U,P,C,V,A,W,M,B,F]
     ·linarith only[G,S,H,U,C,V,A,W,T,M,B,E,F]
     ·linarith only[G,S,H,K,L,U,P,C,V,A,W,M,B,F]
    ·linarith only[G,S,H,L,U,C,A,T,M,B,E,F]
private theorem Q75E290x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,N,O,B,P,H,Q,K,L,M]
private theorem Q75E290x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=64) (N:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have L:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 ·obtain A|A|A:=A
  ·obtain V|V:=V
   ·obtain C|C:=C
    ·linarith only[L,B,N,P,F,G,S,A,K,O,C,U,E]
    ·linarith only[L,B,N,P,F,G,S,A,Q,K,V,C,E]
   ·linarith only[L,T,B,N,F,G,S,A,Q,K,O,V,E]
  ·linarith only[B,A,M]
  ·linarith only[L,T,B,P,F,G,A,Q,K,O,M,U,E]
 ·obtain C|C:=C
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,P,F,G,S,A,K,O,C,U,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,N,F,G,H,A,K,O,C,U,E]
   ·linarith only[L,B,N,P,F,G,H,S,K,C,M,U,E]
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,P,F,G,S,A,Q,K,O,C,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,P,F,G,H,A,Q,K,O,C,E]
   ·linarith only[L,B,N,P,F,G,H,S,K,C,M,j,E]
 ·linarith only[L,T,B,N,F,W,G,Q,K,O,M,E,l,b]
 ·linarith only[L,T,B,N,F,W,G,Q,K,O,M,E,b]
private theorem Q75E290x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (B:h=64) (L:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 obtain ⟨f,m,N,p,n,t,u,E,F,U,H,M,Q⟩:=q
 obtain ⟨O,P,W,S,y,C,z,Ua,Ub,Uc,A,G,b,d,Ud⟩:=s
 have hg:0<g:=by clear * - O B;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have K:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 ·linarith only[K,B,L,f,H,M,P,S,C,G,b,d,E,F]
 ·linarith only[K,B,L,f,H,O,P,C,G,b,d,E,F,U]
 ·obtain V|V:=lt_or_ge ((r-e)/2) 90
  ·obtain j|j:=lt_or_ge i 1
   ·linarith only[B,V,j,m,Q,O,C,G,n,E,F]
   ·obtain l|l:=lt_or_ge e 1
    ·linarith only[B,V,l,m,Q,O,C,N,G,E,F]
    ·obtain A|A|A|A:=A
     ·linarith only[K,T,B,V,L,H,M,Q,S,C,A,G,n,E,F]
     ·linarith only[K,B,j,l,L,H,O,A,G,b,d,E,F,U]
     ·linarith only[K,T,B,L,H,M,O,P,N,A,G,E,F,U]
     ·obtain o|o:=lt_or_ge ((r-e)/2) 89
      ·linarith only[B,o,m,Q,O,C,N,G,n,E,F]
      ·linarith only[K,B,j,l,o,L,H,M,Q,S,C,N,G,E,F]
  ·obtain A|A|A|A:=A
   ·linarith only[K,T,B,L,H,M,P,S,C,N,A,G,E,F]
   ·linarith only[K,V,L,f,H,Q,P,A,G,b,d,E,F,U]
   ·linarith only[K,T,B,L,H,M,O,P,N,A,G,E,F,U]
   ·obtain W|W:=W
    ·linarith only[K,T,B,L,H,M,P,W,S,C,N,G,E,F]
    ·linarith only[K,B,V,L,f,H,M,Q,P,W,S,A,p,E]
 ·linarith only[K,T,B,H,M,S,C,N,G,b,d,p,F,U]
theorem Q75E290good (height:h=64):Q75E290.Good72 141 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E290x0 base cur height pos floor
 ·exact Q75E290x1 base cur height pos floor
 ·exact Q75E290x2 base cur height pos floor
 ·exact Q75E290x3 base cur height pos floor

def Q75E850 : EdgeRate70 :=⟨1,8158,-8155,-4904,10002,-9900,3270,10001,2453,552⟩
private theorem Q75E850x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (L:h=128) (b:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 obtain ⟨M,n,Q,o,C,U,j,V,p,F,N,d,P⟩:=l
 obtain ⟨E,f,O,A,q,s,t,S,K,B⟩:=m
 have hg:¬0<g:=by clear * - E L;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*0+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*0+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain B|B|B:=B
 ·obtain O|O:=O
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,P,C,U]
   ·obtain K|K|K:=K
    ·linarith only[G,L,b,N,E,O,Q,K,B,C,j,V,F]
    ·linarith only[G,T,L,M,N,E,f,Q,K,B,C,U,F]
    ·obtain A|A:=A
     ·linarith only[G,H,b,M,N,P,E,f,O,A,B,V,F]
     ·obtain W|W:=lt_or_ge ((r-e)/2) 1
      ·linarith only[W,P,A,C]
      ·linarith only[G,W,b,M,N,P,E,O,Q,K,B,V,F]
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,P,C,U]
   ·obtain K|K|K:=K
    ·linarith only[G,T,L,M,N,E,O,Q,K,B,C,V,F]
    ·linarith only[G,T,L,M,N,E,f,Q,K,B,C,U,F]
    ·obtain A|A:=A
     ·linarith only[G,H,b,M,N,P,E,O,A,B,U,V,F]
     ·obtain W|W:=lt_or_ge ((r-e)/2) 1
      ·linarith only[W,P,A,C]
      ·linarith only[G,W,b,M,N,P,E,A,Q,K,B,V,F]
 ·obtain O|O:=O
  ·linarith only[G,L,b,N,d,E,O,Q,B,C,j,V,F]
  ·linarith only[G,T,L,M,N,d,E,O,Q,B,C,V,F]
 ·obtain S|S|S|S:=S
  ·linarith only[G,T,L,M,N,E,f,Q,S,B,C,U,F]
  ·linarith only[L,S,B]
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,P,C,U]
   ·obtain A|A:=A
    ·linarith only[G,T,L,H,M,N,d,P,E,f,A,S,C,F]
    ·linarith only[G,T,L,M,N,d,E,A,Q,S,C,F]
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,P,C,U]
   ·obtain A|A:=A
    ·linarith only[G,T,L,H,M,d,P,E,f,A,S,B,C,F]
    ·linarith only[G,T,L,M,d,E,A,Q,S,B,C,F]
private theorem Q75E850x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,N,O,B,P,H,Q,K,L,M]
private theorem Q75E850x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=128) (P:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,C,Ub,Uc,L⟩:=f
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have M:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain L|L|L|L:=L
 ·obtain A|A|A:=A
  ·obtain C|C:=C
   ·linarith only[M,B,P,N,G,H,Q,A,K,O,C,U,F]
   ·linarith only[M,B,P,N,G,H,Q,A,K,O,C,W,F]
  ·linarith only[B,A,L]
  ·linarith only[M,S,B,N,G,H,A,T,K,O,L,U,F]
 ·obtain C|C:=C
  ·obtain E|E:=E
   ·obtain A|A|A:=A
    ·linarith only[M,B,P,N,G,H,Q,A,K,O,C,U,F]
    ·linarith only[B,E,A]
    ·linarith only[M,S,B,N,G,H,E,A,K,O,C,U,F]
   ·linarith only[M,B,P,N,G,H,E,Q,K,C,L,U,F]
  ·obtain E|E:=E
   ·obtain A|A|A:=A
    ·linarith only[M,B,P,N,G,H,Q,A,T,K,O,C,F]
    ·linarith only[B,E,A]
    ·linarith only[M,S,B,N,G,H,E,A,T,K,O,C,F]
   ·linarith only[M,B,P,N,G,H,E,Q,K,C,L,W,F]
 ·linarith only[M,S,B,P,G,V,H,T,K,O,L,F,j,b]
 ·linarith only[M,S,B,N,G,V,H,T,K,O,L,F,b]
private theorem Q75E850x3 (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (B:h=128) (L:0≤fund) (b:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 obtain ⟨S,l,m,s,n,t,u,F,G,T,H,M,N⟩:=p
 obtain ⟨P,Q,y,U,z,A,Ua,Ub,Uc,Ud,C,E,d,j,f⟩:=q
 have hg:0<g:=by clear * - P B;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have K:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,B,L,S,H,M,Q,U,A,E,d,j,F,G]
 ·linarith only[K,B,L,S,H,P,Q,A,E,d,j,F,G,T]
 ·obtain W|W:=lt_or_ge ((r-e)/2) 180
  ·obtain V|V:=lt_or_ge e 1
   ·obtain O|O:=lt_or_ge i 1
    ·linarith only[B,W,V,O,l,N,P,A,E,F,G]
    ·obtain C|C|C|C:=C
     ·linarith only[K,b,B,W,V,L,H,M,N,U,A,C,E,F,G]
     ·linarith only[K,B,O,L,H,P,Q,C,E,d,j,F,G,T]
     ·linarith only[K,b,B,O,L,H,M,P,Q,C,E,F,G,T]
     ·obtain o|o:=lt_or_ge ((r-e)/2) 179
      ·linarith only[B,V,o,l,N,P,A,m,E,F,G]
      ·linarith only[K,B,V,O,o,L,H,M,N,Q,U,A,E,F,G]
   ·obtain O|O:=lt_or_ge ((r-e)/2) 179
    ·linarith only[B,O,l,N,P,A,m,E,n,F,G]
    ·obtain C|C|C|C:=C
     ·linarith only[K,b,B,W,L,H,M,N,U,A,C,E,n,F,G]
     ·linarith only[K,V,O,L,S,H,N,Q,C,E,d,F,G,T]
     ·linarith only[K,b,B,L,S,H,M,P,Q,C,E,F,G,T]
     ·obtain f|f:=f
      ·linarith only[K,B,V,O,L,S,H,M,N,U,A,E,f,F,G]
      ·linarith only[K,B,W,L,S,H,M,N,P,A,E,f,n,F,T]
  ·linarith only[K,B,W,L,S,H,M,N,Q,U,A,m,E,F,G]
 ·linarith only[K,b,B,S,H,M,Q,U,A,E,d,j,G,T]
theorem Q75E850good (height:h=128):Q75E850.Good72 138 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E850x0 base cur height pos floor
 ·exact Q75E850x1 base cur height pos floor
 ·exact Q75E850x2 base cur height pos floor
 ·exact Q75E850x3 base cur height pos floor

def Q75E887 : EdgeRate70 :=⟨1,821298,-821295,-492226,749856,-999999,328152,1,246115,55305⟩
private theorem Q75E887x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=128) (j:0≤fund) (P:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*0+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*0+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 ·obtain U|U:=U
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain S|S|S:=S
    ·linarith only[F,G,j,O,B,U,T,S,E,H,l,d,C]
    ·linarith only[F,P,G,L,O,B,W,T,S,E,H,b,C]
    ·obtain A|A:=A
     ·linarith only[F,N,j,L,O,Q,B,U,A,E,b,d,C]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,Q,A,H]
      ·linarith only[F,f,j,L,O,Q,B,U,T,S,E,d,C]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain S|S|S:=S
    ·linarith only[F,P,G,L,O,B,U,T,S,E,H,d,C]
    ·linarith only[F,P,G,L,O,B,W,T,S,E,H,b,C]
    ·obtain A|A:=A
     ·linarith only[F,N,j,L,O,Q,B,U,A,E,b,d,C]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,Q,A,H]
      ·linarith only[F,f,j,L,O,Q,B,A,T,S,E,d,C]
 ·obtain U|U:=U
  ·linarith only[F,G,j,O,V,B,U,T,E,H,l,d,C]
  ·linarith only[F,P,G,L,O,V,B,U,T,E,H,d,C]
 ·obtain M|M|M|M:=M
  ·linarith only[F,P,G,L,O,B,W,T,M,E,H,b,C]
  ·linarith only[G,M,E]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain A|A:=A
    ·obtain K|K|K|K:=K
     ·linarith only[F,P,G,L,O,V,B,W,A,K,M,H,C]
     ·linarith only[F,P,G,N,L,O,V,Q,B,W,A,K,M,C]
     ·linarith only[F,P,G,O,V,B,W,A,K,T,M,H,C]
     ·linarith only[F,P,G,N,L,O,V,Q,B,W,A,K,M,C]
    ·linarith only[F,P,G,L,O,V,B,A,T,M,H,C]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain A|A:=A
    ·obtain K|K|K|K:=K
     ·linarith only[F,P,G,L,V,B,W,A,K,M,E,H,C]
     ·linarith only[F,P,G,N,L,V,Q,B,W,A,K,M,E,C]
     ·linarith only[F,P,G,V,B,W,A,K,T,M,E,H,C]
     ·linarith only[F,P,G,N,L,V,Q,B,W,A,K,M,E,C]
    ·linarith only[F,P,G,L,V,B,A,T,M,E,H,C]
private theorem Q75E887x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 obtain ⟨G,U,H,V,K,W,L,M,b,N,O,P,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,O,P,B,H,Q,K,L,M,N]
private theorem Q75E887x2 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (B:h=128) (S:0≤fund) (W:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 obtain ⟨O,q,U,s,E,b,t,F,p,m,G,u,P⟩:=n
 obtain ⟨j,d,M,T,A,y,z,Ua,Ub,Uc,Ud,H,Q,C,K,Ue,Uf,N⟩:=o
 have hg:0<g:=by clear * - j B;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have L:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 obtain N|N|N|N:=N
 ·obtain A|A|A:=A
  ·obtain C|C:=C
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,E,b]
    ·obtain K|K:=K
     ·linarith only[L,B,V,S,O,G,P,T,A,H,Q,C,K,F]
     ·obtain l|l:=lt_or_ge ((r-e)/2) 1
      ·linarith only[l,P,K,E]
      ·linarith only[L,B,l,S,O,G,P,d,T,A,U,H,C,F]
   ·linarith only[L,W,B,O,G,T,A,U,H,Q,C,E,F]
  ·linarith only[B,A,N]
  ·linarith only[L,W,B,O,G,A,U,H,Q,N,E,b,F]
 ·obtain f|f:=lt_or_ge ((r-e)/2) 0
  ·linarith only[f,P,E,b]
  ·obtain K|K:=K
   ·obtain M|M:=M
    ·obtain A|A|A:=A
     ·obtain C|C:=C
      ·linarith only[L,B,f,S,O,G,P,T,A,H,Q,C,K,F]
      ·linarith only[L,B,S,G,T,A,U,H,Q,C,K,E,F]
     ·linarith only[B,M,A]
     ·linarith only[L,W,B,S,G,M,A,H,Q,K,E,b,F]
    ·linarith only[L,B,f,S,O,G,P,M,T,H,K,N,b,F]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 1
    ·linarith only[V,P,K,E]
    ·obtain M|M:=M
     ·obtain A|A|A:=A
      ·obtain C|C:=C
       ·linarith only[L,B,V,S,O,G,P,d,T,A,H,C,E,F]
       ·linarith only[L,W,B,O,G,T,A,U,H,Q,C,E,F]
      ·linarith only[B,M,A]
      ·linarith only[L,W,B,O,G,M,A,U,H,Q,K,E,F]
     ·linarith only[L,B,V,S,O,G,P,d,M,T,H,N,E,F]
 ·linarith only[L,W,B,S,G,j,U,H,Q,N,E,F,p,m]
 ·linarith only[L,W,B,G,j,d,U,H,Q,N,E,F,m]
private theorem Q75E887x3 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (B:h=128) (L:0≤fund) (U:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 obtain ⟨V,n,Q,o,E,p,q,F,M,W,G,N,S⟩:=l
 obtain ⟨T,s,O,P,t,A,u,y,z,Ua,Ub,C,b,d,H⟩:=m
 have hg:0<g:=by clear * - T B;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have K:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,U,B,L,G,N,P,A,C,b,d,E,F,M]
 ·linarith only[K,B,L,V,G,T,A,C,b,d,E,F,M,W]
 ·obtain f|f:=lt_or_ge ((r-e)/2) 179
  ·linarith only[B,f,n,S,T,A,Q,C,E,F,M]
  ·obtain H|H:=H
   ·obtain O|O:=O
    ·linarith only[K,U,B,L,G,N,O,P,A,C,H,E,F,M]
    ·linarith only[K,B,f,L,V,G,N,S,O,P,A,C,H,F,M]
   ·obtain j|j:=lt_or_ge ((r-e)/2) 180
    ·linarith only[K,B,j,L,G,N,S,T,A,Q,C,H,E,F,W]
    ·linarith only[K,B,j,L,V,G,N,S,P,A,Q,C,H,E,F]
 ·linarith only[K,U,B,G,N,P,A,Q,C,b,d,E,M,W]
theorem Q75E887good (height:h=128):Q75E887.Good72 13826 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E887x0 base cur height pos floor
 ·exact Q75E887x1 base cur height pos floor
 ·exact Q75E887x2 base cur height pos floor
 ·exact Q75E887x3 base cur height pos floor

def Q75E773 : EdgeRate70 :=⟨661,4342,-4999,-2971,6551,-9999,1981,10001,1487,331⟩
private theorem Q75E773x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (N:h=256) (n:0≤fund) (o:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 obtain ⟨K,p,S,q,L,d,j,V,s,E,P,Q,M⟩:=l
 obtain ⟨C,U,W,A,t,u,B,O,T,G⟩:=m
 have hg:¬0<g:=by clear * - C N;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*0+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*0+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 obtain G|G|G:=G
 ·obtain f|f:=lt_or_ge ((r-e)/2) 0
  ·linarith only[f,M,L,d]
  ·obtain T|T|T:=T
   ·obtain W|W:=W
    ·linarith only[F,N,P,C,W,S,T,G,L,j,V,E]
    ·linarith only[F,N,K,P,C,W,S,T,G,L,V,E]
   ·linarith only[F,N,K,P,C,U,S,T,G,L,d,E]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,K,P,C,A,B,T,G,L,V,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,B,L]
      ·linarith only[F,H,K,P,M,C,A,S,T,G,V,E]
    ·obtain A|A:=A
     ·linarith only[F,f,K,P,M,C,A,B,T,G,V,E]
     ·linarith only[A,B]
    ·linarith only[F,P,C,U,B,S,T,G,L,V,E]
    ·obtain A|A:=A
     ·linarith only[F,f,K,P,M,C,A,B,T,G,V,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,A,L]
      ·linarith only[F,H,K,P,M,C,B,S,T,G,V,E]
 ·obtain W|W:=W
  ·linarith only[F,N,P,Q,C,W,S,G,L,j,V,E]
  ·linarith only[F,N,K,P,Q,C,W,S,G,L,V,E]
 ·obtain O|O|O|O:=O
  ·linarith only[F,N,K,P,C,U,S,O,G,L,d,E]
  ·linarith only[N,O,G]
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,M,L,d]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,N,K,P,Q,C,U,A,B,O,L,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,B,L]
      ·linarith only[F,N,H,K,P,Q,M,C,A,B,S,O,E]
    ·obtain A|A:=A
     ·linarith only[F,N,b,K,P,Q,M,C,U,A,B,O,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,K,P,Q,C,U,A,B,O,L,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,b,K,P,Q,M,C,U,A,B,O,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,A,L]
      ·linarith only[F,N,H,K,P,Q,M,C,A,B,S,O,E]
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,M,L,d]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,N,K,Q,C,U,A,B,O,G,L,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,B,L]
      ·linarith only[F,N,H,K,Q,M,C,A,B,S,O,G,E]
    ·obtain A|A:=A
     ·linarith only[F,N,b,K,Q,M,C,U,A,B,O,G,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,K,Q,C,U,A,B,O,G,L,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,N,b,K,Q,M,C,U,A,B,O,G,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,M,A,L]
      ·linarith only[F,N,H,K,Q,M,C,A,B,S,O,G,E]
private theorem Q75E773x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,V,W,H,b,d,K,L,M,f⟩:=C
 obtain ⟨B,N,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have P:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 linarith only[P,A,F,L,M,B,N,G,O,H,K]
private theorem Q75E773x2 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase270 i v k r e w g a c x D h)
 (C:h=256) (f:0≤fund) (j:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,l,P,m,b,S,n,G,d,U,H,o,p⟩:=V
 obtain ⟨T,K,O,Q,A,q,s,t,u,y,z,L,N,Ua,B,Ub,Uc,E⟩:=W
 have hg:0<g:=by clear * - T C;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have M:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 ·obtain A|A|A:=A
  ·obtain B|B:=B
   ·linarith only[M,C,F,H,K,Q,A,L,N,B,S,G]
   ·linarith only[M,C,F,H,K,Q,A,P,L,N,B,G]
  ·linarith only[C,A,E]
  ·linarith only[M,C,F,H,K,A,P,L,N,E,S,G]
 ·obtain O|O:=O
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·linarith only[M,C,F,H,K,Q,A,L,N,B,S,G]
    ·linarith only[M,C,F,H,K,Q,A,P,L,N,B,G]
   ·linarith only[C,O,A]
   ·linarith only[M,C,F,H,K,O,A,P,L,N,S,G]
  ·obtain B|B:=B
   ·linarith only[M,C,F,H,K,O,Q,L,B,E,S,G]
   ·linarith only[M,C,F,H,K,O,Q,P,L,B,E,G]
 ·linarith only[M,C,F,H,T,K,P,L,N,E,G,d,U]
 ·linarith only[M,C,F,H,T,K,L,N,E,b,G,U]
private theorem Q75E773x3 (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase370 i v k r e w g a c x D h)
 (B:h=256) (W:0≤fund) (b:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 obtain ⟨C,d,V,f,j,l,m,L,E,M,F,N,n⟩:=T
 obtain ⟨O,G,o,S,p,A,q,s,t,u,y,H,P,Q,z⟩:=U
 have hg:0<g:=by clear * - O B;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have K:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,B,C,F,N,G,S,A,H,P,Q,L,E]
 ·linarith only[K,B,C,F,O,G,A,H,P,Q,L,E,M]
 ·linarith only[K,B,C,F,N,O,G,A,V,H,L,E,M]
 ·linarith only[K,B,C,F,N,G,S,A,H,P,Q,E,M]
theorem Q75E773good (height:h=256):Q75E773.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E773x0 base cur height pos floor
 ·exact Q75E773x1 base cur height pos floor
 ·exact Q75E773x2 base cur height pos floor
 ·exact Q75E773x3 base cur height pos floor

def Q75E924 : EdgeRate70 :=⟨1,8223,-8220,-4932,8339,-9999,3288,10001,2468,552⟩
private theorem Q75E924x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (L:h=256) (b:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 obtain ⟨M,n,Q,o,C,U,j,V,p,F,N,d,P⟩:=l
 obtain ⟨E,f,O,A,q,s,t,S,K,B⟩:=m
 have hg:¬0<g:=by clear * - E L;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*0+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*0+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain B|B|B:=B
 ·obtain O|O:=O
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,P,C,U]
   ·obtain K|K|K:=K
    ·linarith only[G,L,b,N,E,O,Q,K,B,C,j,V,F]
    ·linarith only[G,T,L,M,N,E,f,Q,K,B,C,U,F]
    ·obtain A|A:=A
     ·linarith only[G,H,b,M,N,P,E,f,O,A,B,V,F]
     ·obtain W|W:=lt_or_ge ((r-e)/2) 1
      ·linarith only[W,P,A,C]
      ·linarith only[G,W,b,M,N,P,E,O,Q,K,B,V,F]
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,P,C,U]
   ·obtain K|K|K:=K
    ·linarith only[G,T,L,M,N,E,O,Q,K,B,C,V,F]
    ·linarith only[G,T,L,M,N,E,f,Q,K,B,C,U,F]
    ·obtain A|A:=A
     ·linarith only[G,H,b,M,N,P,E,O,A,B,U,V,F]
     ·obtain W|W:=lt_or_ge ((r-e)/2) 1
      ·linarith only[W,P,A,C]
      ·linarith only[G,W,b,M,N,P,E,A,Q,K,B,V,F]
 ·obtain O|O:=O
  ·linarith only[G,L,b,N,d,E,O,Q,B,C,j,V,F]
  ·linarith only[G,T,L,M,N,d,E,O,Q,B,C,V,F]
 ·obtain S|S|S|S:=S
  ·linarith only[G,T,L,M,N,E,f,Q,S,B,C,U,F]
  ·linarith only[L,S,B]
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,P,C,U]
   ·obtain A|A:=A
    ·linarith only[G,T,L,H,M,N,d,P,E,f,A,S,C,F]
    ·linarith only[G,T,L,M,N,d,E,A,Q,S,C,F]
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,P,C,U]
   ·obtain A|A:=A
    ·linarith only[G,T,L,H,M,d,P,E,f,A,S,B,C,F]
    ·linarith only[G,T,L,M,d,E,A,Q,S,B,C,F]
private theorem Q75E924x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,N,O,B,P,H,Q,K,L,M]
private theorem Q75E924x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=256) (P:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,B,Ub,Uc,L⟩:=f
 have hg:0<g:=by clear * - V C;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have M:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain L|L|L|L:=L
 ·obtain A|A|A:=A
  ·obtain B|B:=B
   ·linarith only[M,C,P,N,G,H,Q,A,K,O,B,U,F]
   ·linarith only[M,C,P,N,G,H,Q,A,K,O,B,W,F]
  ·linarith only[C,A,L]
  ·linarith only[M,S,C,N,G,H,A,T,K,O,L,U,F]
 ·obtain B|B:=B
  ·obtain E|E:=E
   ·obtain A|A|A:=A
    ·linarith only[M,C,P,N,G,H,Q,A,K,O,B,U,F]
    ·linarith only[C,E,A]
    ·linarith only[M,S,C,P,G,H,E,A,K,O,B,U,F]
   ·linarith only[M,P,N,G,H,E,Q,K,B,L,U,F]
  ·obtain E|E:=E
   ·obtain A|A|A:=A
    ·linarith only[M,C,P,N,G,H,Q,A,T,K,O,B,F]
    ·linarith only[C,E,A]
    ·linarith only[M,S,C,N,G,H,E,A,T,K,O,B,F]
   ·linarith only[M,P,N,G,H,E,Q,K,B,L,W,F]
 ·linarith only[M,S,C,P,G,V,H,T,K,O,L,F,j,b]
 ·linarith only[M,S,C,N,G,V,H,T,K,O,L,F,b]
private theorem Q75E924x3 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (B:h=256) (H:0≤fund) (b:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 obtain ⟨K,f,T,d,j,l,m,L,C,M,E,N,n⟩:=V
 obtain ⟨O,P,o,U,p,A,q,s,t,u,y,F,Q,S,z⟩:=W
 have hg:0<g:=by clear * - O B;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,B,H,K,E,N,P,U,A,F,Q,S,L,C]
 ·linarith only[G,B,H,K,E,O,P,A,F,Q,S,L,C,M]
 ·linarith only[G,B,H,K,E,N,O,P,A,T,F,L,C,M]
 ·linarith only[G,b,B,E,N,U,A,T,F,Q,S,d,C,M]
theorem Q75E924good (height:h=256):Q75E924.Good72 138 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E924x0 base cur height pos floor
 ·exact Q75E924x1 base cur height pos floor
 ·exact Q75E924x2 base cur height pos floor
 ·exact Q75E924x3 base cur height pos floor

def Q75E961 : EdgeRate70 :=⟨1,821296,-821293,-492088,749795,-999999,328144,1,246109,54996⟩
private theorem Q75E961x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:256≤h) (j:0≤fund) (P:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*0+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*0+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 ·obtain U|U:=U
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain S|S|S:=S
    ·linarith only[F,G,j,O,B,U,T,S,E,H,l,d,C]
    ·linarith only[F,P,G,L,O,B,W,T,S,E,H,b,C]
    ·obtain A|A:=A
     ·linarith only[F,N,j,L,O,Q,B,U,A,E,b,d,C]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,Q,A,H]
      ·linarith only[F,f,j,L,O,Q,B,U,T,S,E,d,C]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain S|S|S:=S
    ·linarith only[F,P,G,L,O,B,U,T,S,E,H,d,C]
    ·linarith only[F,P,G,L,O,B,W,T,S,E,H,b,C]
    ·obtain A|A:=A
     ·linarith only[F,N,j,L,O,Q,B,U,A,E,b,d,C]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,Q,A,H]
      ·linarith only[F,f,j,L,O,Q,B,A,T,S,E,d,C]
 ·obtain U|U:=U
  ·linarith only[F,G,j,O,V,B,U,T,E,H,l,d,C]
  ·linarith only[F,P,G,L,O,V,B,U,T,E,H,d,C]
 ·obtain M|M|M|M:=M
  ·linarith only[F,P,G,L,O,B,W,T,M,E,H,b,C]
  ·linarith only[G,M,E]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain A|A:=A
    ·obtain K|K|K|K:=K
     ·linarith only[F,P,G,L,O,V,B,W,A,K,M,H,C]
     ·linarith only[F,P,G,N,L,O,V,Q,B,W,A,K,M,C]
     ·linarith only[F,P,G,O,V,B,W,A,K,T,M,H,C]
     ·linarith only[F,P,G,N,L,O,V,Q,B,W,A,K,M,C]
    ·linarith only[F,P,G,L,O,V,B,A,T,M,H,C]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain A|A:=A
    ·obtain K|K|K|K:=K
     ·linarith only[F,P,G,L,V,B,W,A,K,M,E,H,C]
     ·linarith only[F,P,G,N,L,V,Q,B,W,A,K,M,E,C]
     ·linarith only[F,P,G,V,B,W,A,K,T,M,E,H,C]
     ·linarith only[F,P,G,N,L,V,Q,B,W,A,K,M,E,C]
    ·linarith only[F,P,G,L,V,B,A,T,M,E,H,C]
private theorem Q75E961x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:256≤h) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 obtain ⟨G,U,H,V,K,W,L,M,b,N,O,P,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,O,P,B,H,Q,K,L,M,N]
private theorem Q75E961x2 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (B:256≤h) (O:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 obtain ⟨P,p,Q,q,E,b,s,F,o,l,G,t,S⟩:=m
 obtain ⟨f,j,H,U,A,u,y,z,Ua,Ub,Uc,K,N,W,C,Ud,Ue,M⟩:=n
 have hg:0<g:=by clear * - f B;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have L:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 ·obtain A|A|A:=A
  ·obtain W|W:=W
   ·obtain T|T:=lt_or_ge ((r-e)/2) 0
    ·linarith only[T,S,E,b]
    ·obtain C|C:=C
     ·linarith only[L,B,T,O,P,G,S,U,A,K,N,W,C,F]
     ·linarith only[L,B,O,P,G,U,A,Q,K,W,C,E,F]
   ·linarith only[L,V,B,P,G,U,A,Q,K,N,W,E,F]
  ·linarith only[B,A,M]
  ·linarith only[L,V,B,P,G,A,Q,K,N,M,E,b,F]
 ·obtain d|d:=lt_or_ge ((r-e)/2) 0
  ·linarith only[d,S,E,b]
  ·obtain C|C:=C
   ·obtain H|H:=H
    ·obtain A|A|A:=A
     ·linarith only[L,B,d,O,P,G,S,U,A,K,N,C,E,F]
     ·linarith only[B,H,A]
     ·linarith only[L,V,B,O,G,H,A,K,N,C,E,b,F]
    ·linarith only[L,B,d,O,P,G,S,H,U,K,C,M,b,F]
   ·obtain T|T:=lt_or_ge ((r-e)/2) 1
    ·linarith only[T,S,C,E]
    ·obtain H|H:=H
     ·obtain A|A|A:=A
      ·linarith only[L,B,T,O,P,G,S,U,A,Q,K,N,E,F]
      ·linarith only[B,H,A]
      ·linarith only[L,V,B,G,j,H,A,Q,K,N,C,E,F]
     ·linarith only[L,B,T,O,P,G,S,j,H,U,Q,K,M,F]
 ·linarith only[L,V,B,O,G,f,Q,K,N,M,E,F,o,l]
 ·linarith only[L,V,B,G,f,j,Q,K,N,M,E,F,l]
private theorem Q75E961x3 (Ui:EdgeCore70 i v k r e w g a c x D h) (Uj:EdgeCase370 i v k r e w g a c x D h)
 (T:256≤h) (H:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 obtain ⟨Q,W,S,Ul,C,Um,Un,O,E,K,F,L,N⟩:=Ui
 obtain ⟨M,Uk,Uo,j,Up,A,Uq,Ur,Us,Ut,U,B,b,d,P⟩:=Uj
 have hg:0<g:=by clear * - M T;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,V,T,H,F,L,j,A,B,b,d,C,O,E]
 ·linarith only[G,V,T,H,F,M,A,B,b,d,C,O,E,K]
 ·obtain f|f:=lt_or_ge ((r-e)/2) 358
  ·linarith only[T,f,W,N,M,A,S,B,C,O,E]
  ·obtain Uh|Uh:=lt_or_ge e 1
   ·linarith only[G,T,Uh,H,Q,F,L,M,Uk,A,B,O,E,K]
   ·obtain U|U|U|U:=U
    ·linarith only[G,V,T,H,F,L,j,A,S,U,B,C,O,E]
    ·linarith only[G,V,f,H,F,N,U,B,b,d,C,O,E,K]
    ·linarith only[G,V,T,H,F,L,M,S,U,B,C,O,E,K]
    ·obtain P|P:=P
     ·obtain l|l:=lt_or_ge k 666
      ·linarith only[G,f,l,H,W,F,L,N,M,S,B,C,O,E,K]
      ·obtain m|m:=lt_or_ge ((r-e)/2) 359
       ·linarith only[G,l,m,H,Q,F,L,N,M,A,B,P,C,E,K]
       ·obtain n|n:=lt_or_ge k 668
        ·linarith only[G,m,n,H,F,L,N,M,A,S,B,C,O,E,K]
        ·obtain o|o:=lt_or_ge ((r-e)/2) 360
         ·linarith only[G,n,o,H,Q,F,L,N,M,A,B,P,C,E,K]
         ·obtain p|p:=lt_or_ge k 670
          ·linarith only[G,p,o,H,F,L,N,M,A,B,P,C,O,E,K]
          ·obtain q|q:=lt_or_ge ((r-e)/2) 361
           ·linarith only[G,p,q,H,Q,F,L,N,M,A,B,P,C,E,K]
           ·obtain s|s:=lt_or_ge k 672
            ·linarith only[G,q,s,H,F,L,N,M,A,B,P,C,O,E,K]
            ·obtain t|t:=lt_or_ge ((r-e)/2) 362
             ·linarith only[G,s,t,H,Q,F,L,N,M,A,B,P,C,E,K]
             ·obtain u|u:=lt_or_ge k 674
              ·linarith only[G,t,u,H,F,L,N,M,A,B,P,C,O,E,K]
              ·obtain y|y:=lt_or_ge ((r-e)/2) 363
               ·linarith only[G,u,y,H,Q,F,L,N,M,A,B,P,C,E,K]
               ·obtain z|z:=lt_or_ge k 676
                ·linarith only[G,y,z,H,F,L,N,M,A,B,P,C,O,E,K]
                ·obtain Ua|Ua:=lt_or_ge ((r-e)/2) 364
                 ·linarith only[G,z,Ua,H,Q,F,L,N,M,A,B,P,C,E,K]
                 ·obtain Ub|Ub:=lt_or_ge k 677
                  ·linarith only[G,Ua,Ub,H,W,F,L,N,M,S,B,C,O,E,K]
                  ·obtain Uc|Uc:=lt_or_ge ((r-e)/2) 365
                   ·linarith only[G,Ub,Uc,H,Q,F,L,N,M,A,B,P,C,E,K]
                   ·obtain Ud|Ud:=lt_or_ge k 679
                    ·linarith only[G,Uc,Ud,H,W,F,L,N,M,S,B,C,O,E,K]
                    ·obtain Ue|Ue:=lt_or_ge ((r-e)/2) 366
                     ·linarith only[G,Ud,Ue,H,Q,F,L,N,M,A,B,P,C,E,K]
                     ·obtain Uf|Uf:=lt_or_ge k 681
                      ·linarith only[G,Ue,Uf,H,F,L,N,M,A,S,B,C,O,E,K]
                      ·obtain Ug|Ug:=lt_or_ge ((r-e)/2) 367
                       ·linarith only[G,Uf,Ug,H,Q,F,L,N,M,A,B,P,C,E,K]
                       ·linarith only[G,Ug,H,Q,F,L,N,M,A,B,P,C,O,E,K]
     ·linarith only[G,T,H,Q,F,L,M,A,S,B,P,C,O,K]
 ·linarith only[G,V,T,F,L,j,A,S,B,b,d,C,E,K]
theorem Q75E961good (height:256≤h):Q75E961.Good72 13749 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E961x0 base cur height pos floor
 ·exact Q75E961x1 base cur height pos floor
 ·exact Q75E961x2 base cur height pos floor
 ·exact Q75E961x3 base cur height pos floor
def Q75F105 : EdgeRate70 :=⟨657,4349,-4999,-2919,658,-9999,1947,1,1461,329⟩
private theorem Q75F105x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (M:h=32) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund):0≤Q75F105.value i v k r e g c x D+0*fund:=by
 obtain ⟨N,n,Q,q,L,f,j,U,s,E,P,S,K⟩:=l
 obtain ⟨C,V,W,A,t,u,B,O,T,G⟩:=m
 have hg:¬0<g:=by clear * - C M;omega
 suffices ans:0≤(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*0+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*0+(1461)*c+(329)*x≤0:=by clear * - hn;omega
 obtain G|G|G:=G
 ·obtain d|d:=lt_or_ge ((r-e)/2) 0
  ·linarith only[d,K,L,f]
  ·obtain T|T|T:=T
   ·obtain W|W:=W
    ·linarith only[F,M,P,C,W,Q,T,G,L,j,U,E]
    ·linarith only[F,M,N,P,C,W,Q,T,G,L,U,E]
   ·linarith only[F,M,d,N,P,K,C,V,Q,T,G,L,E]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,N,P,C,A,B,T,G,L,U,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,K,B,L]
      ·linarith only[F,H,N,P,K,C,A,Q,T,G,U,E]
    ·obtain A|A:=A
     ·linarith only[F,d,N,P,K,C,A,B,T,G,U,E]
     ·linarith only[A,B]
    ·linarith only[F,n,P,C,B,Q,T,G,L,U,E]
    ·obtain A|A:=A
     ·linarith only[F,d,N,P,K,C,A,B,T,G,U,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,K,A,L]
      ·linarith only[F,H,N,P,K,C,B,Q,T,G,U,E]
 ·obtain W|W:=W
  ·linarith only[F,M,P,S,C,W,Q,G,L,j,U,E]
  ·linarith only[F,M,N,P,S,C,W,Q,G,L,U,E]
 ·obtain O|O|O|O:=O
  ·linarith only[F,M,N,P,C,V,Q,O,G,L,f,E]
  ·linarith only[M,O,G]
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,K,L,f]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,M,N,P,S,C,V,A,B,O,L,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,K,B,L]
      ·linarith only[F,M,H,N,P,S,K,C,A,B,Q,O,E]
    ·obtain A|A:=A
     ·linarith only[F,M,b,N,P,S,K,C,V,A,B,O,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,M,P,S,C,V,A,B,Q,O,L,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,M,b,N,P,S,K,C,V,A,B,O,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,K,A,L]
      ·linarith only[F,M,H,N,P,S,K,C,A,B,Q,O,E]
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,K,L,f]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,M,N,S,C,V,A,B,O,G,L,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,K,B,L]
      ·linarith only[F,M,H,N,S,K,C,A,B,Q,O,G,E]
    ·obtain A|A:=A
     ·linarith only[F,M,b,N,S,K,C,V,A,B,O,G,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,M,S,C,V,A,B,Q,O,G,L,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,M,b,N,S,K,C,V,A,B,O,G,E]
     ·obtain H|H:=lt_or_ge ((r-e)/2) 1
      ·linarith only[H,K,A,L]
      ·linarith only[F,M,H,N,S,K,C,A,B,Q,O,G,E]
private theorem Q75F105x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F105.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have P:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x≤0:=by clear * - hn;omega
 linarith only[P,A,F,M,N,B,G,O,H,K,L]
private theorem Q75F105x2 (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (u:0≤fund) (y:8*k-4*w-34-31*i≤fund):0≤Q75F105.value i v k r e g c x D+0*fund:=by
 obtain ⟨V,s,N,z,C,j,Ua,L,t,o,G,Ub,P⟩:=p
 obtain ⟨l,d,E,O,A,Uc,Ud,Ue,Uf,Ug,Uh,M,T,K,F,Ui,Uj,Q⟩:=q
 have hg:0<g:=by clear * - l B;omega
 suffices ans:0≤(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x≤0:=by clear * - hn;omega
 obtain Q|Q|Q|Q:=Q
 ·obtain A|A|A:=A
  ·obtain K|K:=K
   ·obtain m|m:=lt_or_ge ((r-e)/2) 0
    ·linarith only[m,P,C,j]
    ·obtain F|F:=F
     ·linarith only[H,B,m,V,G,P,O,A,M,K,F,C,L]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,P,F,C]
      ·linarith only[H,B,S,V,G,P,O,A,N,M,K,C,L]
   ·linarith only[H,B,G,d,O,A,N,M,T,K,C,L]
  ·linarith only[B,A,Q]
  ·linarith only[H,B,V,G,A,N,M,T,Q,C,j,L]
 ·obtain W|W:=lt_or_ge ((r-e)/2) 0
  ·linarith only[W,P,C,j]
  ·obtain U|U:=lt_or_ge k 1
   ·obtain E|E:=E
    ·obtain A|A|A:=A
     ·obtain K|K:=K
      ·obtain F|F:=F
       ·linarith only[H,B,W,U,G,P,O,A,M,K,F,C,L]
       ·linarith only[H,B,U,G,O,A,N,M,K,F,C,L]
      ·linarith only[H,B,U,G,O,A,N,M,T,K,C,L]
     ·linarith only[B,E,A]
     ·linarith only[H,B,U,G,E,A,N,M,T,C,j,L]
    ·obtain F|F:=F
     ·obtain S|S:=lt_or_ge i 1
      ·linarith only[H,B,W,U,S,G,P,E,O,M,F,Q,L]
      ·obtain b|b:=lt_or_ge e 1
       ·linarith only[H,B,S,b,G,E,O,M,F,Q,j,L]
       ·obtain n|n:=lt_or_ge k 0
        ·linarith only[W,b,n,s,P,N,M,L]
        ·linarith only[H,B,W,S,n,G,P,E,O,F,Q,C]
     ·linarith only[H,B,U,G,E,O,N,M,F,Q,C,L]
   ·obtain F|F:=F
    ·obtain E|E:=E
     ·obtain A|A|A:=A
      ·obtain K|K:=K
       ·linarith only[H,B,W,U,V,G,P,O,A,K,F,C]
       ·linarith only[H,B,G,O,A,N,M,T,K,F,C,L]
      ·linarith only[B,E,A]
      ·linarith only[H,B,U,G,E,A,N,T,F,C,j]
     ·linarith only[H,B,W,U,V,G,P,E,O,F,Q,C]
    ·obtain f|f:=lt_or_ge ((r-e)/2) 1
     ·linarith only[f,P,F,C]
     ·obtain S|S:=lt_or_ge v 1
      ·obtain E|E:=E
       ·obtain A|A|A:=A
        ·linarith only[H,B,U,f,S,G,P,O,A,N,T,C]
        ·linarith only[B,E,A]
        ·linarith only[H,B,U,S,G,E,A,N,T,F,C]
       ·linarith only[H,B,f,S,V,G,P,E,O,M,Q,C,L]
      ·obtain b|b:=lt_or_ge k 3
       ·linarith only[f,S,b,P,d,N,M,L]
       ·obtain E|E:=E
        ·obtain A|A|A:=A
         ·obtain K|K:=K
          ·linarith only[H,B,f,b,V,G,P,d,O,A,K,C]
          ·linarith only[H,B,G,d,O,A,N,M,T,K,C,L]
         ·linarith only[B,E,A]
         ·linarith only[H,B,G,d,E,A,N,M,T,F,C,L]
        ·linarith only[H,B,f,b,V,G,P,E,O,N,Q,C]
 ·linarith only[H,B,G,l,d,N,M,T,Q,C,L,t,o]
 ·linarith only[H,B,G,l,d,N,M,T,Q,C,L,o]
private theorem Q75F105x3 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (b:0≤fund) (d:8*k-4*w-34-31*i≤fund):0≤Q75F105.value i v k r e g c x D+0*fund:=by
 obtain ⟨S,f,C,j,E,l,m,L,M,N,F,O,n⟩:=V
 obtain ⟨P,T,o,U,p,A,q,s,t,u,y,G,Q,z,H⟩:=W
 have hg:0<g:=by clear * - P B;omega
 suffices ans:0≤(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have K:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,B,F,O,T,U,A,C,G,Q,E,L,M]
 ·linarith only[K,B,F,P,T,A,C,G,Q,E,L,M,N]
 ·obtain H|H:=H
  ·linarith only[K,B,F,O,P,A,C,G,H,E,L,M,N]
  ·linarith only[K,B,S,F,O,P,A,C,G,H,E,L,N]
 ·linarith only[K,B,S,F,O,U,A,C,G,Q,E,M,N]
theorem Q75F105good (height:h=32):Q75F105.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F105x0 base cur height pos floor
 ·exact Q75F105x1 base cur height pos floor
 ·exact Q75F105x2 base cur height pos floor
 ·exact Q75F105x3 base cur height pos floor

def Q75F183 : EdgeRate70 :=⟨1320,8686,-9999,-5906,1321,-9999,3938,1,2954,661⟩
private theorem Q75F183x0 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (H:h=64) (n:0≤fund) (o:8*k-4*w-34-31*i≤fund):0≤Q75F183.value i v k r e g c x D+0*fund:=by
 obtain ⟨M,m,O,p,K,b,f,U,q,E,N,P,V⟩:=j
 obtain ⟨C,S,T,A,s,t,B,L,Q,G⟩:=l
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0≤(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*0+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*0+(2954)*c+(661)*x≤0:=by clear * - hn;omega
 obtain G|G|G:=G
 ·obtain d|d:=lt_or_ge ((r-e)/2) 0
  ·linarith only[d,V,K,b]
  ·obtain Q|Q|Q:=Q
   ·obtain T|T:=T
    ·linarith only[F,H,N,C,T,O,Q,G,K,f,U,E]
    ·linarith only[F,H,M,N,C,T,O,Q,G,K,U,E]
   ·linarith only[F,H,M,N,C,S,O,Q,G,K,b,E]
   ·obtain B|B|B|B:=B
    ·linarith only[F,M,N,C,B,O,Q,G,K,U,E]
    ·obtain A|A:=A
     ·linarith only[F,d,M,N,V,C,A,B,Q,G,U,E]
     ·linarith only[A,B]
    ·linarith only[F,m,N,C,B,O,Q,G,K,U,E]
    ·obtain A|A:=A
     ·linarith only[F,d,M,N,V,C,A,B,Q,G,U,E]
     ·linarith only[F,M,N,C,A,O,Q,G,K,U,E]
 ·obtain T|T:=T
  ·linarith only[F,H,N,P,C,T,O,G,K,f,U,E]
  ·linarith only[F,H,M,N,P,C,T,O,G,K,U,E]
 ·obtain L|L|L|L:=L
  ·linarith only[F,H,M,N,C,S,O,L,G,K,b,E]
  ·linarith only[H,L,G]
  ·obtain W|W:=lt_or_ge ((r-e)/2) 0
   ·linarith only[W,V,K,b]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,H,M,N,P,C,S,A,B,L,K,E]
     ·linarith only[F,H,M,N,P,C,A,B,O,L,K,E]
    ·obtain A|A:=A
     ·linarith only[F,H,W,M,N,P,V,C,S,A,B,L,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,N,P,C,S,A,B,O,L,K,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,W,M,N,P,V,C,S,A,B,L,E]
     ·linarith only[F,H,M,N,P,C,A,B,O,L,K,E]
  ·obtain W|W:=lt_or_ge ((r-e)/2) 0
   ·linarith only[W,V,K,b]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,H,M,P,C,S,A,B,L,G,K,E]
     ·linarith only[F,H,M,P,C,A,B,O,L,G,K,E]
    ·obtain A|A:=A
     ·linarith only[F,H,W,M,P,V,C,S,A,B,L,G,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,P,C,S,A,B,O,L,G,K,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,W,M,P,V,C,S,A,B,L,G,E]
     ·linarith only[F,H,M,P,C,A,B,O,L,G,K,E]
private theorem Q75F183x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F183.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have P:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x≤0:=by clear * - hn;omega
 linarith only[P,A,F,M,N,B,G,O,H,K,L]
private theorem Q75F183x2 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase270 i v k r e w g a c x D h)
 (C:h=64) (t:0≤fund) (u:8*k-4*w-34-31*i≤fund):0≤Q75F183.value i v k r e g c x D+0*fund:=by
 obtain ⟨T,b,P,y,E,W,z,H,q,n,F,Ua,Q⟩:=o
 obtain ⟨f,s,M,N,A,Ub,Uc,Ud,Ue,Uf,Ug,K,U,L,B,Uh,Ui,O⟩:=p
 have hg:0<g:=by clear * - f C;omega
 suffices ans:0≤(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x≤0:=by clear * - hn;omega
 obtain O|O|O|O:=O
 ·obtain A|A|A:=A
  ·obtain L|L:=L
   ·obtain j|j:=lt_or_ge ((r-e)/2) 0
    ·linarith only[j,Q,E,W]
    ·obtain B|B:=B
     ·linarith only[G,C,j,T,F,Q,N,A,K,L,B,E,H]
     ·linarith only[G,C,T,F,N,A,P,K,L,B,E,H]
   ·linarith only[G,C,b,F,N,A,P,K,U,L,E,H]
  ·linarith only[C,A,O]
  ·linarith only[G,C,T,F,A,P,K,U,O,E,W,H]
 ·obtain V|V:=lt_or_ge ((r-e)/2) 0
  ·linarith only[V,Q,E,W]
  ·obtain S|S:=lt_or_ge k 1
   ·obtain M|M:=M
    ·obtain A|A|A:=A
     ·obtain L|L:=L
      ·obtain B|B:=B
       ·linarith only[G,C,V,S,F,Q,N,A,K,L,B,E,H]
       ·linarith only[G,C,S,F,N,A,P,K,L,B,E,H]
      ·linarith only[G,C,b,F,N,A,P,K,U,L,E,H]
     ·linarith only[C,M,A]
     ·linarith only[G,C,S,F,M,A,P,K,U,E,W,H]
    ·obtain B|B:=B
     ·obtain d|d:=lt_or_ge i 1
      ·linarith only[G,C,V,S,d,F,Q,M,N,K,B,O,H]
      ·obtain l|l:=lt_or_ge e 1
       ·linarith only[G,C,d,l,F,M,N,K,B,O,W,H]
       ·obtain m|m:=lt_or_ge k 0
        ·linarith only[V,l,m,b,Q,P,K,H]
        ·linarith only[G,C,V,d,m,F,Q,M,N,B,O,E]
     ·linarith only[G,C,S,F,M,N,P,K,B,O,E,H]
   ·obtain M|M:=M
    ·obtain A|A|A:=A
     ·obtain L|L:=L
      ·obtain B|B:=B
       ·linarith only[G,C,V,S,T,F,Q,N,A,L,B,E]
       ·linarith only[G,C,T,F,s,N,A,K,L,B,E,H]
      ·linarith only[G,C,S,F,N,A,P,K,U,L,E,H]
     ·linarith only[C,M,A]
     ·linarith only[G,C,T,F,M,A,P,K,U,E,W,H]
    ·obtain B|B:=B
     ·linarith only[G,C,V,S,T,F,Q,M,N,B,O,E]
     ·linarith only[G,C,T,F,M,N,P,K,B,O,E,H]
 ·linarith only[G,C,b,F,f,P,K,U,O,E,H,q,n]
 ·linarith only[G,C,b,F,f,P,K,U,O,E,H,n]
private theorem Q75F183x3 (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (E:h=64) (l:0≤fund) (m:8*k-4*w-34-31*i≤fund):0≤Q75F183.value i v k r e g c x D+0*fund:=by
 obtain ⟨n,O,F,o,B,p,q,G,H,P,K,N,W⟩:=f
 obtain ⟨Q,s,S,T,t,A,u,y,z,Ua,L,C,b,d,U⟩:=j
 have hg:0<g:=by clear * - Q E;omega
 suffices ans:0≤(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have M:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[M,E,K,N,T,A,F,C,b,d,B,G,H]
 ·linarith only[M,E,K,Q,A,F,C,b,d,B,G,H,P]
 ·obtain V|V:=lt_or_ge ((r-e)/2) 89
  ·linarith only[E,V,O,W,Q,A,F,C,B,G,H]
  ·obtain L|L|L|L:=L
   ·linarith only[M,E,O,K,N,T,A,F,L,C,B,G,H]
   ·linarith only[M,V,K,W,F,L,C,b,d,B,G,H,P]
   ·linarith only[M,E,O,K,N,Q,F,L,C,B,G,H,P]
   ·obtain U|U:=U
    ·obtain S|S:=S
     ·linarith only[M,E,O,K,N,S,T,A,F,C,B,G,H]
     ·linarith only[M,E,V,K,N,W,S,T,L,C,U,B,G,H]
    ·linarith only[M,V,O,K,N,W,Q,A,F,C,U,B,G,P]
 ·linarith only[M,E,K,N,T,A,F,C,b,d,B,H,P]
theorem Q75F183good (height:h=64):Q75F183.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F183x0 base cur height pos floor
 ·exact Q75F183x1 base cur height pos floor
 ·exact Q75F183x2 base cur height pos floor
 ·exact Q75F183x3 base cur height pos floor

def Q75F1057 : EdgeRate70 :=⟨712,4531,-5237,-3066,713,-9999,2045,712,1535,357⟩
private theorem Q75F1057x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (H:h=8) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund):0≤Q75F1057.value i v k r e g c x D+0*fund:=by
 obtain ⟨L,n,S,q,K,f,j,V,s,E,M,T,N⟩:=l
 obtain ⟨C,U,W,A,t,u,B,P,Q,G⟩:=m
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0≤(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*0+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*0+(1535)*c+(357)*x≤0:=by clear * - hn;omega
 obtain G|G|G:=G
 ·obtain d|d:=lt_or_ge ((r-e)/2) 0
  ·linarith only[d,N,K,f]
  ·obtain Q|Q|Q:=Q
   ·obtain W|W:=W
    ·linarith only[F,H,M,C,W,S,Q,G,K,j,V,E]
    ·linarith only[F,H,L,M,C,W,S,Q,G,K,V,E]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,H,L,M,C,U,A,B,Q,G,K,E]
     ·linarith only[F,H,L,M,C,A,B,S,Q,G,K,E]
    ·obtain A|A:=A
     ·linarith only[F,H,d,L,M,N,C,U,A,B,Q,G,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,M,C,U,A,B,S,Q,G,K,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,d,L,M,N,C,U,A,B,Q,G,E]
     ·linarith only[F,H,L,M,C,A,B,S,Q,G,K,E]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,L,M,C,A,B,Q,G,K,V,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,B,K]
      ·linarith only[F,O,L,M,N,C,A,S,Q,G,V,E]
    ·obtain A|A:=A
     ·linarith only[F,d,L,M,N,C,A,B,Q,G,V,E]
     ·linarith only[A,B]
    ·linarith only[F,n,M,C,B,S,Q,G,K,V,E]
    ·obtain A|A:=A
     ·linarith only[F,d,L,M,N,C,A,B,Q,G,V,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,A,K]
      ·linarith only[F,O,L,M,N,C,B,S,Q,G,V,E]
 ·obtain W|W:=W
  ·linarith only[F,H,M,T,C,W,S,G,K,j,V,E]
  ·linarith only[F,H,L,M,T,C,W,S,G,K,V,E]
 ·obtain P|P|P|P:=P
  ·obtain A|A:=A
   ·linarith only[F,H,L,M,C,U,A,P,G,K,f,E]
   ·linarith only[F,H,L,M,C,A,S,P,G,K,E]
  ·linarith only[H,P,G]
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,N,K,f]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,H,L,M,T,C,U,A,B,P,K,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,B,K]
      ·linarith only[F,H,O,L,M,T,N,C,A,B,S,P,E]
    ·obtain A|A:=A
     ·linarith only[F,H,b,L,M,T,N,C,U,A,B,P,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,M,T,C,U,A,B,S,P,K,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,b,L,M,T,N,C,U,A,B,P,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,A,K]
      ·linarith only[F,H,O,L,M,T,N,C,A,B,S,P,E]
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,N,K,f]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,H,L,T,C,U,A,B,P,G,K,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,B,K]
      ·linarith only[F,H,O,L,T,N,C,A,B,S,P,G,E]
    ·obtain A|A:=A
     ·linarith only[F,H,b,L,T,N,C,U,A,B,P,G,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,T,C,U,A,B,S,P,G,K,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,b,L,T,N,C,U,A,B,P,G,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,A,K]
      ·linarith only[F,H,O,L,T,N,C,A,B,S,P,G,E]
private theorem Q75F1057x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=8) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F1057.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have P:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x≤0:=by clear * - hn;omega
 linarith only[P,A,F,M,N,B,G,O,H,K,L]
private theorem Q75F1057x2 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (B:h=8) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund):0≤Q75F1057.value i v k r e g c x D+0*fund:=by
 obtain ⟨b,q,M,s,L,V,t,E,n,d,F,u,N⟩:=l
 obtain ⟨f,W,O,S,A,y,z,Ua,Ub,Uc,Ud,G,P,C,K,Ue,Uf,Q⟩:=m
 have hg:0<g:=by clear * - f B;omega
 suffices ans:0≤(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x≤0:=by clear * - hn;omega
 obtain Q|Q|Q|Q:=Q
 ·obtain A|A|A:=A
  ·obtain C|C:=C
   ·obtain T|T:=lt_or_ge ((r-e)/2) 0
    ·linarith only[T,N,L,V]
    ·obtain K|K:=K
     ·linarith only[H,B,T,F,N,S,A,G,P,C,K,V,E]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,N,K,L]
      ·linarith only[H,B,j,b,F,N,W,S,A,M,G,C,E]
   ·linarith only[H,B,F,W,S,A,M,G,P,C,L,E]
  ·linarith only[B,A,Q]
  ·linarith only[H,B,b,F,A,M,G,P,Q,L,V,E]
 ·obtain U|U:=lt_or_ge ((r-e)/2) 0
  ·linarith only[U,N,L,V]
  ·obtain K|K:=K
   ·obtain O|O:=O
    ·obtain A|A|A:=A
     ·obtain C|C:=C
      ·linarith only[H,B,U,F,N,S,A,G,P,C,K,V,E]
      ·linarith only[H,B,F,S,A,M,G,P,C,K,L,E]
     ·linarith only[B,O,A]
     ·linarith only[H,B,F,O,A,M,G,P,K,L,V,E]
    ·linarith only[H,B,U,b,F,N,O,S,G,K,Q,V,E]
   ·obtain T|T:=lt_or_ge ((r-e)/2) 1
    ·linarith only[T,N,K,L]
    ·obtain O|O:=O
     ·obtain A|A|A:=A
      ·obtain C|C:=C
       ·linarith only[H,B,T,b,F,N,W,S,A,M,G,C,E]
       ·linarith only[H,B,F,W,S,A,M,G,P,C,L,E]
      ·linarith only[B,O,A]
      ·linarith only[H,B,F,W,O,A,M,G,P,K,L,E]
     ·linarith only[H,B,T,b,F,N,W,O,S,M,G,Q,E]
 ·linarith only[H,B,F,f,W,M,G,P,Q,L,E,n,d]
 ·obtain U|U:=lt_or_ge ((r-e)/2) 8
  ·linarith only[H,B,U,F,N,f,M,G,P,Q,L,E,d]
  ·linarith only[H,B,U,b,F,N,S,M,G,P,L,E,d]
private theorem Q75F1057x3 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (B:h=8) (q:0≤fund) (s:8*k-4*w-34-31*i≤fund):0≤Q75F1057.value i v k r e g c x D+0*fund:=by
 obtain ⟨b,m,F,p,M,t,u,K,N,U,G,O,Q⟩:=n
 obtain ⟨W,d,L,P,y,C,z,Ua,Ub,Uc,A,E,f,Ud,S⟩:=o
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x≤0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 ·linarith only[H,B,G,O,d,P,C,F,E,f,M,K,N]
 ·linarith only[H,B,G,W,d,C,F,E,f,M,K,N,U]
 ·obtain V|V:=lt_or_ge ((r-e)/2) 11
  ·linarith only[B,V,m,Q,W,C,F,E,M,K,N]
  ·obtain T|T:=lt_or_ge i 1
   ·obtain A|A|A|A:=A
    ·linarith only[H,B,b,G,O,P,C,F,A,E,M,K,N]
    ·linarith only[H,V,G,Q,d,F,A,E,f,M,K,N,U]
    ·linarith only[H,B,b,G,O,W,F,A,E,M,K,N,U]
    ·obtain S|S:=S
     ·obtain L|L:=L
      ·linarith only[H,B,G,O,L,P,C,F,E,S,M,K,N]
      ·linarith only[H,B,V,T,G,O,Q,L,P,A,E,S,K,N]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 12
      ·linarith only[H,B,T,j,G,O,Q,W,C,E,S,M,K,U]
      ·obtain L|L:=L
       ·linarith only[H,B,b,G,O,L,P,C,F,E,S,M,K]
       ·linarith only[H,B,j,b,G,O,Q,d,L,P,F,A,E,S]
   ·obtain A|A|A|A:=A
    ·linarith only[H,B,T,G,O,P,C,F,A,E,M,K,N]
    ·linarith only[H,B,V,T,G,Q,C,F,A,E,M,K,N,U]
    ·linarith only[H,B,T,G,O,W,F,A,E,M,K,N,U]
    ·obtain l|l:=lt_or_ge k 20
     ·linarith only[B,V,l,m,Q,F,A,p,K]
     ·obtain L|L:=L
      ·linarith only[H,B,T,G,O,L,P,C,F,E,M,K,N]
      ·linarith only[H,B,V,T,l,G,O,Q,L,P,C,F,E,N]
 ·linarith only[H,B,b,G,O,P,C,F,E,f,M,N,U]
theorem Q75F1057good (height:h=8):Q75F1057.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F1057x0 base cur height pos floor
 ·exact Q75F1057x1 base cur height pos floor
 ·exact Q75F1057x2 base cur height pos floor
 ·exact Q75F1057x3 base cur height pos floor

def Q75F1095 : EdgeRate70 :=⟨700,4482,-5174,-3011,701,-9999,2008,1,1507,350⟩
private theorem Q75F1095x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (H:h=8) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund):0≤Q75F1095.value i v k r e g c x D+0*fund:=by
 obtain ⟨L,n,S,q,K,f,j,V,s,E,M,T,N⟩:=l
 obtain ⟨C,U,W,A,t,u,B,P,Q,G⟩:=m
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0≤(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*0+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*0+(1507)*c+(350)*x≤0:=by clear * - hn;omega
 obtain G|G|G:=G
 ·obtain d|d:=lt_or_ge ((r-e)/2) 0
  ·linarith only[d,N,K,f]
  ·obtain Q|Q|Q:=Q
   ·obtain W|W:=W
    ·linarith only[F,H,M,C,W,S,Q,G,K,j,V,E]
    ·linarith only[F,H,L,M,C,W,S,Q,G,K,V,E]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,H,L,M,C,U,A,B,Q,G,K,E]
     ·linarith only[F,H,L,M,C,A,B,S,Q,G,K,E]
    ·obtain A|A:=A
     ·linarith only[F,H,d,L,M,N,C,U,A,B,Q,G,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,M,C,U,A,B,S,Q,G,K,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,d,L,M,N,C,U,A,B,Q,G,E]
     ·linarith only[F,H,L,M,C,A,B,S,Q,G,K,E]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,L,M,C,A,B,Q,G,K,V,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,B,K]
      ·linarith only[F,O,L,M,N,C,A,S,Q,G,V,E]
    ·obtain A|A:=A
     ·linarith only[F,d,L,M,N,C,A,B,Q,G,V,E]
     ·linarith only[A,B]
    ·linarith only[F,n,M,C,B,S,Q,G,K,V,E]
    ·obtain A|A:=A
     ·linarith only[F,d,L,M,N,C,A,B,Q,G,V,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,A,K]
      ·linarith only[F,O,L,M,N,C,B,S,Q,G,V,E]
 ·obtain W|W:=W
  ·linarith only[F,H,M,T,C,W,S,G,K,j,V,E]
  ·linarith only[F,H,L,M,T,C,W,S,G,K,V,E]
 ·obtain P|P|P|P:=P
  ·obtain A|A:=A
   ·linarith only[F,H,L,M,C,U,A,P,G,K,f,E]
   ·linarith only[F,H,L,M,C,A,S,P,G,K,E]
  ·linarith only[H,P,G]
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,N,K,f]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,H,L,M,T,C,U,A,B,P,K,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,B,K]
      ·linarith only[F,H,O,L,M,T,N,C,A,B,S,P,E]
    ·obtain A|A:=A
     ·linarith only[F,H,b,L,M,T,N,C,U,A,B,P,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,M,T,C,U,A,B,S,P,K,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,b,L,M,T,N,C,U,A,B,P,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,A,K]
      ·linarith only[F,H,O,L,M,T,N,C,A,B,S,P,E]
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,N,K,f]
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·linarith only[F,H,L,T,C,U,A,B,P,G,K,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,B,K]
      ·linarith only[F,H,O,L,T,N,C,A,B,S,P,G,E]
    ·obtain A|A:=A
     ·linarith only[F,H,b,L,T,N,C,U,A,B,P,G,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,T,C,U,A,B,S,P,G,K,E]
     ·linarith only[A,B]
    ·obtain A|A:=A
     ·linarith only[F,H,b,L,T,N,C,U,A,B,P,G,E]
     ·obtain O|O:=lt_or_ge ((r-e)/2) 1
      ·linarith only[O,N,A,K]
      ·linarith only[F,H,O,L,T,N,C,A,B,S,P,G,E]
private theorem Q75F1095x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=8) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F1095.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have P:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x≤0:=by clear * - hn;omega
 linarith only[P,A,F,M,N,B,G,O,H,K,L]
private theorem Q75F1095x2 (u:EdgeCore70 i v k r e w g a c x D h) (y:EdgeCase270 i v k r e w g a c x D h)
 (B:h=8) (Ua:0≤fund) (Ub:8*k-4*w-34-31*i≤fund):0≤Q75F1095.value i v k r e g c x D+0*fund:=by
 obtain ⟨d,p,O,Uc,G,j,Ud,K,z,t,E,Ue,L⟩:=u
 obtain ⟨q,m,P,M,A,Uf,Ug,Uh,Ui,Uj,Uk,N,U,H,C,Ul,o,Q⟩:=y
 have hg:0<g:=by clear * - q B;omega
 suffices ans:0≤(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x≤0:=by clear * - hn;omega
 obtain Q|Q|Q|Q:=Q
 ·obtain A|A|A:=A
  ·obtain H|H:=H
   ·obtain n|n:=lt_or_ge ((r-e)/2) 0
    ·linarith only[n,L,G,j]
    ·obtain V|V:=lt_or_ge k 1
     ·obtain C|C:=C
      ·obtain S|S:=lt_or_ge i 1
       ·linarith only[F,B,n,V,S,E,L,M,A,N,H,C,K]
       ·obtain W|W:=lt_or_ge e 1
        ·linarith only[F,B,S,W,E,M,A,N,H,C,j,K]
        ·obtain l|l:=lt_or_ge k 0
         ·linarith only[n,W,l,p,L,O,N,K]
         ·linarith only[F,B,n,S,l,E,L,M,A,H,C,G]
      ·linarith only[F,B,V,E,M,A,O,N,H,C,G,K]
     ·obtain C|C:=C
      ·linarith only[F,B,n,V,d,E,L,M,A,H,C,G]
      ·obtain S|S:=lt_or_ge ((r-e)/2) 1
       ·linarith only[S,L,C,G]
       ·linarith only[F,B,S,d,E,L,M,A,O,N,H,G,K]
   ·linarith only[F,B,E,m,M,A,O,N,U,H,G,K]
  ·linarith only[B,A,Q]
  ·linarith only[F,B,d,E,A,O,N,U,Q,G,j,K]
 ·obtain T|T:=lt_or_ge ((r-e)/2) 0
  ·linarith only[T,L,G,j]
  ·obtain b|b:=lt_or_ge k 1
   ·obtain P|P:=P
    ·obtain A|A|A:=A
     ·obtain H|H:=H
      ·obtain C|C:=C
       ·obtain W|W:=lt_or_ge i 1
        ·linarith only[F,B,T,b,W,E,L,M,A,N,H,C,K]
        ·obtain l|l:=lt_or_ge e 1
         ·linarith only[F,B,W,l,E,M,A,N,H,C,j,K]
         ·obtain s|s:=lt_or_ge k 0
          ·linarith only[s,T,l,p,L,O,N,K]
          ·linarith only[F,B,s,T,W,E,L,M,A,H,C,G]
       ·linarith only[F,B,b,E,M,A,O,N,H,C,G,K]
      ·linarith only[F,B,b,E,M,A,O,N,U,H,G,K]
     ·linarith only[B,P,A]
     ·linarith only[F,B,T,b,E,L,P,A,O,N,U,G,K]
    ·obtain C|C:=C
     ·obtain f|f:=lt_or_ge i 1
      ·linarith only[F,B,T,b,f,E,L,P,M,N,C,Q,K]
      ·obtain S|S:=lt_or_ge e 1
       ·linarith only[F,B,f,S,E,P,M,N,C,Q,j,K]
       ·obtain W|W:=lt_or_ge k 0
        ·linarith only[T,S,W,p,L,O,N,K]
        ·linarith only[F,B,T,f,W,E,L,P,M,C,Q,G]
     ·linarith only[F,B,b,E,P,M,O,N,C,Q,G,K]
   ·obtain C|C:=C
    ·obtain P|P:=P
     ·obtain A|A|A:=A
      ·obtain H|H:=H
       ·linarith only[F,B,T,b,d,E,L,M,A,H,C,G]
       ·linarith only[F,B,E,M,A,O,N,U,H,C,G,K]
      ·linarith only[B,P,A]
      ·linarith only[F,B,b,E,P,A,O,U,C,G,j]
     ·linarith only[F,B,T,b,d,E,L,P,M,C,Q,G]
    ·obtain V|V:=lt_or_ge ((r-e)/2) 1
     ·linarith only[V,L,C,G]
     ·obtain f|f:=lt_or_ge v 1
      ·obtain A|A|A:=A
       ·linarith only[F,B,b,V,f,E,L,M,A,O,U,G]
       ·linarith only[F,B,V,f,d,E,L,M,A,N,Q,G,K]
       ·linarith only[F,B,b,f,E,A,O,U,C,Q,G]
      ·obtain S|S:=lt_or_ge k 3
       ·linarith only[V,f,S,L,m,O,N,K]
       ·obtain P|P:=P
        ·obtain A|A|A:=A
         ·obtain H|H:=H
          ·linarith only[F,B,V,S,d,E,L,m,M,A,H,G]
          ·linarith only[F,B,E,m,M,A,O,N,U,H,G,K]
         ·linarith only[B,P,A]
         ·linarith only[F,B,V,E,L,m,P,A,O,N,U,G,K]
        ·linarith only[F,B,V,S,d,E,L,P,M,O,Q,G]
 ·linarith only[F,B,E,q,m,O,N,U,Q,G,K,z,t]
 ·obtain T|T:=lt_or_ge ((r-e)/2) 8
  ·linarith only[F,B,T,E,L,q,O,N,U,Q,G,K,t]
  ·obtain o|o:=o
   ·linarith only[F,B,d,E,M,O,N,U,o,Q,G,K]
   ·linarith only[F,B,T,d,E,L,M,O,N,o,Q,G,K]
private theorem Q75F1095x3 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (B:h=8) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund):0≤Q75F1095.value i v k r e g c x D+0*fund:=by
 obtain ⟨S,n,H,q,K,s,t,L,Q,U,E,M,T⟩:=l
 obtain ⟨V,f,A,P,u,C,y,z,Ua,Ub,N,F,b,Uc,O⟩:=m
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0≤(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x≤0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 ·linarith only[G,B,E,M,f,P,C,H,F,b,K,L,Q]
 ·linarith only[G,B,E,V,f,C,H,F,b,K,L,Q,U]
 ·obtain W|W:=lt_or_ge ((r-e)/2) 11
  ·linarith only[B,W,n,T,V,C,H,F,K,L,Q]
  ·obtain N|N|N|N:=N
   ·linarith only[G,B,S,E,M,P,C,H,N,F,K,L,Q]
   ·linarith only[G,W,S,E,T,H,N,F,b,K,L,Q,U]
   ·linarith only[G,B,S,E,M,V,H,N,F,K,L,Q,U]
   ·obtain O|O:=O
    ·obtain A|A:=A
     ·linarith only[G,B,E,M,A,P,C,H,F,O,K,L,Q]
     ·linarith only[G,B,W,S,E,M,T,A,P,N,O,K,L]
    ·obtain d|d:=lt_or_ge i 1
     ·obtain j|j:=lt_or_ge ((r-e)/2) 12
      ·linarith only[G,B,d,j,E,M,T,V,C,F,O,K,L,U]
      ·obtain A|A:=A
       ·linarith only[G,B,S,E,M,A,P,C,H,F,O,K,L]
       ·linarith only[G,B,j,S,E,M,T,f,A,P,H,N,F,O]
     ·obtain A|A:=A
      ·linarith only[G,B,d,E,M,A,P,C,H,F,O,K,L]
      ·linarith only[G,B,W,d,E,M,T,A,P,H,N,F,O,L]
 ·linarith only[G,B,S,E,M,P,C,H,F,b,K,Q,U]
theorem Q75F1095good (height:h=8):Q75F1095.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F1095x0 base cur height pos floor
 ·exact Q75F1095x1 base cur height pos floor
 ·exact Q75F1095x2 base cur height pos floor
 ·exact Q75F1095x3 base cur height pos floor

def Q75F878 : EdgeRate70 :=⟨1,81565,-81559,-49048,100002,-99013,32699,100001,24526,5512⟩
private theorem Q75F878x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=128) (j:0≤fund) (P:8*k-4*w-34-31*i≤fund):0≤Q75F878.value i v k r e g c x D+1378*fund:=by
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*0+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*0+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 ·obtain U|U:=U
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain S|S|S:=S
    ·linarith only[F,G,j,O,B,U,T,S,E,H,l,d,C]
    ·linarith only[F,P,G,L,O,B,W,T,S,E,H,b,C]
    ·obtain A|A:=A
     ·linarith only[F,N,j,L,O,Q,B,U,A,E,b,d,C]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,Q,A,H]
      ·linarith only[F,f,j,L,O,Q,B,U,T,S,E,d,C]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain S|S|S:=S
    ·linarith only[F,P,G,L,O,B,U,T,S,E,H,d,C]
    ·linarith only[F,P,G,L,O,B,W,T,S,E,H,b,C]
    ·obtain A|A:=A
     ·linarith only[F,N,j,L,O,Q,B,U,A,E,b,d,C]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,Q,A,H]
      ·linarith only[F,f,j,L,O,Q,B,A,T,S,E,d,C]
 ·obtain U|U:=U
  ·linarith only[F,G,j,O,V,B,U,T,E,H,l,d,C]
  ·linarith only[F,P,G,L,O,V,B,U,T,E,H,d,C]
 ·obtain M|M|M|M:=M
  ·linarith only[F,P,G,L,O,B,W,T,M,E,H,b,C]
  ·linarith only[G,M,E]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain A|A:=A
    ·obtain K|K|K|K:=K
     ·linarith only[F,P,G,L,O,V,B,W,A,K,M,H,C]
     ·linarith only[F,P,G,N,L,O,V,Q,B,W,A,K,M,C]
     ·linarith only[F,P,G,O,V,B,W,A,K,T,M,H,C]
     ·linarith only[F,P,G,N,L,O,V,Q,B,W,A,K,M,C]
    ·linarith only[F,P,G,L,O,V,B,A,T,M,H,C]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain A|A:=A
    ·obtain K|K|K|K:=K
     ·linarith only[F,P,G,L,V,B,W,A,K,M,E,H,C]
     ·linarith only[F,P,G,N,L,V,Q,B,W,A,K,M,E,C]
     ·linarith only[F,P,G,V,B,W,A,K,T,M,E,H,C]
     ·linarith only[F,P,G,N,L,V,Q,B,W,A,K,M,E,C]
    ·linarith only[F,P,G,L,V,B,A,T,M,E,H,C]
private theorem Q75F878x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75F878.value i v k r e g c x D+1378*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,N,O,B,P,H,Q,K,L,M]
private theorem Q75F878x2 (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (B:h=128) (P:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75F878.value i v k r e g c x D+1378*fund:=by
 obtain ⟨N,m,Q,n,b,U,o,E,l,d,F,p,q⟩:=f
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=j
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have L:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 ·obtain A|A|A:=A
  ·obtain V|V:=V
   ·obtain C|C:=C
    ·linarith only[L,B,P,N,F,G,S,A,K,O,C,U,E]
    ·linarith only[L,B,P,N,F,G,S,A,Q,K,V,C,E]
   ·linarith only[L,T,B,F,G,S,A,Q,K,O,V,b,E]
  ·linarith only[B,A,M]
  ·linarith only[L,T,B,N,F,G,A,Q,K,O,M,U,E]
 ·obtain C|C:=C
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,P,N,F,G,S,A,K,O,C,U,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,N,F,G,H,A,K,O,C,U,E]
   ·linarith only[L,B,P,N,F,G,H,S,K,C,M,U,E]
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,P,N,F,G,S,A,Q,K,O,C,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,N,F,G,H,A,Q,K,O,C,E]
   ·linarith only[L,B,P,N,F,G,H,S,K,C,M,b,E]
 ·linarith only[L,T,B,P,F,W,G,Q,K,O,M,E,l,d]
 ·linarith only[L,T,B,N,F,W,G,Q,K,O,M,E,d]
private theorem Q75F878x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (A:h=128) (L:0≤fund) (W:8*k-4*w-34-31*i≤fund):0≤Q75F878.value i v k r e g c x D+1378*fund:=by
 obtain ⟨U,m,n,t,o,u,y,C,G,b,H,M,N⟩:=q
 obtain ⟨Q,S,O,T,z,E,Ua,Ub,Uc,Ud,B,F,j,l,f⟩:=s
 have hg:0<g:=by clear * - Q A;omega
 suffices ans:0≤(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have K:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 ·linarith only[K,A,L,U,H,M,S,T,E,F,j,l,C,G]
 ·linarith only[K,A,L,U,H,Q,S,E,F,j,l,C,G,b]
 ·obtain V|V:=lt_or_ge ((r-e)/2) 180
  ·obtain d|d:=lt_or_ge e 1
   ·obtain P|P:=lt_or_ge i 1
    ·linarith only[A,V,d,P,m,N,Q,E,F,C,G]
    ·obtain B|B|B|B:=B
     ·linarith only[K,W,A,V,d,L,H,M,N,T,E,B,F,C,G]
     ·linarith only[K,A,P,L,H,Q,S,B,F,j,l,C,G,b]
     ·linarith only[K,W,A,P,L,H,M,Q,S,B,F,C,G,b]
     ·obtain p|p:=lt_or_ge ((r-e)/2) 179
      ·linarith only[A,d,p,m,N,Q,E,n,F,C,G]
      ·obtain O|O:=O
       ·linarith only[K,W,A,V,d,L,H,M,N,O,T,E,F,C,G]
       ·linarith only[K,A,P,p,L,H,M,N,S,O,T,B,t,C]
   ·obtain P|P:=lt_or_ge ((r-e)/2) 179
    ·linarith only[A,P,m,N,Q,E,n,F,o,C,G]
    ·obtain B|B|B|B:=B
     ·linarith only[K,W,A,V,L,H,M,N,T,E,B,F,o,C,G]
     ·linarith only[K,d,P,L,U,H,N,S,B,F,j,C,G,b]
     ·linarith only[K,W,A,L,U,H,M,Q,S,B,F,C,G,b]
     ·obtain f|f:=f
      ·obtain O|O:=O
       ·linarith only[K,W,A,V,L,H,M,N,O,T,E,F,f,C,G]
       ·linarith only[K,A,d,P,L,U,H,M,N,O,T,B,f,C]
      ·linarith only[K,A,V,L,U,H,M,N,Q,E,F,f,o,C,b]
  ·linarith only[K,A,V,L,U,H,M,N,S,T,E,n,F,C,G]
 ·linarith only[K,W,A,U,H,M,S,T,E,F,j,l,G,b]
theorem Q75F878good (height:h=128):Q75F878.Good72 1378 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F878x0 base cur height pos floor
 ·exact Q75F878x1 base cur height pos floor
 ·exact Q75F878x2 base cur height pos floor
 ·exact Q75F878x3 base cur height pos floor

def Q75F954 : EdgeRate70 :=⟨1,500005,-499999,-300501,456491,-608794,200335,1000001,150252,33576⟩
private theorem Q75F954x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=256) (j:0≤fund) (P:8*k-4*w-34-31*i≤fund):0≤Q75F954.value i v k r e g c x D+8394*fund:=by
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*0+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*0+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 ·obtain U|U:=U
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain S|S|S:=S
    ·linarith only[F,G,j,O,B,U,T,S,E,H,l,d,C]
    ·linarith only[F,P,G,L,O,B,W,T,S,E,H,b,C]
    ·obtain A|A:=A
     ·linarith only[F,N,j,L,O,Q,B,U,A,E,b,d,C]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,Q,A,H]
      ·linarith only[F,f,j,L,O,Q,B,U,T,S,E,d,C]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain S|S|S:=S
    ·linarith only[F,P,G,L,O,B,U,T,S,E,H,d,C]
    ·linarith only[F,P,G,L,O,B,W,T,S,E,H,b,C]
    ·obtain A|A:=A
     ·linarith only[F,N,j,L,O,Q,B,U,A,E,b,d,C]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,Q,A,H]
      ·linarith only[F,f,j,L,O,Q,B,A,T,S,E,d,C]
 ·obtain U|U:=U
  ·linarith only[F,G,j,O,V,B,U,T,E,H,l,d,C]
  ·linarith only[F,P,G,L,O,V,B,U,T,E,H,d,C]
 ·obtain M|M|M|M:=M
  ·linarith only[F,P,G,L,O,B,W,T,M,E,H,b,C]
  ·linarith only[G,M,E]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain A|A:=A
    ·obtain K|K|K|K:=K
     ·linarith only[F,P,G,L,O,V,B,W,A,K,M,H,C]
     ·linarith only[F,P,G,N,L,O,V,Q,B,W,A,K,M,C]
     ·linarith only[F,P,G,O,V,B,W,A,K,T,M,H,C]
     ·linarith only[F,P,G,N,L,O,V,Q,B,W,A,K,M,C]
    ·linarith only[F,P,G,L,O,V,B,A,T,M,H,C]
  ·obtain N|N:=lt_or_ge ((r-e)/2) 0
   ·linarith only[N,Q,H,b]
   ·obtain A|A:=A
    ·obtain K|K|K|K:=K
     ·linarith only[F,P,G,L,V,B,W,A,K,M,E,H,C]
     ·linarith only[F,P,G,N,L,V,Q,B,W,A,K,M,E,C]
     ·linarith only[F,P,G,V,B,W,A,K,T,M,E,H,C]
     ·linarith only[F,P,G,N,L,V,Q,B,W,A,K,M,E,C]
    ·linarith only[F,P,G,L,V,B,A,T,M,E,H,C]
private theorem Q75F954x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund):0≤Q75F954.value i v k r e g c x D+8394*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 linarith only[S,G,A,F,H,N,O,B,P,Q,K,L,M]
private theorem Q75F954x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=256) (F:0≤fund) (U:8*k-4*w-34-31*i≤fund):0≤Q75F954.value i v k r e g c x D+8394*fund:=by
 obtain ⟨O,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨V,K,P,Q,A,q,s,t,u,y,z,L,N,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - V C;omega
 suffices ans:0≤(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have M:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 ·obtain A|A|A:=A
  ·obtain B|B:=B
   ·linarith only[M,C,F,O,H,K,Q,A,L,N,B,S,G]
   ·linarith only[M,C,F,O,H,K,Q,A,L,N,B,W,G]
  ·linarith only[C,A,E]
  ·linarith only[M,U,C,F,H,K,A,T,L,N,E,S,G]
 ·obtain P|P:=P
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·linarith only[M,C,F,O,H,K,Q,A,L,N,B,S,G]
    ·linarith only[M,C,F,O,H,K,Q,A,T,L,N,B,G]
   ·linarith only[C,P,A]
   ·linarith only[M,U,C,F,H,K,P,A,T,L,N,S,G]
  ·obtain B|B:=B
   ·linarith only[M,C,F,O,H,K,P,Q,L,B,E,S,G]
   ·linarith only[M,C,F,O,H,K,P,Q,L,B,E,W,G]
 ·linarith only[M,C,F,O,H,V,K,L,N,j,E,G,l,b]
 ·linarith only[M,U,C,F,H,V,K,T,L,N,E,G,b]
private theorem Q75F954x3 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (B:h=256) (K:0≤fund) (q:8*k-4*w-34-31*i≤fund):0≤Q75F954.value i v k r e g c x D+8394*fund:=by
 obtain ⟨O,m,f,S,s,t,u,C,L,V,F,M,Q⟩:=o
 obtain ⟨W,N,P,T,y,E,z,Ua,Ub,Uc,A,G,n,j,d⟩:=p
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 ·linarith only[H,B,K,O,F,M,N,T,E,G,j,S,C,L]
 ·linarith only[H,B,K,O,F,W,N,E,G,j,S,C,L,V]
 ·obtain b|b:=lt_or_ge ((r-e)/2) 359
  ·obtain U|U:=lt_or_ge e 1
   ·linarith only[B,b,U,m,Q,W,E,f,G,C,L]
   ·obtain l|l:=lt_or_ge ((r-e)/2) 358
    ·linarith only[B,l,m,Q,W,E,f,G,s,C,L]
    ·obtain A|A|A|A:=A
     ·linarith only[H,B,b,U,K,F,M,Q,N,T,E,A,G,C,L]
     ·linarith only[H,U,l,K,O,F,Q,N,A,G,n,C,L,V]
     ·linarith only[H,B,U,K,O,F,M,W,N,A,G,C,L,V]
     ·obtain d|d:=d
      ·obtain P|P:=P
       ·linarith only[H,B,b,U,K,F,M,Q,N,P,T,E,G,C,L]
       ·linarith only[H,B,U,l,K,O,F,M,Q,P,T,A,d,C]
      ·linarith only[H,B,b,U,K,F,M,Q,W,E,f,G,d,C,V]
  ·obtain A|A|A|A:=A
   ·linarith only[H,B,K,O,F,M,N,T,E,A,G,S,C,L]
   ·linarith only[H,b,K,O,F,Q,N,A,G,j,S,C,L,V]
   ·linarith only[H,B,K,O,F,M,W,N,A,G,S,C,L,V]
   ·obtain P|P:=P
    ·linarith only[H,B,K,O,F,M,N,P,T,E,G,S,C,L]
    ·linarith only[H,B,b,K,O,F,M,Q,N,P,T,A,S,C]
 ·linarith only[H,q,B,F,M,T,E,f,G,n,j,S,L,V]
theorem Q75F954good (height:h=256):Q75F954.Good72 8394 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F954x0 base cur height pos floor
 ·exact Q75F954x1 base cur height pos floor
 ·exact Q75F954x2 base cur height pos floor
 ·exact Q75F954x3 base cur height pos floor

def Q75F2291 : EdgeRate70 :=⟨1,8203,-8197,-4940,6397,-9999,3294,10001,2471,578⟩
private theorem Q75F2291x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (K:h=32) (f:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F2291.value i v k r e g c x D+144*fund:=by
 obtain ⟨M,o,T,p,C,j,l,b,q,E,L,U,N⟩:=m
 obtain ⟨B,V,Q,A,s,t,W,O,P,F⟩:=n
 have hg:¬0<g:=by clear * - B K;omega
 suffices ans:0≤(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*0+(2471)*c+(578)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2291,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*0+(2471)*c+(578)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain F|F|F:=F
 ·obtain Q|Q:=Q
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,N,C,j]
   ·obtain P|P|P:=P
    ·linarith only[G,K,f,L,B,Q,T,P,F,C,l,b,E]
    ·linarith only[G,S,K,H,M,L,N,B,V,T,P,F,C,E]
    ·obtain A|A:=A
     ·linarith only[G,H,f,M,L,N,B,V,Q,A,F,b,E]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,N,A,C]
      ·linarith only[G,d,f,M,L,N,B,Q,T,P,F,b,E]
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,N,C,j]
   ·obtain P|P|P:=P
    ·linarith only[G,S,K,M,L,B,Q,T,P,F,C,b,E]
    ·linarith only[G,S,K,H,M,L,N,B,V,T,P,F,C,E]
    ·obtain A|A:=A
     ·linarith only[G,H,f,M,L,N,B,Q,A,F,j,b,E]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,N,A,C]
      ·linarith only[G,d,f,M,L,N,B,A,T,P,F,b,E]
 ·obtain Q|Q:=Q
  ·linarith only[G,K,f,L,U,B,Q,T,F,C,l,b,E]
  ·linarith only[G,S,K,M,L,U,B,Q,T,F,C,b,E]
 ·obtain O|O|O|O:=O
  ·linarith only[G,S,K,M,L,B,V,T,O,F,C,j,E]
  ·linarith only[K,O,F]
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,N,C,j]
   ·obtain A|A:=A
    ·obtain W|W|W|W:=W
     ·linarith only[G,S,K,M,L,U,B,V,A,W,O,C,E]
     ·linarith only[G,S,K,H,M,L,U,N,B,V,A,W,O,E]
     ·linarith only[G,S,K,L,U,B,V,A,W,T,O,C,E]
     ·linarith only[G,S,K,H,M,L,U,N,B,V,A,W,O,E]
    ·linarith only[G,S,K,M,L,U,B,A,T,O,C,E]
  ·obtain H|H:=lt_or_ge ((r-e)/2) 0
   ·linarith only[H,N,C,j]
   ·obtain A|A:=A
    ·linarith only[G,S,K,H,M,U,N,B,V,A,O,F,C,E]
    ·linarith only[G,S,K,M,U,B,A,T,O,F,C,E]
private theorem Q75F2291x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75F2291.value i v k r e g c x D+144*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2291,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,N,O,B,P,H,Q,K,L,M]
private theorem Q75F2291x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (N:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75F2291.value i v k r e g c x D+144*fund:=by
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2291,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have L:1+(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 ·obtain A|A|A:=A
  ·obtain V|V:=V
   ·obtain C|C:=C
    ·linarith only[L,B,N,P,F,G,S,A,K,O,C,U,E]
    ·linarith only[L,B,N,P,F,G,S,A,Q,K,V,C,E]
   ·linarith only[L,T,B,N,F,G,S,A,Q,K,O,V,E]
  ·linarith only[B,A,M]
  ·linarith only[L,T,B,P,F,G,A,Q,K,O,M,U,E]
 ·obtain C|C:=C
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,P,F,G,S,A,K,O,C,U,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,N,F,G,H,A,K,O,C,U,E]
   ·linarith only[L,B,N,P,F,G,H,S,K,C,M,U,E]
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,P,F,G,S,A,Q,K,O,C,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,P,F,G,H,A,Q,K,O,C,E]
   ·linarith only[L,B,N,P,F,G,H,S,K,C,M,j,E]
 ·linarith only[L,T,B,N,F,W,G,Q,K,O,M,E,l,b]
 ·linarith only[L,T,B,N,F,W,G,Q,K,O,M,E,b]
private theorem Q75F2291x3 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (H:0≤fund) (d:8*k-4*w-34-31*i≤fund):0≤Q75F2291.value i v k r e g c x D+144*fund:=by
 obtain ⟨O,n,P,Q,m,o,p,K,C,S,E,L,f⟩:=j
 obtain ⟨T,U,M,N,q,A,s,t,u,y,z,F,V,W,Ua⟩:=l
 have hg:0<g:=by clear * - T B;omega
 suffices ans:0≤(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2291,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,B,H,O,E,L,U,N,A,F,V,W,K,C]
 ·linarith only[G,B,H,O,E,T,A,F,V,W,Q,K,C,S]
 ·obtain b|b:=lt_or_ge ((r-e)/2) 45
  ·linarith only[G,B,b,H,E,L,f,T,A,P,F,m,K,C,S]
  ·obtain M|M:=M
   ·linarith only[G,d,B,H,E,L,U,M,N,A,P,F,K,C]
   ·linarith only[G,B,b,H,O,E,L,f,U,M,N,F,Q,K,C]
 ·linarith only[G,d,B,E,L,N,A,P,F,V,W,Q,C,S]
theorem Q75F2291good (height:h=32):Q75F2291.Good72 144 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F2291x0 base cur height pos floor
 ·exact Q75F2291x1 base cur height pos floor
 ·exact Q75F2291x2 base cur height pos floor
 ·exact Q75F2291x3 base cur height pos floor

def Q75F2292 : EdgeRate70 :=⟨1,8218,-8212,-4949,7505,-9999,3300,10001,2476,576⟩
private theorem Q75F2292x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=32) (f:0≤fund) (Q:8*k-4*w-34-31*i≤fund):0≤Q75F2292.value i v k r e g c x D+144*fund:=by
 obtain ⟨M,o,T,p,H,j,l,b,q,C,O,V,P⟩:=m
 obtain ⟨B,W,U,A,s,t,L,N,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(576)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2292,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(576)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 ·obtain U|U:=U
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,j]
   ·obtain S|S|S:=S
    ·linarith only[F,G,f,O,B,U,T,S,E,H,l,b,C]
    ·linarith only[F,Q,G,K,M,O,P,B,W,T,S,E,H,C]
    ·obtain A|A:=A
     ·linarith only[F,K,f,M,O,P,B,W,U,A,E,b,C]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,P,A,H]
      ·linarith only[F,d,f,M,O,P,B,U,T,S,E,b,C]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,j]
   ·obtain S|S|S:=S
    ·linarith only[F,Q,G,M,O,B,U,T,S,E,H,b,C]
    ·linarith only[F,Q,G,K,M,O,P,B,W,T,S,E,H,C]
    ·obtain A|A:=A
     ·linarith only[F,K,f,M,O,P,B,U,A,E,j,b,C]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·linarith only[d,P,A,H]
      ·linarith only[F,d,f,M,O,P,B,A,T,S,E,b,C]
 ·obtain U|U:=U
  ·linarith only[F,G,f,O,V,B,U,T,E,H,l,b,C]
  ·linarith only[F,Q,G,M,O,V,B,U,T,E,H,b,C]
 ·obtain N|N|N|N:=N
  ·linarith only[F,Q,G,M,O,B,W,T,N,E,H,j,C]
  ·linarith only[G,N,E]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,j]
   ·obtain A|A:=A
    ·obtain L|L|L|L:=L
     ·linarith only[F,Q,G,M,O,V,B,W,A,L,N,H,C]
     ·linarith only[F,Q,G,K,M,O,V,P,B,W,A,L,N,C]
     ·linarith only[F,Q,G,O,V,B,W,A,L,T,N,H,C]
     ·linarith only[F,Q,G,K,M,O,V,P,B,W,A,L,N,C]
    ·linarith only[F,Q,G,M,O,V,B,A,T,N,H,C]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,j]
   ·obtain A|A:=A
    ·obtain L|L|L|L:=L
     ·linarith only[F,Q,G,M,V,B,W,A,L,N,E,H,C]
     ·linarith only[F,Q,G,K,M,V,P,B,W,A,L,N,E,C]
     ·linarith only[F,Q,G,V,B,W,A,L,T,N,E,H,C]
     ·linarith only[F,Q,G,K,M,V,P,B,W,A,L,N,E,C]
    ·linarith only[F,Q,G,M,V,B,A,T,N,E,H,C]
private theorem Q75F2292x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75F2292.value i v k r e g c x D+144*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2292,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,N,O,B,P,H,Q,K,L,M]
private theorem Q75F2292x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (N:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75F2292.value i v k r e g c x D+144*fund:=by
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2292,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have L:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 ·obtain A|A|A:=A
  ·obtain V|V:=V
   ·obtain C|C:=C
    ·linarith only[L,B,N,P,F,G,S,A,K,O,C,U,E]
    ·linarith only[L,B,N,P,F,G,S,A,Q,K,V,C,E]
   ·linarith only[L,T,B,N,F,G,S,A,Q,K,O,V,E]
  ·linarith only[B,A,M]
  ·linarith only[L,T,B,P,F,G,A,Q,K,O,M,U,E]
 ·obtain C|C:=C
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,P,F,G,S,A,K,O,C,U,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,N,F,G,H,A,K,O,C,U,E]
   ·linarith only[L,B,N,P,F,G,H,S,K,C,M,U,E]
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,P,F,G,S,A,Q,K,O,C,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,P,F,G,H,A,Q,K,O,C,E]
   ·linarith only[L,B,N,P,F,G,H,S,K,C,M,j,E]
 ·linarith only[L,T,B,N,F,W,G,Q,K,O,M,E,l,b]
 ·linarith only[L,T,B,N,F,W,G,Q,K,O,M,E,b]
private theorem Q75F2292x3 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (H:0≤fund) (b:8*k-4*w-34-31*i≤fund):0≤Q75F2292.value i v k r e g c x D+144*fund:=by
 obtain ⟨O,m,d,P,n,o,p,K,C,Q,E,L,f⟩:=j
 obtain ⟨S,T,M,N,q,A,s,t,u,y,z,F,U,V,Ua⟩:=l
 have hg:0<g:=by clear * - S B;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2292,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,B,H,O,E,L,T,N,A,F,U,V,K,C]
 ·linarith only[G,B,H,O,E,S,A,F,U,V,P,K,C,Q]
 ·obtain W|W:=lt_or_ge ((r-e)/2) 45
  ·linarith only[G,B,W,H,m,E,L,f,S,A,F,n,K,C,Q]
  ·obtain M|M:=M
   ·linarith only[G,b,B,H,E,L,T,M,N,A,d,F,K,C]
   ·linarith only[G,B,W,H,O,E,L,f,T,M,N,F,P,K,C]
 ·linarith only[G,b,B,E,L,N,A,d,F,U,V,P,C,Q]
theorem Q75F2292good (height:h=32):Q75F2292.Good72 144 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F2292x0 base cur height pos floor
 ·exact Q75F2292x1 base cur height pos floor
 ·exact Q75F2292x2 base cur height pos floor
 ·exact Q75F2292x3 base cur height pos floor

def Q75F2293 : EdgeRate70 :=⟨1,82135,-82129,-49497,75032,-99999,32999,100001,24750,5756⟩
private theorem Q75F2293x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=32) (j:0≤fund) (Q:8*k-4*w-34-31*i≤fund):0≤Q75F2293.value i v k r e g c x D+1439*fund:=by
 obtain ⟨M,o,T,p,H,d,l,b,q,C,O,V,P⟩:=m
 obtain ⟨B,W,U,A,s,t,L,N,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*0+(24750)*c+(5756)*x+(1439)*fund by
  simp only[EdgeRate70.value,Q75F2293,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*0+(24750)*c+(5756)*x+(1439)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 ·obtain U|U:=U
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,d]
   ·obtain S|S|S:=S
    ·linarith only[F,G,j,O,B,U,T,S,E,H,l,b,C]
    ·linarith only[F,Q,G,K,M,O,P,B,W,T,S,E,H,C]
    ·obtain A|A:=A
     ·linarith only[F,K,j,M,O,P,B,U,A,E,d,b,C]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,P,A,H]
      ·linarith only[F,f,j,M,O,P,B,U,T,S,E,b,C]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,d]
   ·obtain S|S|S:=S
    ·linarith only[F,Q,G,M,O,B,U,T,S,E,H,b,C]
    ·linarith only[F,Q,G,K,M,O,P,B,W,T,S,E,H,C]
    ·obtain A|A:=A
     ·linarith only[F,K,j,M,O,P,B,U,A,E,d,b,C]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,P,A,H]
      ·linarith only[F,f,j,M,O,P,B,A,T,S,E,b,C]
 ·obtain U|U:=U
  ·linarith only[F,G,j,O,V,B,U,T,E,H,l,b,C]
  ·linarith only[F,Q,G,M,O,V,B,U,T,E,H,b,C]
 ·obtain N|N|N|N:=N
  ·linarith only[F,Q,G,M,O,B,W,T,N,E,H,d,C]
  ·linarith only[G,N,E]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,d]
   ·obtain A|A:=A
    ·obtain L|L|L|L:=L
     ·linarith only[F,Q,G,M,O,V,B,W,A,L,N,H,C]
     ·linarith only[F,Q,G,K,M,O,V,P,B,W,A,L,N,C]
     ·linarith only[F,Q,G,O,V,B,W,A,L,T,N,H,C]
     ·linarith only[F,Q,G,K,M,O,V,P,B,W,A,L,N,C]
    ·linarith only[F,Q,G,M,O,V,B,A,T,N,H,C]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,H,d]
   ·obtain A|A:=A
    ·obtain L|L|L|L:=L
     ·linarith only[F,Q,G,M,V,B,W,A,L,N,E,H,C]
     ·linarith only[F,Q,G,K,M,V,P,B,W,A,L,N,E,C]
     ·linarith only[F,Q,G,V,B,W,A,L,T,N,E,H,C]
     ·linarith only[F,Q,G,K,M,V,P,B,W,A,L,N,E,C]
    ·linarith only[F,Q,G,M,V,B,A,T,N,E,H,C]
private theorem Q75F2293x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75F2293.value i v k r e g c x D+1439*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund by
  simp only[EdgeRate70.value,Q75F2293,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,N,O,B,P,H,Q,K,L,M]
private theorem Q75F2293x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (N:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75F2293.value i v k r e g c x D+1439*fund:=by
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund by
  simp only[EdgeRate70.value,Q75F2293,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have L:1+(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 ·obtain A|A|A:=A
  ·obtain V|V:=V
   ·obtain C|C:=C
    ·linarith only[L,B,N,P,F,G,S,A,K,O,C,U,E]
    ·linarith only[L,B,N,P,F,G,S,A,Q,K,V,C,E]
   ·linarith only[L,T,B,N,F,G,S,A,Q,K,O,V,E]
  ·linarith only[B,A,M]
  ·linarith only[L,T,B,P,F,G,A,Q,K,O,M,U,E]
 ·obtain C|C:=C
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,P,F,G,S,A,K,O,C,U,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,N,F,G,H,A,K,O,C,U,E]
   ·linarith only[L,B,N,P,F,G,H,S,K,C,M,U,E]
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,P,F,G,S,A,Q,K,O,C,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,P,F,G,H,A,Q,K,O,C,E]
   ·linarith only[L,B,N,P,F,G,H,S,K,C,M,j,E]
 ·linarith only[L,T,B,N,F,W,G,Q,K,O,M,E,l,b]
 ·linarith only[L,T,B,N,F,W,G,Q,K,O,M,E,b]
private theorem Q75F2293x3 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (G:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F2293.value i v k r e g c x D+1439*fund:=by
 obtain ⟨T,n,U,V,o,p,q,H,K,O,C,M,f⟩:=l
 obtain ⟨W,N,P,Q,s,A,t,u,y,z,E,L,b,j,Ua⟩:=m
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund by
  simp only[EdgeRate70.value,Q75F2293,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have F:1+(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[F,B,G,T,C,M,N,Q,A,L,b,j,H,K]
 ·linarith only[F,B,G,T,C,W,A,L,b,j,V,H,K,O]
 ·obtain d|d:=lt_or_ge ((r-e)/2) 45
  ·linarith only[F,B,d,G,n,C,M,f,W,A,L,o,H,K,O]
  ·obtain E|E|E|E:=E
   ·linarith only[F,S,B,G,C,M,N,Q,A,U,E,L,H,K]
   ·linarith only[F,d,G,T,C,f,N,E,L,b,V,H,K,O]
   ·linarith only[F,S,B,G,C,M,W,N,U,E,L,H,K,O]
   ·obtain P|P:=P
    ·linarith only[F,S,B,G,C,M,N,P,Q,A,U,L,H,K]
    ·linarith only[F,B,d,G,T,C,M,f,N,P,Q,E,V,H]
 ·linarith only[F,S,B,C,M,Q,A,U,L,b,j,V,K,O]
theorem Q75F2293good (height:h=32):Q75F2293.Good72 1439 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F2293x0 base cur height pos floor
 ·exact Q75F2293x1 base cur height pos floor
 ·exact Q75F2293x2 base cur height pos floor
 ·exact Q75F2293x3 base cur height pos floor

def Q75F3481 : EdgeRate70 :=⟨1,8218,-8212,-4949,7502,-9999,3300,10001,2476,563⟩
private theorem Q75F3481x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (H:h=64) (j:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F3481.value i v k r e g c x D+141*fund:=by
 obtain ⟨L,o,T,p,E,b,l,d,q,F,O,U,P⟩:=m
 obtain ⟨C,V,Q,A,s,t,W,M,N,B⟩:=n
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75F3481,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain B|B|B:=B
 ·obtain Q|Q:=Q
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,E,b]
   ·obtain N|N|N:=N
    ·linarith only[G,H,j,O,C,Q,T,N,B,E,l,d,F]
    ·linarith only[G,S,H,L,O,C,V,T,N,B,E,b,F]
    ·obtain A|A:=A
     ·linarith only[G,K,j,L,O,P,C,V,Q,A,B,d,F]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,P,A,E]
      ·linarith only[G,f,j,L,O,P,C,Q,T,N,B,d,F]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,E,b]
   ·obtain N|N|N:=N
    ·linarith only[G,S,H,L,O,C,Q,T,N,B,E,d,F]
    ·linarith only[G,S,H,L,O,C,V,T,N,B,E,b,F]
    ·obtain A|A:=A
     ·linarith only[G,K,j,L,O,P,C,Q,A,B,b,d,F]
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·linarith only[f,P,A,E]
      ·linarith only[G,f,j,L,O,P,C,A,T,N,B,d,F]
 ·obtain Q|Q:=Q
  ·linarith only[G,H,j,O,U,C,Q,T,B,E,l,d,F]
  ·linarith only[G,S,H,L,O,U,C,Q,T,B,E,d,F]
 ·obtain M|M|M|M:=M
  ·linarith only[G,S,H,L,O,C,V,T,M,B,E,b,F]
  ·linarith only[H,M,B]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,E,b]
   ·obtain A|A:=A
    ·linarith only[G,S,H,K,L,O,U,P,C,V,A,M,E,F]
    ·linarith only[G,S,H,L,O,U,C,A,T,M,E,F]
  ·obtain K|K:=lt_or_ge ((r-e)/2) 0
   ·linarith only[K,P,E,b]
   ·obtain A|A:=A
    ·obtain W|W|W|W:=W
     ·linarith only[G,S,H,L,U,C,V,A,W,M,B,E,F]
     ·linarith only[G,S,H,K,L,U,P,C,V,A,W,M,B,F]
     ·linarith only[G,S,H,U,C,V,A,W,T,M,B,E,F]
     ·linarith only[G,S,H,K,L,U,P,C,V,A,W,M,B,F]
    ·linarith only[G,S,H,L,U,C,A,T,M,B,E,F]
private theorem Q75F3481x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75F3481.value i v k r e g c x D+141*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75F3481,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 linarith only[S,F,A,G,N,O,B,P,H,Q,K,L,M]
private theorem Q75F3481x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=64) (N:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75F3481.value i v k r e g c x D+141*fund:=by
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75F3481,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have L:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 ·obtain A|A|A:=A
  ·obtain V|V:=V
   ·obtain C|C:=C
    ·linarith only[L,B,N,P,F,G,S,A,K,O,C,U,E]
    ·linarith only[L,B,N,P,F,G,S,A,Q,K,V,C,E]
   ·linarith only[L,T,B,N,F,G,S,A,Q,K,O,V,E]
  ·linarith only[B,A,M]
  ·linarith only[L,T,B,P,F,G,A,Q,K,O,M,U,E]
 ·obtain C|C:=C
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,P,F,G,S,A,K,O,C,U,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,N,F,G,H,A,K,O,C,U,E]
   ·linarith only[L,B,N,P,F,G,H,S,K,C,M,U,E]
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[L,B,N,P,F,G,S,A,Q,K,O,C,E]
    ·linarith only[B,H,A]
    ·linarith only[L,T,B,P,F,G,H,A,Q,K,O,C,E]
   ·linarith only[L,B,N,P,F,G,H,S,K,C,M,j,E]
 ·linarith only[L,T,B,N,F,W,G,Q,K,O,M,E,l,b]
 ·linarith only[L,T,B,N,F,W,G,Q,K,O,M,E,b]
private theorem Q75F3481x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (B:h=64) (K:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75F3481.value i v k r e g c x D+141*fund:=by
 obtain ⟨l,m,O,p,n,t,u,F,C,W,G,M,P⟩:=q
 obtain ⟨N,S,T,Q,y,A,z,Ua,Ub,Uc,L,E,b,d,Ud⟩:=s
 have hg:0<g:=by clear * - N B;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75F3481,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,B,K,l,G,M,S,Q,A,E,b,d,F,C]
 ·linarith only[H,B,K,l,G,N,S,A,E,b,d,F,C,W]
 ·obtain U|U:=lt_or_ge ((r-e)/2) 90
  ·obtain f|f:=lt_or_ge i 1
   ·linarith only[B,U,f,m,P,N,A,E,n,F,C]
   ·obtain j|j:=lt_or_ge e 1
    ·linarith only[B,U,j,m,P,N,A,O,E,F,C]
    ·obtain L|L|L|L:=L
     ·linarith only[H,V,B,U,K,G,M,P,Q,A,L,E,n,F,C]
     ·linarith only[H,B,f,j,K,G,N,L,E,b,d,F,C,W]
     ·linarith only[H,V,B,K,G,M,N,S,O,L,E,F,C,W]
     ·obtain o|o:=lt_or_ge ((r-e)/2) 89
      ·linarith only[B,o,m,P,N,A,O,E,n,F,C]
      ·linarith only[H,B,f,j,o,K,G,M,P,Q,A,O,E,F,C]
  ·obtain T|T:=T
   ·linarith only[H,V,B,K,G,M,S,T,Q,A,O,E,F,C]
   ·linarith only[H,B,U,K,l,G,M,P,S,T,Q,E,p,F,C]
 ·linarith only[H,V,B,G,M,Q,A,O,E,b,d,p,C,W]
theorem Q75F3481good (height:h=64):Q75F3481.Good72 141 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F3481x0 base cur height pos floor
 ·exact Q75F3481x1 base cur height pos floor
 ·exact Q75F3481x2 base cur height pos floor
 ·exact Q75F3481x3 base cur height pos floor

def Q75F5951 : EdgeRate70 :=⟨292,49860,-50144,-30877,45770,-61055,20585,100001,15440,3751⟩
private theorem Q75F5951x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (L:h=16) (d:0≤fund) (O:8*k-4*w-34-31*i≤fund):0≤Q75F5951.value i v k r e g c x D+901*fund:=by
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=by clear * - C L;omega
 suffices ans:0≤(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*0+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_neg hg]
  linarith only[ans]
 by_contra! hn
 have G:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*0+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 obtain j|j:=j
 ·obtain F|F|F:=F
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,P,K,f]
   ·obtain S|S|S:=S
    ·linarith only[G,L,d,N,C,j,T,S,F,K,m,W,E]
    ·linarith only[G,O,L,b,M,N,P,C,U,T,S,F,K,E]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,d,M,N,C,A,B,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
      ·linarith only[G,b,d,N,P,C,B,T,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
     ·obtain l|l:=lt_or_ge ((r-e)/2) 1
      ·linarith only[l,P,A,K]
      ·linarith only[G,l,d,M,N,P,C,A,T,S,F,W,E]
  ·linarith only[G,L,d,N,Q,C,j,T,F,K,m,W,E]
  ·obtain H|H|H|H:=H
   ·obtain A|A:=A
    ·linarith only[G,O,L,M,N,C,U,A,H,F,K,f,E]
    ·linarith only[G,O,L,M,N,C,A,T,H,F,K,E]
   ·linarith only[L,H,F]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,N,Q,C,U,A,B,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
      ·linarith only[G,O,L,N,Q,C,U,A,B,T,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
     ·linarith only[G,O,L,M,N,Q,C,A,T,H,K,E]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,Q,C,U,A,B,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
      ·linarith only[G,O,L,Q,C,U,A,B,T,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
     ·linarith only[G,O,L,M,Q,C,A,T,H,F,K,E]
 ·obtain F|F|F:=F
  ·obtain b|b:=lt_or_ge ((r-e)/2) 0
   ·linarith only[b,P,K,f]
   ·obtain S|S|S:=S
    ·linarith only[G,O,L,M,N,C,j,T,S,F,K,W,E]
    ·linarith only[G,O,L,b,M,N,P,C,U,T,S,F,K,E]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,d,M,N,C,A,B,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
      ·linarith only[G,b,d,N,P,C,B,T,S,F,K,W,E]
      ·linarith only[G,b,d,M,N,P,C,A,B,S,F,W,E]
     ·obtain l|l:=lt_or_ge ((r-e)/2) 1
      ·linarith only[l,P,A,K]
      ·linarith only[G,l,d,M,N,P,C,A,T,S,F,W,E]
  ·linarith only[G,O,L,M,N,Q,C,j,T,F,K,W,E]
  ·obtain H|H|H|H:=H
   ·obtain A|A:=A
    ·linarith only[G,O,L,M,N,C,U,A,H,F,K,f,E]
    ·linarith only[G,O,L,M,N,C,A,T,H,F,K,E]
   ·linarith only[L,H,F]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,N,Q,C,U,A,B,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
      ·linarith only[G,O,L,N,Q,C,U,A,B,T,H,K,E]
      ·linarith only[G,O,L,V,M,N,Q,P,C,U,A,B,H,E]
     ·linarith only[G,O,L,M,N,Q,C,A,T,H,K,E]
   ·obtain V|V:=lt_or_ge ((r-e)/2) 0
    ·linarith only[V,P,K,f]
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·linarith only[G,O,L,M,Q,C,U,A,B,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
      ·linarith only[G,O,L,Q,C,U,A,B,T,H,F,K,E]
      ·linarith only[G,O,L,V,M,Q,P,C,U,A,B,H,F,E]
     ·linarith only[G,O,L,M,Q,C,A,T,H,F,K,E]
private theorem Q75F5951x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund):0≤Q75F5951.value i v k r e g c x D+901*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have S:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 linarith only[S,G,A,F,H,N,O,B,P,Q,K,L,M]
private theorem Q75F5951x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (F:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75F5951.value i v k r e g c x D+901*fund:=by
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - U C;omega
 suffices ans:0≤(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have M:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 ·obtain A|A|A:=A
  ·obtain B|B:=B
   ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,S,G]
   ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,W,G]
  ·linarith only[C,A,E]
  ·linarith only[M,V,C,F,H,K,A,T,L,O,E,S,G]
 ·obtain P|P:=P
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·linarith only[M,C,F,N,H,K,Q,A,L,O,B,S,G]
    ·linarith only[M,C,F,N,H,K,Q,A,T,L,O,B,G]
   ·linarith only[C,P,A]
   ·linarith only[M,V,C,F,H,K,P,A,T,L,O,S,G]
  ·obtain B|B:=B
   ·linarith only[M,C,F,N,H,K,P,Q,L,B,E,S,G]
   ·linarith only[M,C,F,N,H,K,P,Q,L,B,E,W,G]
 ·linarith only[M,C,F,N,H,U,K,L,O,j,E,G,l,b]
 ·linarith only[M,C,F,N,H,U,K,T,L,O,E,G,b]
private theorem Q75F5951x3 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (K:0≤fund) (q:8*k-4*w-34-31*i≤fund):0≤Q75F5951.value i v k r e g c x D+901*fund:=by
 obtain ⟨N,m,b,Q,s,t,u,E,L,U,F,M,P⟩:=o
 obtain ⟨V,d,O,S,y,C,z,Ua,Ub,Uc,A,G,j,n,f⟩:=p
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0≤(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_pos hg]
  linarith only[ans]
 by_contra! hn
 have H:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 ·linarith only[H,B,K,N,F,M,S,C,G,j,n,Q,E,L]
 ·linarith only[H,B,K,N,F,V,C,G,j,n,Q,E,L,U]
 ·obtain W|W:=lt_or_ge ((r-e)/2) 23
  ·obtain T|T:=lt_or_ge e 1
   ·linarith only[B,W,T,m,P,V,C,b,G,E,L]
   ·obtain l|l:=lt_or_ge ((r-e)/2) 22
    ·linarith only[B,l,m,P,V,C,b,G,s,E,L]
    ·obtain A|A|A|A:=A
     ·linarith only[H,B,W,T,K,F,M,P,S,C,b,A,G,E,L]
     ·linarith only[H,T,l,K,N,F,P,A,G,j,n,E,L,U]
     ·linarith only[H,B,T,K,N,F,M,V,d,A,G,E,L,U]
     ·obtain f|f:=f
      ·obtain O|O:=O
       ·linarith only[H,B,W,T,K,F,M,P,O,S,C,b,G,E,L]
       ·linarith only[H,B,T,l,K,N,F,M,P,O,S,A,f,E]
      ·linarith only[H,B,W,T,K,F,M,P,V,C,b,G,f,E,U]
  ·obtain A|A|A|A:=A
   ·linarith only[H,B,K,N,F,M,d,S,C,A,G,Q,E,L]
   ·linarith only[H,B,W,K,N,F,P,d,C,A,G,Q,E,L,U]
   ·linarith only[H,B,K,N,F,M,V,d,A,G,Q,E,L,U]
   ·obtain O|O:=O
    ·linarith only[H,B,K,N,F,M,d,O,S,C,G,Q,E,L]
    ·linarith only[H,B,W,K,N,F,M,P,d,O,S,A,Q,E]
 ·linarith only[H,q,B,m,F,M,S,C,b,G,j,Q,L,U]
theorem Q75F5951good (height:h=16):Q75F5951.Good72 901 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F5951x0 base cur height pos floor
 ·exact Q75F5951x1 base cur height pos floor
 ·exact Q75F5951x2 base cur height pos floor
 ·exact Q75F5951x3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
section ProofsTEdgePart0x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8j {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=16)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyC (uB9K (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyC] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 32≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 left;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux7 0 (uB74 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux7] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8q {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y)):up6 x db dp fund:=by
 have ext74:=uCCV ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyD (uB9R (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyD] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F1057 0 (Q75F1057good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F1057] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E1150 105 (Q75E1150good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E1150] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxp (uBUT (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxp] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (uApZ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxo (uBUS (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxo] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (uApa (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8r {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ 18624≤y)):up6 x db dp fund:=by
 have ext74:=uCCb ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyK (uB9S (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyK] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F1095 0 (Q75F1095good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F1095] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E1188 17740 (Q75E1188good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E1188] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (uApZ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (uApa (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8s {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ y≤2560)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyL (uB9T (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyL] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee high
 right;right;right;left;refine ⟨?_,?_⟩
 ·have sharper:=ac.extra75 (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 20*m≤40+11*y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E1089 0 (Q75E1089good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E1089] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund,tip]
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart0x70

section ProofsTEdgePart3x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8m {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤y-1016)):up6 x db dp fund:=by
 have ext74:=uCCY ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyG (uB9N (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyG] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F878 1378 (Q75F878good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F878] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E850 138 (Q75E850good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E850] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux9 1 (uB8I (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux9] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (uApX (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxj (uBUN (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxj] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (uApY (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyT 1 (uB9j (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyT] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8n {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 4096≤y)):up6 x db dp fund:=by
 have ext74:=uCCZ ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyH (uB9O (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyH] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E887 13826 (Q75E887good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E887] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨⟨by linarith only[low,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (uApX (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (uApY (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyU 2 (uB9o (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyU] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8o {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y)):up6 x db dp fund:=by
 have ext74:=uCCa ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyI (uB9P (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyI] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2048≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤2048 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F954 8394 (Q75F954good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F954] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E773 0 (Q75E773good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E773] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E924 138 (Q75E924good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E924] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxk (uBUO (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxk] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2048≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2048 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyV 1 (uB9t (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyV] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8p {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(1024≤H ∧ 4096≤y)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyJ (uB9Q (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyJ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E961 13749 (Q75E961good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E961] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyA 3 (uB8N (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyA] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxl (uBUP (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxl] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxm (uBUQ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxm] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxn (uBUR (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxn] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart3x70

section ProofsTEdgePart1x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8t {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 2560≤y ∧ y≤9344 ∧ 20*m≤0+11*y)):up6 x db dp fund:=by
 have ext74:=uCCc ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyM (uB9U (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyM] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E532 94 (Q75E532good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E532] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8u {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 9472≤y ∧ y≤11904 ∧ 25*m≤0+13*y)):up6 x db dp fund:=by
 have ext74:=uCCd ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyN (uB9V (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyN] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·have limit:=(ac.extra75 hh).2
  have cap:=(Int.cast_le (R:=ℚ).mpr limit)
  push_cast at cap
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F5951 901 (Q75F5951good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F5951] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E572 94 (Q75E572good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E572] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (uAuE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8v {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 12032≤y ∧ y≤14208 ∧ 255*m≤13056+128*y)):up6 x db dp fund:=by
 have ext74:=uCCe ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyO (uB9W (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyO] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·have sharper:=ac.extra75 (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 3*m≤4550+y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E614 9118 (Q75E614good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E614] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund,tip]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (uAuE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (uApb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyW 1 (uB9y (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyW] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8w {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 14336≤y)):up6 x db dp fund:=by
 have ext74:=uCCf ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,ur7] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 14336≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·unfold EdgeWide64Price76
  by_cases wide:17280≤y
  ·left
   have wide:=Int.cast_le (R:=ℚ).mpr wide
   push_cast at wide
   linarith only[yd,wide]
  ·right
   have limit:=ac.extra76wide hh yl (by omega)
   have cap:=(Int.cast_le (R:=ℚ).mpr limit)
   push_cast at cap
   obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F5951 901 (Q75F5951good (by omega))
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
   simp only[EdgeRate70.due,Q75F5951] at pay
   have cv76:=Int.cast_le (R:=ℚ).mpr pay
   have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
   push_cast at cv76 dh76
   linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨?_,?_⟩
 ·have sharper:=ac.extra75 (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 3*m≤4550+y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E651 146 (Q75E651good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E651] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund,tip]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (uApb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 14336≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyX 2 (uB93 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyX] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart1x70

section ProofsTEdgePart2x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8x {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 ∧ 256≤y ∧ y≤8192 ∧ 5*m≤400+2*y)):up6 x db dp fund:=by
 have ext74:=uCCg ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyP (uB9X (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyP] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·unfold EdgeLow128Price76
  rcases ac.extra76low hh yh with lo|⟨nl,nu,cap⟩|⟨nl,nu,cap⟩|⟨nl,nu,cap⟩|⟨nl,cap⟩
  ·left
   have lo := Int.cast_le (R:=ℚ).mpr lo
   push_cast at lo
   linarith only[yd,lo]
  ·right;left;refine ⟨?_,?_,?_⟩
   ·have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   ·have nu := Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   ·have cap:=(Int.cast_le (R:=ℚ).mpr cap)
    push_cast at cap
    obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F2291 144 (Q75F2291good (by omega))
    obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
    simp only[EdgeRate70.due,Q75F2291] at pay
    have cv76:=Int.cast_le (R:=ℚ).mpr pay
    have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
    push_cast at cv76 dh76
    linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
  ·right;right;left;refine ⟨?_,?_,?_⟩
   ·have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   ·have nu := Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   ·have cap:=(Int.cast_le (R:=ℚ).mpr cap)
    push_cast at cap
    obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F2292 144 (Q75F2292good (by omega))
    obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
    simp only[EdgeRate70.due,Q75F2292] at pay
    have cv76:=Int.cast_le (R:=ℚ).mpr pay
    have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
    push_cast at cv76 dh76
    linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
  ·right;right;right;left;refine ⟨?_,?_,?_⟩
   ·have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   ·have nu := Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   ·have cap:=(Int.cast_le (R:=ℚ).mpr cap)
    push_cast at cap
    obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F2293 1439 (Q75F2293good (by omega))
    obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
    simp only[EdgeRate70.due,Q75F2293] at pay
    have cv76:=Int.cast_le (R:=ℚ).mpr pay
    have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
    push_cast at cv76 dh76
    linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
  ·right;right;right;right;refine ⟨?_,?_⟩
   ·have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   ·have cap:=(Int.cast_le (R:=ℚ).mpr cap)
    push_cast at cap
    obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F2293 1439 (Q75F2293good (by omega))
    obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
    simp only[EdgeRate70.due,Q75F2293] at pay
    have cv76:=Int.cast_le (R:=ℚ).mpr pay
    have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
    push_cast at cv76 dh76
    linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E210 144 (Q75E210good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E210] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyB 1 (uB8a (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyB] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (uAuF (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxq (uBUU (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxq] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (uApc (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (uApd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (uApe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyY 1 (uB98 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyY] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8y {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 ∧ 8448≤y)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyQ (uB9Y (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyQ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F105 0 (Q75F105good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F105] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·unfold EdgeMid128Price76
  by_cases wide:9472≤y
  ·left
   have wide:=Int.cast_le (R:=ℚ).mpr wide
   push_cast at wide
   linarith only[yd,wide]
  ·right
   have cap:=ac.extra76mid hh yl (by omega)
   obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F2293 1439 (Q75F2293good (by omega))
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
   simp only[EdgeRate70.due,Q75F2293] at pay
   have cv76:=Int.cast_le (R:=ℚ).mpr pay
   have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
   push_cast at cv76 dh76
   linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E249 1423 (Q75E249good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E249] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (uAuF (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (uApc (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxr (uBUV (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxr] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (uApd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (uApe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyZ 3 (uCAD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyZ] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8k {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 512≤y ∧ y≤3584 ∧ 3*m≤0+1*y)):up6 x db dp fund:=by
 have ext74:=uCCW ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyE (uB9L (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyE] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E290 141 (Q75E290good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E290] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux8 0 (uB79 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux8] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (uAuD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxg (uBUK (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxg] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxh (uBUL (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxh] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyR 1 (uB9Z (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyR] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8l {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 4096≤y)):up6 x db dp fund:=by
 have ext74:=uCCX ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyF (uB9M (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyF] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F183 0 (Q75F183good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F183] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·unfold EdgeHigh256Price76
  by_cases wide:4609≤y
  ·left
   have wide:=Int.cast_le (R:=ℚ).mpr wide
   push_cast at wide
   linarith only[yd,wide]
  ·right
   have limit:=ac.extra76high hh yl (by omega)
   have cap:=(Int.cast_le (R:=ℚ).mpr limit)
   push_cast at cap
   obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F3481 141 (Q75F3481good (by omega))
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
   simp only[EdgeRate70.due,Q75F3481] at pay
   have cv76:=Int.cast_le (R:=ℚ).mpr pay
   have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
   push_cast at cv76 dh76
   linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (uAuD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxi (uBUM (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxi] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyS 2 (uB9e (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyS] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart2x70
