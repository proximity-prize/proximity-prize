import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.LiftJetPrice73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500
theorem uDbN:SoloRules70 16 ⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨U,un,l,Q,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,I,F,E,d,O,f,P,g,_,S,j,_,_,_,_,_,_,_,x⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,m⟩|⟨A,B,C,m,o⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[D,O,d,E,I,U,Q,erz,A,B,C,m]
  ·linarith only[D,P,O,S,x,E,f,j,U,l,B,C,m,o]
  ·linarith only[D,F,g,O,d,E,I,U,Q,erz,A,B]
  ·linarith only[D,F,g,P,O,S,E,f,j,U,l,A,B,C]
  ·linarith only[D,F,g,O,d,E,I,j,U,l,erz,A,B]
  ·obtain K|K:=h.byR74 1
   ·linarith only[d,ez,kwz,A,K]
   ·rcases h.vCases with N|⟨N,B0,C0,D0,E0,s⟩
    ·rcases h.ucJ with ⟨R,J⟩|⟨R,J⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩
     ·linarith only[D,F,P,O,E,f,I,uk,A,B,C,K,N,R]
     ·obtain n|n:=step53 w 0
      ·linarith only[D,F,O,E,I,Q,A,B,C,K,N,n]
      ·linarith only[D,F,P,O,d,E,f,I,Q,A,B,C,n]
     ·linarith only[D,F,P,S,E,I,Q,az,A,B,C,K,N,J]
     ·linarith only[D,F,P,S,E,I,Q,az,A,B,C,K,N,J]
     ·linarith only[D,F,P,S,E,I,Q,az,A,B,C,K,N,J]
     ·linarith only[D,F,P,S,E,I,Q,az,A,B,C,K,N,J]
     ·linarith only[D,F,P,S,E,I,Q,az,A,B,C,K,N,J]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv N
     linarith only[D,F,O,E,I,j,kz,A,B,C,K,N,s,ve]
  ·linarith only[D,F,g,P,O,S,x,E,j,l,kwz,A,B,C]
  ·linarith only[D,F,g,P,O,E,f,I,Q,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,o,U,V,uv,s,uk,ur,ue,yn,ya,ay,j,rb⟩,R,C,O,K,n,N,D,E,F,_,P,S,_,_,_,_,g,_,_,C0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,I⟩|⟨B,I,J⟩|⟨B,I,J⟩|⟨B,I⟩
  ·rcases hf with A|A
   ·linarith only[R,O,F,E,N,P,C0,K,D,C,S,U,hg,I,A]
   ·linarith only[R,O,F,E,N,n,K,D,C,S,o,s,hg,B,I,A]
  ·rcases hf with A|A
   ·linarith only[R,O,F,E,N,P,K,D,C,S,U,hg,B,J,A]
   ·obtain d|d:=step53 r 17
    ·linarith only[R,O,F,E,n,P,g,D,C,V,hg,I,J,A,d]
    ·rcases h.bucket hg with Q|⟨Q,W⟩|⟨Q,W⟩|⟨Q,W⟩
     ·rcases h.vCases with f|⟨f,l,x,A0,B0,m⟩
      ·linarith only[R,O,F,E,N,g,K,D,C,V,J,A,d,Q,f]
      ·linarith only[R,O,F,E,N,K,D,C,S,hg,I,J,A,f,l,m]
     ·linarith only[O,F,E,N,P,K,D,C,S,U,gr,B,J,Q,W]
     ·linarith only[O,F,E,N,P,K,D,C,S,U,j,gr,B,J,Q]
     ·linarith only[O,F,E,N,P,K,D,C,S,U,gr,B,J,Q,W]
  ·rcases hf with A|A
   ·linarith only[R,F,E,N,P,K,D,C,V,her,B,I,J,A]
   ·linarith only[R,F,E,N,P,g,K,D,C,V,her,B,I,J,A]
  ·linarith only[O,F,E,N,P,K,D,C,V,j,gr,hw,B,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,un,n,S,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,W,B,_,C,A0,F,E,I,_,_,d,f,L0,_,V0,W0,D0,_,E0,o⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=V0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨Q,P⟩|⟨Q,P,U,j⟩|⟨Q,P,U,j⟩|⟨Q,P,U⟩
   ·rcases nu with A|A
    ·linarith only[W,I,F,A0,D0,C,E,B,f,n,hg,hk,hL,hX,Q,P,A]
    ·linarith only[W,I,F,d,o,C,E,B,f,n,hg,hL,hX,Q,P,A]
   ·rcases nu with A|A
    ·linarith only[W,I,F,A0,D0,C,E,B,f,n,hg,hk,Q,P,U,j,A]
    ·linarith only[W,I,F,d,o,C,E,B,f,n,hg,Q,P,U,j,A]
   ·rcases nu with A|A
    ·linarith only[W,I,F,A0,D0,C,E,B,f,n,hg,hk,Q,P,U,j,A]
    ·obtain R|R:=step53 e 0
     ·linarith only[W,F,d,C,E,B,S,hg,hk,Q,P,U,j,A,R]
     ·obtain D|D:=step53 k 1
      ·linarith only[A0,d,L0,E,hg,hk,Q,A,D]
      ·obtain J|J:=h.byR74 3
       ·linarith only[W,I,d,C,B,S,hg,hk,Q,P,U,j,A,D,J]
       ·rcases h.vCases with V|⟨V,N0,O0,P0,Q0,F0⟩
        ·linarith only[W,I,F,C,E,B,S,hk,O,P,U,j,J,V]
        ·have vr:=hv V
         obtain N|N:=step53 k 4
         ·linarith only[d,L0,E,hk,R,J,V,N]
         ·linarith only[W,I,F,C,B,f,hk,O,P,U,j,J,V,F0,N]
   ·rcases nu with A|A
    ·linarith only[W,I,F,d,C,E,B,f,s,av,hk,xmu,O,Q,P,U,A]
    ·rcases uca nuq with R|⟨R,g⟩
     ·linarith only[W,I,F,d,C,E,B,W0,f,av,hk,O,Q,P,U,A,R]
     ·obtain D|D:=step53 r 0
      ·linarith only[W,F,o,C,E,B,s,S,ie,O,Q,P,U,D]
      ·obtain J|J:=step53 e 0
       ·linarith only[W,F,d,C,E,B,S,hk,O,Q,P,U,D,J]
       ·obtain V|V:=step53 k 0
        ·obtain N|N:=step53 i 0
         ·linarith only[E0,hk,D,V,N]
         ·linarith only[W,I,d,C,E,B,f,n,hk,O,Q,P,U,D,N]
        ·rcases h.vCases with N|⟨N,R0,S0,T0,U0,G0⟩
         ·linarith only[W,I,F,C,B,S,hk,O,Q,P,U,D,V,N]
         ·have vr:=hv N
          obtain K|K:=h.byR74 0
          ·linarith only[I,vr,K]
          ·linarith only[W,I,F,C,E,B,f,hk,O,Q,P,U,N,G0,K]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[I,F,A0,C,E,B,f,un,av,l,hk,hL,lmu,xmu,O,y,A]
   ·rcases h.bucket hg with R|⟨R,g⟩|⟨R,g⟩|⟨R,g⟩
    ·clear * - O R;omega
    ·rcases uca nuq with D|⟨D,x⟩
     ·linarith only[I,F,d,o,C,E,B,S,lmu,xmu,O,y,A,g,D]
     ·obtain J|J:=step53 r 0
      ·linarith only[F,o,C,E,B,s,S,ie,xmu,O,y,A,g,D,J]
      ·obtain V|V:=step53 e 0
       ·linarith only[F,d,C,E,B,S,hk,xmu,O,y,A,g,D,J,V]
       ·obtain N|N:=step53 k 0
        ·obtain K|K:=step53 i 0
         ·linarith only[E0,hk,J,N,K]
         ·linarith only[I,d,C,E,B,S,hk,xmu,O,y,A,g,D,J,K]
        ·rcases h.vCases with K|⟨K,H0,I0,J0,K0,B0⟩
         ·linarith only[I,F,C,B,S,hk,xmu,O,y,g,D,x,J,N,K]
         ·have vr:=hv K
          obtain m|m:=h.byR74 0
          ·linarith only[I,vr,m]
          ·linarith only[I,F,C,E,B,f,hk,xmu,O,y,A,g,D,K,B0,m]
    ·rcases uca nuq with D|⟨D,x⟩
     ·linarith only[I,F,d,C,E,B,S,l,hk,lmu,xmu,y,A,R,D]
     ·obtain J|J:=step53 r 0
      ·linarith only[F,o,C,E,B,s,S,l,ie,xmu,y,A,R,D,J]
      ·obtain V|V:=step53 e 0
       ·linarith only[F,d,C,E,B,S,l,hk,xmu,y,A,R,D,J,V]
       ·obtain N|N:=step53 k 0
        ·obtain K|K:=step53 i 0
         ·linarith only[E0,hk,J,N,K]
         ·linarith only[I,d,C,E,B,S,l,hk,xmu,y,A,R,D,J,K]
        ·rcases h.vCases with K|⟨K,H0,I0,J0,K0,B0⟩
         ·linarith only[I,F,C,B,S,l,hk,xmu,y,R,D,x,J,N,K]
         ·have vr:=hv K
          obtain m|m:=h.byR74 0
          ·linarith only[I,vr,m]
          ·linarith only[I,F,C,E,B,f,l,hk,xmu,y,R,D,x,K,B0,m]
    ·linarith only[I,F,C,E,B,s,S,l,hk,rv,lmu,xmu,y,A,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,j,Q,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,E,V,I,g,P,W,F,N,_,S,f,C0,_,_,_,O,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,l⟩|⟨C,l⟩|⟨C,l⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,o⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,o⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[g,S,O,C0,W,hg,hw,high.eq,A]
   ·linarith only[g,S,O,C0,W,hg,hw,high.eq,A]
   ·linarith only[J,N,F,g,S,O,W,E,f,j,hg,hw,high.eq,A,B,D]
   ·linarith only[J,V,N,F,P,g,I,W,E,Q,hg,la,high.eq,A,B]
   ·linarith only[J,F,P,g,O,I,W,E,f,j,hg,high.eq,A,B,D,o]
   ·obtain K|K:=h.byR74 5
    ·linarith only[J,V,F,g,O,E,Q,hg,la,high.eq,A,B,D,K]
    ·rcases h.vCases with R|⟨R,U,m,n,s,x⟩
     ·linarith only[J,V,F,P,I,W,E,Q,C,A,B,D,K,R]
     ·linarith only[J,V,P,I,E,f,ie,high.eq,C,A,B,D,K,R,U,x]
   ·rcases h.vCases with K|⟨K,A0,F0,G0,H0,B0⟩
    ·rcases h.ubv high with ⟨R,U⟩|⟨R,U,m,n⟩|⟨R,U,m,n⟩|⟨R,U,m,n,s⟩|⟨R,U,m,n,s⟩
     ·linarith only[J,N,F,P,O,I,E,av,lm,high.eq,C,A,B,D,K,R]
     ·obtain d|d:=step53 k 13
      ·linarith only[J,N,F,O,I,E,Q,lm,high.eq,C,A,B,D,K,d]
      ·linarith only[J,N,F,P,O,I,E,Q,high.eq,C,A,B,D,K,d]
     ·obtain d|d:=step53 k 13
      ·linarith only[J,N,F,O,I,E,Q,lm,high.eq,C,A,B,D,K,d]
      ·linarith only[J,N,F,P,O,I,E,Q,high.eq,C,A,B,D,K,d]
     ·linarith only[J,N,F,S,I,E,Q,lm,high.eq,C,A,B,D,K,U]
     ·linarith only[J,N,F,S,I,E,Q,lm,high.eq,C,A,B,D,K,U]
    ·linarith only[J,N,F,P,I,E,f,high.eq,high.w2,C,A,B,D,K,A0,B0]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[J,V,N,F,P,S,O,I,E,Q,lm,high.eq,C,A,B]
    ·linarith only[J,V,N,F,P,S,O,I,E,f,j,lm,high.eq,C,B,ge8]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[V,N,F,P,S,O,I,W,E,Q,lm,high.eq,C,l,y]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[V,N,F,P,S,O,I,W,E,f,j,cm,lm,high.eq,C,y]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[V,N,F,P,S,O,I,W,E,f,j,lm,high.eq,C,l,y]
theorem uDbO:SoloRules70 16 ⟨1484949120,774731456,-733509312,261316896,344888736,-606205632,-20892960,0,147444129,469936704,0,161997888,-345570684,84253788,23202330,0,21063447⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[J,s,D,N,E,F,P,ezr,erz,A,B,Q]
  ·linarith only[J,s,D,E,F,P,ezr,erz,A,B,Q,V]
  ·linarith only[g,s,D,N,I,E,F,P,ezr,erz,A,B]
  ·linarith only[l,s,x,ya,D,I,E,F,U,P,ez,erz,ar,A,B,C]
  ·linarith only[m,s,x,ya,D,N,I,E,F,W,P,ezr,erz,ar,A,B]
  ·obtain R|R:=h.byR74 1
   ·linarith only[K,l,D,N,I,E,U,W,P,ez,kwz,A,C,R]
   ·linarith only[K,D,N,I,E,F,W,ez,kz,kwz,A,C,R]
  ·linarith only[l,m,D,I,E,F,U,W,P,ez,kwz,ar,A,B,C]
  ·linarith only[l,D,N,I,E,F,U,W,P,ez,erz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[ie,hg,U,V,D,K,E,F,N,P,l,her,A,C]
   ·linarith only[ie,hg,W,d,V,D,K,E,F,N,P,R,l,her,A,C]
  ·rcases hf with C|C
   ·linarith only[ie,n,V,D,K,E,F,N,P,R,l,her,B,J,C]
   ·linarith only[ie,U,n,d,V,Q,D,K,E,F,N,R,her,B,J,C]
  ·linarith only[ie,n,s,V,D,E,F,N,g,R,gr,her,B,A,J]
  ·linarith only[ie,U,n,V,D,K,E,F,N,g,R,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=A0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·linarith only[hk,hg,av,ue,N,C,D,J,E,U,V,B0,rv,lmu,K,B,A]
    ·linarith only[hk,hg,uv,ue,N,C,D,J,E,U,V,rv,lmu,K,B,A]
   ·rcases nu with A|A
    ·linarith only[hk,hg,av,ue,N,C,D,J,E,U,V,B0,lmu,K,B,O,A]
    ·linarith only[hk,hg,uv,ue,l,C,D,J,E,U,V,rv,lmu,K,O,A]
   ·rcases nu with A|A
    ·linarith only[hk,hg,av,ue,l,C,D,J,E,U,V,B0,rv,lmu,K,O,A]
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·linarith only[hk,hg,W,d,N,C,D,E,U,Q,V,lmu,K,O,A,S]
       ·linarith only[hk,hg,d,l,C,D,E,U,Q,lmu,K,O,A,I,S]
      ·linarith only[hk,hg,d,l,C,D,x,E,U,lmu,K,O,A,P,I]
     ·obtain I|I:=step53 e 0
      ·linarith only[ie,hk,hg,d,N,C,D,J,lmu,K,O,A,P,I]
      ·obtain S|S:=h.byR74 3
       ·linarith only[hk,hg,d,N,C,D,E,U,Q,lmu,K,O,A,P,S]
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·linarith only[hk,d,ue,l,C,D,J,E,V,lmu,R,O,A,I,S,f]
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·linarith only[hk,N,C,D,J,E,V,R,B,O,I,S,f,o,m]
          ·linarith only[hk,l,C,D,J,V,lmu,R,B,O,A,I,S,f,o,m]
         ·linarith only[hk,ue,N,D,J,E,V,lmu,R,O,A,I,S,f,o,s]
   ·linarith only[hk,ur,ue,N,C,D,J,E,V,A0,rv,R,K,F]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[hk,hL,av,ue,N,C,D,J,E,U,V,B0,rv,lmu,R,y,A]
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear * - R P;omega
    ·linarith only[hk,hL,uv,ur,ue,C,D,J,E,V,rv,lmu,R,y,A,g]
    ·rcases uca nuq with I|⟨I,C0⟩
     ·linarith only[hk,uv,ue,C,D,J,E,U,V,rv,lmu,y,A,P,g,I]
     ·linarith only[hk,ur,ue,C,D,J,E,V,rv,y,A,P,g,I,C0]
    ·linarith only[hk,uv,ur,ue,l,N,C,D,J,E,V,rv,lmu,y,A,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[d,n,ur,cm,E,K,N,P0,P,hg,hw,la,A,B,x,high.eq]
   ·linarith only[d,n,ur,cm,E,V,K,N,P0,P,Q,hg,la,A,D,high.eq]
   ·linarith only[d,uv,ur,F,E,K,N,g,P,Q,hg,la,A,B,D,high.eq]
   ·linarith only[W,n,ur,cm,E,V,K,N,P0,P,hg,hw,la,A,B,high.eq]
   ·linarith only[uv,ur,F,E,K,N,g,P,hw,la,C,A,B,x,high.eq,high.w2]
   ·obtain R|R:=h.byR74 5
    ·linarith only[d,cm,E,V,l,I,A0,Q,hg,la,A,D,R,high.eq]
    ·obtain O|O:=step53 k 10
     ·linarith only[d,cm,E,V,K,N,g,P0,la,C,A,D,R,O,high.eq]
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·linarith only[d,cm,E,V,K,N,P0,C,A,D,R,O,f]
      ·linarith only[cm,E,V,K,N,g,P,ie,C,A,D,R,f,C0,D0,high.eq]
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·linarith only[uv,n,ue,F,E,K,N,I,C,A,B,D,R,high.eq,high.w2,high.w5]
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·linarith only[un,n,F,E,K,N,P,lm,C,A,B,D,O,S,high.eq,high.w2]
       ·linarith only[un,n,F,E,K,N,P,hg,A,B,D,o,O,S,high.eq]
      ·obtain S|S:=step53 k 13
       ·linarith only[un,n,F,E,K,N,P,lm,C,A,B,D,O,S,high.eq,high.w2]
       ·linarith only[un,n,F,E,K,N,P,hg,A,B,D,o,O,S,high.eq]
     ·linarith only[d,n,F,E,K,N,P,C,A,B,D,j,O,high.eq,high.w2,high.w5]
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·linarith only[d,n,F,E,N,P,lm,C,A,B,D,j,O,f,high.eq,high.w2]
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·linarith only[d,F,E,N,I,Q,C,A,B,D,O,f,S,high.eq]
       ·linarith only[F,E,N,I,P,C,A,B,D,O,S,F0,G0,high.eq,high.w2,high.w5]
     ·linarith only[d,n,F,E,K,N,I,P,C,A,B,D,O,high.eq,high.w2,high.w5]
    ·linarith only[d,F,E,K,N,P0,ie,lm,C,A,B,D,j,high.eq,high.w2]
    ·linarith only[d,F,E,K,N,P0,ie,lm,C,A,B,D,j,high.eq,high.w2]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[d,cm,E,V,K,N,I,Q,la,C,A,B,high.eq,high.w2,high.w5]
    ·linarith only[uv,n,cm,E,V,K,N,I,P,hg,la,B,ge8,high.eq,high.w2,high.w5]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[d,ur,E,V,K,N,P0,P,hw,la,C,m,y,high.eq,high.w2,high.w5]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[uv,ur,cm,E,V,K,N,I,P,Q,hw,la,C,y,high.eq,high.w2]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[d,ur,cm,E,V,K,N,g,P,hw,la,m,y,high.eq,high.w2,high.w5]

theorem uTiny76:SoloRules70 16 ⟨11042778240,9240748160,-8749038912,3007137696,4223508000,-4374519456,-304092576,0,1884740445,6486560800,0,1959707712,-4084132236,1076994540,213287154,0,269248635⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[K,D,N,E,F,P,ezr,erz,kwz,A,B,Q]
  ·linarith only[s,D,E,F,U,P,ezr,erz,kwz,A,B,Q,V]
  ·linarith only[g,o,D,N,I,E,F,P,ezr,erz,A,B]
  ·linarith only[m,s,x,ya,D,I,E,F,U,P,ez,erz,ar,A,B,C]
  ·linarith only[l,m,x,ya,D,N,I,E,F,W,P,ezr,erz,ar,A,B]
  ·obtain R|R:=h.byR74 1
   ·linarith only[K,l,D,N,I,E,U,W,P,ez,kwz,A,C,R]
   ·linarith only[K,l,x,ya,D,N,I,E,F,W,P,kz,ar,A,C,R]
  ·linarith only[l,s,x,ya,D,I,E,F,W,P,kz,kwz,ar,A,B,C]
  ·linarith only[l,x,ya,D,N,I,E,F,U,W,P,ez,kwz,ar,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[ie,hg,n,o,V,D,K,E,F,N,R,l,her,A,C]
   ·linarith only[ie,n,d,s,V,Q,D,K,E,F,N,g,R,her,A,C]
  ·rcases hf with C|C
   ·linarith only[ie,n,o,V,Q,D,K,E,F,N,R,her,B,J,C]
   ·linarith only[ie,d,s,V,Q,D,K,E,F,N,g,R,her,A,J,C]
  ·linarith only[ie,n,s,Q,D,E,F,N,g,R,gr,her,B,A,J]
  ·linarith only[ie,n,s,V,D,K,E,F,N,g,R,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=A0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,ur,N,C,D,J,E,V,B0,n,lmu,K,B,A]
    ·linarith only[ie,hk,hg,uv,ur,N,C,D,J,E,V,rv,lmu,K,B,A]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,W,uk,ur,l,C,D,J,E,V,B0,lmu,K,O,A]
    ·linarith only[ie,hk,hg,uv,ur,l,C,D,J,E,V,rv,lmu,K,O,A]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,ur,l,C,D,J,E,V,B0,n,lmu,K,O,A]
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·linarith only[ie,hk,hg,d,ur,N,C,D,J,E,V,lmu,K,O,A,S]
       ·linarith only[ie,hk,hg,d,uk,l,C,D,J,E,V,lmu,K,O,A,P]
      ·linarith only[ie,hk,hg,d,uv,N,C,D,J,E,V,lmu,K,O,A,P]
     ·obtain I|I:=step53 e 0
      ·linarith only[ie,hk,hg,d,N,C,D,J,lmu,K,O,A,P,I]
      ·obtain S|S:=h.byR74 3
       ·linarith only[hk,hg,d,uv,l,C,D,E,U,Q,V,lmu,K,O,A,S]
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·linarith only[hk,d,ue,l,C,D,J,E,V,lmu,R,O,A,I,S,f]
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·linarith only[hk,N,C,D,J,E,V,lmu,R,K,O,A,I,S,f,o]
          ·linarith only[hk,ue,N,C,D,J,E,V,lmu,R,O,A,I,S,f,o]
         ·linarith only[hk,ue,N,C,D,J,E,V,lmu,R,O,A,I,S,f,o]
   ·linarith only[ie,hk,ur,N,C,D,J,E,V,n,rv,R,K,F]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[ie,hk,hL,av,N,C,D,J,E,V,B0,n,rv,lmu,R,y,A]
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear * - R P;omega
    ·linarith only[ie,hk,hL,uv,uk,C,D,J,E,V,rv,lmu,R,y,A,g]
    ·rcases uca nuq with I|⟨I,C0⟩
     ·linarith only[ie,hk,hL,d,uv,C,D,J,E,V,lmu,y,A,P,g,I]
     ·linarith only[ie,hk,ur,C,D,J,E,V,A0,rv,y,A,P,g,I]
    ·linarith only[ie,hk,ur,l,N,C,D,J,E,V,A0,rv,lmu,y,A,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[n,uk,cm,E,N,g,P0,P,Q,hg,la,A,B,x,high.eq,high.w2]
   ·linarith only[d,cm,E,V,N,g,P0,A0,Q,hg,A,D,high.eq,high.w2,high.w5]
   ·linarith only[n,uk,cm,E,N,g,P0,P,A0,Q,hg,A,B,D,high.eq,high.w2]
   ·linarith only[d,cm,E,V,N,g,P0,Q,hg,la,A,B,high.eq,high.w2,high.w5]
   ·linarith only[n,ur,F,E,N,g,P0,P,Q,la,C,A,B,x,high.eq,high.w2]
   ·obtain R|R:=h.byR74 5
    ·linarith only[n,cm,E,V,l,g,P,A0,Q,hg,la,A,D,R,high.eq]
    ·obtain O|O:=step53 k 10
     ·linarith only[d,cm,E,V,N,g,P0,ie,la,C,A,D,R,O,high.eq]
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·linarith only[d,cm,E,V,K,N,P0,C,A,D,R,O,f]
      ·linarith only[cm,E,V,N,g,P,hg,ie,A,D,R,f,C0,K0,D0,high.eq]
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·linarith only[n,F,E,K,N,P0,ie,lm,C,A,B,D,R,high.eq,high.w2]
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·linarith only[un,n,F,E,K,P,lm,C,A,B,D,O,S,high.eq,high.w2]
       ·linarith only[un,n,F,E,K,N,P,hg,A,B,D,j,O,S,high.eq,high.w2]
      ·obtain S|S:=step53 k 13
       ·linarith only[un,n,F,E,K,P,lm,C,A,B,D,O,S,high.eq,high.w2]
       ·linarith only[un,n,F,E,K,N,P,hg,lm,A,B,D,O,S,high.eq,high.w2]
     ·linarith only[d,F,E,K,N,P0,ie,C,A,B,D,j,O,high.eq,high.w2]
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·linarith only[d,n,F,E,N,P,lm,C,A,B,D,j,O,f,high.eq,high.w2]
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·linarith only[d,F,E,N,Q,lm,C,A,B,D,j,O,f,S,high.eq]
       ·linarith only[F,E,N,P,la,C,A,B,D,j,O,S,F0,G0,high.eq,high.w2]
     ·linarith only[d,n,F,E,K,P0,P,C,A,B,D,j,O,high.eq,high.w2,high.w5]
    ·linarith only[d,F,E,K,N,P0,ie,lm,C,A,B,D,j,high.eq]
    ·linarith only[d,F,E,K,N,P0,ie,lm,C,A,B,D,j,high.eq]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[d,cm,E,V,K,N,P0,Q,la,C,A,B,high.eq,high.w2,high.w5]
    ·linarith only[d,n,cm,E,V,K,N,P0,P,hg,la,B,ge8,high.eq,high.w2,high.w5]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[uk,ur,E,V,N,P0,P,Q,ie,hw,la,C,m,y,high.eq,high.w2]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[d,uk,cm,E,V,N,P0,P,Q,hw,la,C,y,high.eq,high.w2,high.w5]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[n,uk,ur,cm,E,V,N,P0,P,Q,hw,la,m,y,high.eq,high.w2]

theorem uBack76:SoloRules70 16 ⟨325755738880,235527952000,-242941477504,79245342480,120315074000,-121470738752,-10267432880,0,56323390725,158153285792,6356124160,55023820560,-111430137180,32184794700,3718938270,0,8046198675⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[s,D,N,E,F,U,P,ezr,erz,kwz,A,B,Q,h.pay.pos]
  ·linarith only[s,D,E,F,P,ezr,erz,kz,kwz,A,B,Q,V,h.pay.pos]
  ·linarith only[g,o,D,N,I,E,F,P,ezr,erz,A,B,h.pay.pos]
  ·linarith only[o,s,x,ya,rb,D,I,E,U,d,P,erz,ar,A,B,C,h.pay.pos]
  ·linarith only[m,s,x,ya,rb,D,N,I,E,U,P,erz,az,ar,A,B,h.pay.pos]
  ·obtain R|R:=h.byR74 1
   ·linarith only[K,m,D,N,I,E,W,P,ez,kz,kwz,A,C,R,h.pay.pos,h.pay.floor]
   ·linarith only[K,l,x,ya,rb,D,N,I,E,U,ez,kz,A,C,R,h.pay.pos,h.pay.floor]
  ·linarith only[K,l,s,rb,D,I,E,U,W,ez,kwz,A,B,C,h.pay.pos]
  ·linarith only[l,m,rb,D,N,I,E,P,f,ez,kz,kwz,A,B,h.pay.pos,h.pay.floor]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[ie,hg,U,n,o,V,D,K,E,N,P,her,lf,A,C,h.pay.pos]
   ·linarith only[S,U,Q,D,K,E,N,g,R,j,l,her,B,A,C,h.pay.pos,h.pay.floor]
  ·rcases hf with C|C
   ·linarith only[ie,S,U,s,Q,D,K,E,N,g,her,lf,B,J,C,h.pay.pos]
   ·linarith only[U,V,Q,D,K,E,F,N,g,j,her,A,J,C,h.pay.pos,h.pay.floor]
  ·linarith only[ie,U,n,d,Q,D,E,F,R,ef,gr,her,B,A,J,h.pay.pos,h.pay.floor]
  ·linarith only[ie,hw,n,V,D,K,E,N,g,R,j,gr,her,B,A,h.pay.pos,h.pay.floor]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=A0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,uk,ur,N,C,D,E,V,B0,lmu,K,B,A,h.pay.pos,h.pay.floor]
    ·linarith only[ie,hk,hg,uv,ur,rb,N,C,D,E,Q,V,lmu,K,B,A,h.pay.pos]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,uk,N,C,D,J,E,V,B0,lmu,K,O,A,h.pay.pos,h.pay.floor]
    ·linarith only[ie,hk,hg,uv,uk,rb,N,C,D,E,V,B0,lmu,K,O,A,h.pay.pos,h.pay.floor]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,uk,ur,N,C,D,E,V,B0,lmu,K,O,A,h.pay.pos,h.pay.floor]
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·linarith only[ie,hk,hg,d,av,N,C,D,E,Q,V,lmu,K,O,A,S,h.pay.pos,h.pay.floor]
       ·linarith only[ie,hk,hg,d,av,N,C,D,E,Q,V,lmu,K,O,A,P,h.pay.pos,h.pay.floor]
      ·linarith only[ie,hk,hg,d,N,C,D,E,B0,lmu,K,O,A,P,I,h.pay.pos,h.pay.floor]
     ·obtain I|I:=step53 e 0
      ·linarith only[ie,hk,hg,d,N,C,D,J,lmu,K,O,A,P,I,h.pay.pos]
      ·obtain S|S:=h.byR74 3
       ·linarith only[hk,hg,d,uv,N,C,D,E,U,Q,V,lmu,K,O,A,S,h.pay.pos]
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·linarith only[hk,d,N,C,D,J,E,B0,lmu,R,O,A,I,S,f,h.pay.pos,h.pay.floor]
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·linarith only[hk,l,C,D,J,E,V,lmu,R,O,A,I,S,f,F0,o,h.pay.pos,h.pay.floor]
          ·linarith only[hk,l,C,D,J,E,V,lmu,R,O,A,I,S,f,F0,o,m,h.pay.floor]
         ·linarith only[hk,hg,N,D,E,V,lmu,K,O,A,I,S,f,F0,o,s,h.pay.pos,h.pay.floor]
   ·linarith only[ie,hk,ur,N,C,D,J,E,V,A0,rv,R,K,F,h.pay.pos]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[ie,hk,hL,hg,av,uk,rb,N,C,D,E,V,B0,R,y,A,h.pay.pos,h.pay.floor]
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear * - R P;omega
    ·linarith only[ie,hk,hL,d,uv,ur,rb,C,D,E,A0,lmu,R,y,A,g,h.pay.pos]
    ·rcases uca nuq with I|⟨I,C0⟩
     ·linarith only[ie,hk,uv,ur,rb,C,D,E,V,A0,lmu,y,A,P,g,I,h.pay.pos]
     ·linarith only[ie,hk,ur,C,D,J,E,V,A0,rv,y,A,P,g,I,h.pay.pos]
    ·linarith only[ie,hk,hL,uv,ur,l,rb,C,D,E,V,A0,lmu,y,A,g,h.pay.pos]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[n,uk,F,E,K,N,g,P,Q,hg,ie,A,B,x,high.eq,h.pay.pos,h.pay.floor]
   ·linarith only[d,uk,cm,E,V,K,l,g,P0,Q,hg,lb,A,D,high.eq,h.pay.pos,h.pay.floor]
   ·linarith only[n,uk,F,E,K,l,N,g,P0,P,Q,hg,A,B,D,high.eq,h.pay.pos]
   ·linarith only[d,uk,cm,E,V,g,P0,Q,hg,la,lb,A,B,high.eq,high.w2,h.pay.pos,h.pay.floor]
   ·linarith only[n,uk,F,E,K,g,P,Q,hg,ie,lb,A,B,x,high.eq,h.pay.pos,h.pay.floor]
   ·obtain R|R:=h.byR74 5
    ·linarith only[d,cm,E,V,l,A0,Q,hg,la,A,D,R,high.eq,h.pay.pos]
    ·obtain O|O:=step53 k 10
     ·linarith only[d,cm,E,V,K,N,g,P0,la,C,A,D,R,O,high.eq,h.pay.pos]
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·linarith only[d,cm,E,V,K,N,P0,C,A,D,R,O,f,h.pay.pos]
      ·linarith only[cm,E,V,K,N,g,P,hg,ie,A,D,R,f,C0,D0,high.eq,h.pay.pos]
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·linarith only[n,F,E,K,P0,Q,C,A,B,D,R,j,high.eq,high.w2,high.w5,h.pay.pos,h.pay.floor]
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·linarith only[d,F,E,K,l,lm,C,A,B,D,j,s,high.eq,high.w2]
       ·linarith only[d,n,F,E,K,P,lm,C,A,B,D,j,s,high.eq,high.w2]
      ·obtain S|S:=step53 k 13
       ·linarith only[un,n,F,E,K,N,P,C,A,B,D,j,f,high.eq,high.w2,high.w5,h.pay.floor]
       ·linarith only[un,n,F,E,K,l,N,P,C,A,B,D,j,f,high.eq,high.w2,h.pay.floor]
     ·linarith only[d,n,F,E,K,P,lm,C,A,B,D,j,s,high.eq,high.w2]
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·linarith only[d,F,E,lm,C,A,B,D,j,s,O,f,high.eq,high.w2,high.w5,h.pay.pos]
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·linarith only[d,F,E,N,lm,C,A,B,D,j,s,O,S,high.eq,high.w2,high.w5]
       ·linarith only[F,E,N,P,C,A,B,D,s,O,S,F0,G0,high.eq,high.w2,high.w5,h.pay.floor]
     ·linarith only[d,F,E,K,lm,C,A,B,D,j,s,O,high.eq,high.w2,high.w5,h.pay.pos]
    ·linarith only[d,n,F,E,K,P,ie,lm,C,A,B,D,E0,high.eq,high.w2]
    ·linarith only[d,F,E,K,ie,lm,C,A,B,D,s,E0,high.eq,high.w2,high.w5,h.pay.pos]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[W,d,cm,E,V,K,P0,Q,lb,C,A,B,high.eq,high.w2,high.w5,h.pay.pos,h.pay.floor]
    ·linarith only[d,cm,E,V,K,P0,Q,la,C,B,ge8,high.eq,high.w2,high.w5,h.pay.pos,h.pay.floor]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[W,d,uv,uk,E,V,P0,Q,la,lb,C,m,y,high.eq,high.w2,h.pay.pos,h.limit]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[W,d,uk,E,V,g,P0,Q,ie,la,lb,C,m,y,high.eq,high.w5,h.pay.pos]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[d,uk,ur,cm,E,V,P0,P,ie,la,lb,m,y,high.eq,high.w2,high.w5,h.pay.pos]

theorem uFit76:SoloRules70 16 ⟨144064,50304,-212352,53088,53088,-68928,-15840,0,21777,124800,0,18624,-46908,12444,2394,0,3111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[g,D,N,E,U,P,ezr,erz,A,B,Q]
  ·linarith only[g,D,E,U,P,ezr,erz,A,B,Q,V]
  ·linarith only[g,m,D,N,I,E,F,d,P,erz,ar,A,B]
  ·linarith only[l,x,ya,ay,D,I,E,d,P,erz,ar,A,B,C]
  ·linarith only[l,x,ya,D,N,I,E,d,P,ez,erz,kz,ar,A,B]
  ·obtain R|R:=h.byR74 1
   ·linarith only[l,n,D,N,I,E,U,W,P,ez,kwz,A,C,R]
   ·linarith only[K,D,N,I,E,F,d,ez,kz,A,C,R]
  ·linarith only[l,m,D,I,E,F,W,P,ez,kz,kwz,ar,A,B,C]
  ·linarith only[l,x,ya,D,N,I,E,U,W,P,ez,kz,kwz,ar,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[W,n,Q,D,K,E,N,g,P,R,j,l,her,A,C,h.limit]
   ·linarith only[ie,n,Q,D,K,E,F,N,g,R,j,her,B,A,C,h.limit]
  ·rcases hf with C|C
   ·linarith only[ie,W,n,Q,D,K,E,F,N,R,j,her,B,J,C,h.limit]
   ·linarith only[ie,n,Q,D,K,E,F,N,g,R,j,her,A,J,C,h.limit]
  ·linarith only[ie,n,Q,D,E,F,N,g,P,R,gr,her,B,A,J]
  ·linarith only[ie,n,V,D,K,E,F,N,g,R,j,gr,her,B,A,h.limit]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=A0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,ur,N,C,D,J,E,V,B0,rv,lmu,K,B,A]
    ·linarith only[ie,hk,hg,uv,av,N,C,D,J,E,V,rv,lmu,K,B,A,h.limit]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,uv,ur,N,C,D,J,E,V,B0,rv,lmu,K,O,A]
    ·linarith only[ie,hk,hg,un,uv,N,C,D,J,E,V,rv,lmu,K,O,A]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,uv,ur,N,C,D,J,E,V,B0,rv,lmu,K,O,A]
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·linarith only[ie,hk,hg,d,uv,N,C,D,E,Q,V,lmu,K,O,A,S]
       ·linarith only[ie,hk,hg,d,N,C,D,E,Q,lmu,K,O,A,P,I]
      ·linarith only[ie,hk,hg,d,uv,N,C,D,E,V,lmu,K,O,A,P,I]
     ·obtain I|I:=step53 e 0
      ·linarith only[ie,hk,hg,d,uv,N,C,D,J,E,V,lmu,K,O,A,I]
      ·obtain S|S:=h.byR74 3
       ·linarith only[hk,hg,d,uv,N,C,D,E,U,Q,V,lmu,K,O,A,S]
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·linarith only[hk,W,av,N,C,D,E,Q,V,lmu,R,O,A,I,S,f,h.limit]
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·linarith only[hk,N,C,D,J,E,V,lmu,R,B,O,A,I,S,f,o]
          ·linarith only[hk,N,C,D,J,E,V,lmu,R,O,A,I,S,f,o,m]
         ·linarith only[hk,N,D,E,Q,V,lmu,R,O,A,I,S,f,G0,o,s]
   ·linarith only[ie,hk,ur,N,C,D,J,E,V,n,rv,R,K,F]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[ie,hk,hL,av,ur,N,C,D,J,E,V,B0,rv,lmu,R,y,A]
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear * - R P;omega
    ·linarith only[ie,hk,hL,uv,av,C,D,J,E,V,rv,lmu,R,y,A,g,h.limit]
    ·rcases uca nuq with I|⟨I,C0⟩
     ·linarith only[ie,hk,uv,av,C,D,J,E,V,rv,lmu,y,A,P,g,I,h.limit]
     ·linarith only[ie,hk,ur,C,D,J,E,V,rv,y,A,P,g,I,C0]
    ·linarith only[ie,hk,uv,av,l,N,C,D,J,E,V,rv,lmu,y,A,g,h.limit]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[uv,F,E,K,P0,P,Q,hg,ie,hw,la,A,B,x,high.eq,h.limit]
   ·linarith only[uv,cm,E,V,K,P0,P,Q,hg,ie,hw,la,A,D,high.eq,h.limit]
   ·linarith only[d,F,E,K,N,P0,Q,hg,ie,la,A,B,D,high.eq,high.w2]
   ·linarith only[uv,n,cm,E,V,K,P0,P,hg,ie,hw,la,A,B,high.eq,h.limit]
   ·linarith only[uv,n,F,E,K,P0,U,P,hg,hw,la,A,B,x,high.eq,h.limit]
   ·obtain R|R:=h.byR74 5
    ·linarith only[d,cm,E,V,l,Q,hg,ie,la,A,D,R,high.eq]
    ·obtain O|O:=step53 k 10
     ·linarith only[d,cm,E,V,K,g,P0,ie,la,C,A,D,R,O,high.eq]
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·linarith only[d,cm,E,V,K,N,P0,C,A,D,R,O,f]
      ·linarith only[cm,E,V,K,N,g,P,ie,C,A,D,R,f,C0,D0,high.eq]
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·linarith only[uv,n,F,E,K,N,ie,lm,C,A,B,D,R,high.eq,high.w2]
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·linarith only[d,F,E,K,l,N,ie,C,A,B,D,j,O,high.eq,high.w2]
       ·linarith only[d,n,F,E,K,N,P,ie,C,A,B,D,j,S,high.eq,high.w2]
      ·obtain S|S:=step53 k 13
       ·linarith only[d,n,F,E,K,P0,P,ie,C,A,B,D,j,O,high.eq,high.w2]
       ·linarith only[d,n,F,E,K,P0,P,ie,C,A,B,D,j,O,high.eq,high.w2]
     ·linarith only[d,F,E,K,N,P0,ie,C,A,B,D,j,O,high.eq,high.w2]
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·linarith only[d,F,E,N,ie,C,A,B,D,j,O,f,high.w2,high.w5]
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·linarith only[d,F,E,N,Q,C,A,B,D,j,o,O,S,high.eq,high.w5]
       ·linarith only[F,E,N,g,P,C,A,B,D,j,O,S,F0,G0,high.eq,high.w2]
     ·linarith only[d,F,E,K,N,g,ie,C,A,B,D,j,O,high.w2]
    ·linarith only[d,F,E,K,N,ie,lm,C,A,B,D,j,o,high.eq,high.w2]
    ·linarith only[d,F,E,K,N,ie,lm,C,A,B,D,j,o,high.eq,high.w2]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[uv,n,cm,E,V,K,P0,P,ie,la,C,A,B,high.eq,high.w2,high.w5]
    ·linarith only[uv,n,cm,E,V,K,P0,P,ie,la,C,B,ge8,high.eq,high.w2,high.w5]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[uv,n,E,V,K,N,P0,P,ie,la,C,m,y,high.eq,high.w5,h.limit]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[uv,E,V,K,N,P0,P,ie,hw,la,C,m,y,high.eq,high.w2,h.limit]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[uv,cm,E,V,K,g,P0,P,ie,hw,la,m,y,high.eq,high.w2,h.limit]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
