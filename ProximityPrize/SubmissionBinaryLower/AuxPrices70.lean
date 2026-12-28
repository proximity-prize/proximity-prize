import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.LiftJetPrice73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500
theorem K4E:SoloRules70 16 ⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩:=by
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
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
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
   ·linarith only[R,F,E,N,P,K,D,C,V,a7,B,I,J,A]
   ·linarith only[R,F,E,N,P,g,K,D,C,V,a7,B,I,J,A]
  ·linarith only[O,F,E,N,P,K,D,C,V,j,gr,hw,B,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,un,n,S,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,W,B,_,C,A0,F,E,I,_,_,d,f,L0,_,V0,W0,D0,_,E0,o⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=V0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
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
  have hw:r+1<=w:=high.hw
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
theorem K4F:SoloRules70 16 ⟨1308672,654336,-619520,228152,283848,-512000,-21704,0,116395,369664,0,131072,-287328,67387,20448,1556,16739⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[D,F,E,N,P,J,K,ezr,erz,A,B,C,Q]
  ·linarith only[D,F,E,P,J,K,ezr,erz,A,B,C,Q,V]
  ·linarith only[D,I,O,F,S,E,N,P,J,ezr,erz,A,B]
  ·linarith only[D,I,O,F,S,E,P,J,ezr,erz,A,B,C]
  ·linarith only[D,I,O,F,S,E,N,P,J,ezr,erz,A,B]
  ·obtain R|R:=h.byR74 1
   ·linarith only[S,ez,kwz,A,R]
   ·linarith only[D,I,F,f,E,U,N,K,ez,kz,B,C,R]
  ·linarith only[D,I,O,W,F,E,U,K,ez,kwz,A,B,C]
  ·linarith only[D,I,O,W,F,d,E,U,N,K,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[Q,K,I,O,F,P,l,E,N,D,R,S,hg,A,C]
   ·linarith only[Q,K,I,O,F,P,j,E,N,D,R,S,hg,B,A,C]
  ·rcases hf with C|C
   ·linarith only[Q,K,I,O,F,P,E,N,D,R,S,hg,B,J,C]
   ·linarith only[Q,K,I,O,F,f,E,N,D,R,W,d,hg,A,J,C]
  ·linarith only[I,g,F,P,E,N,D,U,V,gr,a7,B,A,J]
  ·linarith only[K,I,O,F,P,E,D,U,V,gr,a7,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·linarith only[N,U,J,Q,B0,D,E,C,V,W,hg,hk,hL,hX,K,B,A]
    ·linarith only[N,U,J,Q,n,D,E,C,V,W,hg,hL,hX,K,B,A]
   ·rcases nu with A|A
    ·linarith only[N,U,J,Q,B0,D,E,C,V,W,hg,hk,K,B,F,O,A]
    ·linarith only[N,U,J,Q,D,E,C,V,W,hg,hk,K,B,F,O,A]
   ·rcases nu with A|A
    ·linarith only[N,U,J,Q,B0,D,E,C,V,W,hg,hk,K,B,F,O,A]
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·linarith only[N,U,x,Q,E,C,d,hg,hk,K,B,F,O,A,S]
       ·linarith only[N,U,Q,D,C,d,hg,hk,K,B,F,O,A,I,S]
      ·linarith only[N,U,x,Q,E,C,V,W,hk,R,B,F,O,P,I]
     ·obtain I|I:=step53 e 0
      ·linarith only[N,J,D,C,d,hg,ie,hk,K,B,F,O,A,P,I]
      ·obtain S|S:=h.byR74 3
       ·linarith only[N,U,Q,D,C,d,hg,hk,K,B,F,O,A,P,S]
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·linarith only[N,J,D,E,C,d,R,B,F,O,P,I,S,f]
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·linarith only[Q,J0,E,hk,I,S,f,m]
          ·linarith only[N,J,D,C,V,hk,R,B,F,O,I,S,f,o,m]
         ·linarith only[N,J,D,E,V,hk,R,B,F,O,I,S,f,o,s]
   ·linarith only[N,J,D,E,C,j,d,ie,hk,rv,R,K,B,F]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[U,J,x,D,E,C,V,un,av,l,hk,hL,lmu,xmu,R,y,A]
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear * - R P;omega
    ·linarith only[J,Q,A0,n,D,E,C,j,d,lmu,xmu,R,y,A,g]
    ·rcases uca nuq with I|⟨I,C0⟩
     ·linarith only[U,J,Q,n,D,E,C,V,W,l,lmu,xmu,y,A,P,I]
     ·linarith only[J,D,E,C,j,d,l,hk,rv,xmu,y,A,P,I,C0]
    ·linarith only[J,Q,A0,n,D,E,C,V,j,W,l,lmu,xmu,y,A,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[l,U,Q,A0,g,hg,hw,high.eq,A]
   ·linarith only[l,U,Q,A0,g,hg,hw,high.eq,A]
   ·linarith only[F,J,I,l,U,Q,g,E,P,W,hg,hw,high.eq,A,B,D]
   ·linarith only[F,V,J,I,N,U,Q,K,g,E,P,W,hg,high.eq,A,B]
   ·linarith only[F,I,N,U,Q,K,g,E,P,W,hg,high.eq,A,B,D,x]
   ·obtain R|R:=h.byR74 5
    ·linarith only[F,V,I,l,Q,E,d,hg,la,high.eq,A,B,D,R]
    ·obtain O|O:=step53 k 10
     ·linarith only[F,V,l,A0,g,E,P,W,ie,C,A,B,D,R,O]
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·linarith only[F,V,P0,N,K,E,d,C,A,B,D,R,O,f]
      ·linarith only[F,V,N,K,E,P,ie,high.eq,C,A,B,D,R,C0,D0]
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·linarith only[F,J,I,N,K,E,uv,n,lm,high.eq,high.w2,C,A,B,D,R]
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·linarith only[F,J,I,l,K,E,d,lm,high.eq,high.w2,C,A,B,D,S]
       ·linarith only[F,J,I,N,K,E,P,un,n,hg,high.eq,A,B,D,O,S]
      ·obtain S|S:=step53 k 13
       ·linarith only[F,J,I,l,K,E,d,lm,high.eq,high.w2,C,A,B,D,S]
       ·linarith only[F,J,I,N,K,E,P,un,n,hg,high.eq,A,B,D,O,S]
     ·linarith only[F,J,I,N,K,E,d,lm,high.eq,high.w2,C,A,B,D,O]
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·linarith only[F,J,I,Q,E,P,W,ie,lm,high.eq,C,A,B,D,O,f]
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·linarith only[F,J,I,N,Q,E,d,high.eq,C,A,B,D,O,f,S]
       ·linarith only[F,J,I,N,E,P,high.eq,high.w2,C,A,B,D,O,S,F0,G0]
     ·linarith only[F,J,I,U,Q,K,E,d,lm,high.eq,C,A,B,D,O]
    ·linarith only[F,J,N,K,E,d,ie,lm,high.eq,high.w2,C,A,B,D,j]
    ·linarith only[F,J,N,K,E,d,ie,lm,high.eq,high.w2,C,A,B,D,j]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[F,V,J,I,N,U,K,E,P,n,lm,high.eq,high.w2,C,A,B]
    ·linarith only[F,V,J,I,N,U,Q,K,E,P,W,lm,high.eq,C,B,ge8]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[V,J,I,N,U,Q,K,g,E,P,W,lm,high.eq,C,m,y]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[V,J,I,N,U,Q,K,g,E,P,W,cm,lm,high.eq,C,y]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[V,J,I,N,U,Q,K,g,E,P,W,lm,high.eq,C,m,y]
theorem K4B:SoloRules70 16 ⟨0x21998d025d22f3d80,0x10cc775f498322300,-0xfff3244c95b38e00,0x5b70492bece24860,0x77b3e6a161d7d7a0,-0xb1eaea72e7306a40,-0x732744ba7542ee0,0,0x32f38e9b26ff005d,0x7c17217a99f36100,0,0x3840b92add41d460,-0x786103530e18a78c,0x1d1d760f83ff6dec,0x842284920869772,0,0x7475d83e0ffdb7b⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[s,D,N,E,F,U,P,ezr,erz,kwz,A,B,Q]
  ·linarith only[s,D,E,F,U,P,ezr,erz,kwz,A,B,Q,V]
  ·linarith only[J,g,o,D,N,I,E,F,P,ezr,erz,A,B]
  ·linarith only[s,D,I,E,F,U,P,ezr,erz,kwz,A,B,C]
  ·linarith only[m,s,x,ya,D,N,I,E,F,P,ezr,erz,ar,A,B]
  ·obtain R|R:=h.byR74 1
   ·linarith only[K,D,N,I,E,U,W,ez,kwz,A,C,R]
   ·linarith only[K,D,N,I,E,F,U,ez,kz,A,C,R]
  ·linarith only[D,I,E,F,U,W,P,ez,ezr,kwz,A,B,C]
  ·linarith only[K,D,N,I,E,F,W,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[ie,n,Q,D,K,E,F,N,P,R,l,a7,A,C]
   ·linarith only[n,d,Q,D,K,E,F,N,O,R,j,a7,B,A,C]
  ·rcases hf with C|C
   ·linarith only[ie,n,x,Q,D,K,E,F,N,R,a7,B,J,C]
   ·linarith only[n,d,Q,D,K,E,F,N,O,R,j,a7,A,J,C]
  ·linarith only[n,V,Q,D,E,F,N,P,R,gr,a7,B,A,J]
  ·linarith only[ie,n,V,D,K,E,F,N,R,ef,gr,a7,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·linarith only[hk,hs,av,ue,N,C,D,J,U,V,B0,lmu,R,K,B,A]
    ·linarith only[hk,d,N,C,D,J,E,U,rv,lmu,R,K,B,A]
   ·rcases nu with A|A
    ·linarith only[hk,av,ue,N,C,D,J,E,U,V,B0,R,K,B,O,A]
    ·linarith only[hk,uv,N,C,D,J,E,U,V,rv,R,K,B,O,A]
   ·rcases nu with A|A
    ·linarith only[hk,av,ue,N,C,D,J,E,U,V,B0,lmu,R,K,O,A]
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·linarith only[hk,d,N,C,D,E,U,Q,lmu,R,K,O,A,S]
       ·linarith only[hk,d,N,C,D,U,Q,lmu,R,K,O,A,I,S]
      ·linarith only[hk,d,N,C,D,x,E,U,lmu,R,O,A,P,I]
     ·obtain I|I:=step53 e 0
      ·linarith only[ie,hk,d,N,C,D,J,lmu,R,K,O,A,P,I]
      ·obtain S|S:=h.byR74 3
       ·linarith only[hk,d,N,C,D,U,Q,lmu,R,K,O,A,P,S]
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·linarith only[hk,hs,d,N,C,D,J,lmu,R,O,A,I,S,f]
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·linarith only[hk,d,N,C,D,E,R,B,O,I,S,f,m]
          ·linarith only[hk,d,N,C,D,J,R,B,O,I,S,f,m]
         ·linarith only[hk,hs,d,N,D,J,lmu,R,O,A,I,S,f,s]
   ·linarith only[hk,ur,ue,N,C,D,J,E,V,rv,R,K,F]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[hk,hs,hL,av,ue,N,C,D,J,U,V,B0,lmu,R,y,A]
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear * - R P;omega
    ·linarith only[hk,hs,d,ue,C,D,J,U,V,rv,lmu,y,A,P,g]
    ·rcases uca nuq with I|⟨I,C0⟩
     ·linarith only[hk,hs,d,C,D,J,U,rv,lmu,y,A,P,g,I]
     ·linarith only[hk,d,ur,ue,C,D,J,E,V,rv,y,A,P,g,I]
    ·linarith only[hk,d,ue,l,C,D,J,E,U,V,rv,lmu,y,A,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[d,F,E,K,N,P0,Q,hw,la,C,A,B,x,high.eq]
   ·linarith only[d,n,F,E,V,K,N,P0,P,Q,la,C,A,D,high.eq]
   ·linarith only[d,n,F,E,K,N,P0,P,Q,la,C,A,B,D,high.eq]
   ·linarith only[d,F,E,V,K,N,P0,Q,hw,la,C,A,B,high.eq]
   ·linarith only[d,n,F,E,K,N,P0,P,Q,la,C,A,B,x,high.eq]
   ·obtain R|R:=h.byR74 5
    ·linarith only[d,F,E,V,K,l,I,Q,la,C,A,D,R,high.eq]
    ·obtain O|O:=step53 k 10
     ·linarith only[d,F,E,V,K,N,g,P0,C,A,D,R,O]
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·linarith only[d,F,E,V,K,N,ie,C,A,D,R,O,f]
      ·linarith only[d,F,E,V,K,N,ie,C,A,D,R,C0,high.eq]
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·linarith only[d,n,F,E,K,N,I,lm,C,A,B,D,R,high.eq,high.w2]
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·linarith only[n,F,E,K,P,lm,C,A,B,D,s,O,f,S,high.eq,high.w2]
       ·linarith only[un,n,F,E,K,P,C,A,B,D,o,s,O,f,S,high.eq]
      ·obtain S|S:=step53 k 13
       ·linarith only[n,F,E,K,N,P,lm,C,A,B,D,O,S,high.eq,high.w2]
       ·linarith only[un,n,F,E,K,P,Q,C,A,B,D,o,O,S,high.eq]
     ·linarith only[d,n,F,E,K,N,P,lm,C,A,B,D,O,high.eq,high.w2]
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·linarith only[d,n,F,E,K,P,lm,C,A,B,D,j,f,high.eq,high.w2]
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·linarith only[n,F,E,K,N,I,P,Q,C,A,B,D,f,S,high.eq]
       ·linarith only[d,F,E,K,N,I,C,A,B,D,S,F0,high.eq,high.w2]
     ·linarith only[d,n,F,E,K,I,P,lm,C,A,B,D,O,high.eq,high.w2]
    ·linarith only[d,F,E,K,N,ie,lm,C,A,B,D,j,high.eq,high.w2]
    ·linarith only[d,F,E,K,N,ie,lm,C,A,B,D,j,high.eq,high.w2]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[d,n,F,E,V,K,N,I,P,lm,C,B,eq7,high.eq,high.w2]
    ·linarith only[d,n,F,E,V,K,N,I,P,lm,C,B,ge8,high.eq,high.w2]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[d,n,ur,ue,E,V,K,N,P,la,C,m,y,high.eq,high.w2]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[d,n,ur,ue,E,V,K,N,P,la,C,m,y,high.eq,high.w2]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[d,n,ur,ue,cm,E,V,K,N,P,la,m,y,high.eq,high.w2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
