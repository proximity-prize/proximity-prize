import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem K53:Rules53 .f 16 ⟨940608,940608,-1002496,316548,419452,-736000,-154556,0,99486,531392,0,102304,-283386,0,29394,0,5527⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨l,m,n,I,o,av,s,ur,ue,yn,ya,t,cm,rb⟩,A,_,C,_,V,D,N,R,_,_,_,j,O,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)<= -16\/0<=4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t0,l,erz,ezr,A,D,j,V,l0,y0]
  ·linarith only[V,erz,ezr,A,D,j,m,C,y0,t0]
  ·have tf:4*(k-r+w)<= -16:=by omega
   obtain K|K:=h.byR74 1
   ·linarith only[V,ez,kwz,K,tf]
   ·obtain P|P:=ubV hb0 (by decide) (-2)
    ·linarith only[N,R,kwz,ez,A,O,D,s,I,C,y0,P]
    ·rcases h.vCases with E|⟨E,x,A0,B0,C0,D0⟩
     ·rcases h.uCases with F|⟨F,d,E0,F0,g⟩;rcases h.ucJ with ⟨Q,B⟩|⟨Q,B⟩|⟨Q,B,J,S⟩|⟨Q,B,J,S⟩|⟨Q,B,J,S⟩|⟨Q,B,J,S⟩|⟨Q,B,J,S⟩;linarith only[F,K,E,A,O,Q,D,N,C,y0,R,P];obtain W|W:=ubS (ubj a) (by decide) 0;linarith only[F,t,K,E,A,O,N,D,B,I,C,y0,W,P];obtain U|U:=step53 k 0;linarith only[V,N,U,K,A,O,ez,F,I,C,y0,P];linarith only[U,ez,K,D,A,F,I,C,y0,E,P];linarith only[D,R,B,A,O,J,N,F,I,C,y0,E,tf];linarith only[D,B,N,A,O,J,R,F,I,C,y0,E,tf];linarith only[D,R,B,A,O,J,N,F,I,C,y0,E,tf];linarith only[R,N,ez,B,A,O,J,F,I,C,y0,D,tf];linarith only[R,ez,B,A,O,N,J,F,I,C,y0,D,tf];linarith only[E,R,g,A,d,K,D,C,y0,n,P]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv E
      linarith only[E,ez,kz,D,A,K,o,I,C,y0,kwz]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,d,g,J,K,Q,j,l,m,n,o,s,R,t⟩,N,_,D,_,S,E,F,O,_,_,P,U,I,_,_,_,V,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩;rcases more (by omega) with C|C;linarith only[C,Q,F,V,I,N,O,E,A,U,S,D,B,hg];linarith only[A,C,F,E,P,N,I,O,K,J,D,B,hg];linarith only[F,A,P,E,a7,gr,I,ie,K,J,D,B,R]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,un,t,I,U,W,x,ur,d,yn,ya,ay,g,rb⟩,R,_,_,_,n,D,B,F,_,_,V,S,C,_,_,_,o,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,K⟩|⟨J,K,j,Q⟩|⟨J,K,j,Q⟩|⟨J,K,j⟩;rcases nu with A|A;linarith only[hk,D,B,o,A,R,C,F,W,S,n,J,K,lmu,hg];linarith only[B,hk,V,D,A,R,C,F,U,I,J,K,lmu,hg];rcases nu with A|A;linarith only[hk,D,B,o,A,R,C,F,W,S,n,hg,J,Q,K];linarith only[B,hk,V,D,A,R,C,F,U,I,hg,J,Q,K];rcases nu with A|A;linarith only[hk,D,B,o,J,R,C,F,W,S,n,hg,A,lmu,Q];obtain E|E:=h.byR74 3;linarith only[B,hk,F,J,R,C,V,E,t,I,hg,A,lmu,Q];linarith only[B,hk,V,D,O,C,ie,U,I,g,K,E,Q];linarith only[d,s,rv,ur,O,C,B,D,x,I,g,J,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[hk,D,B,o,A,W,C,F,g,S,n,y,s,lmu,O]
   ·rcases h.bucket hg with E|⟨E,N⟩|⟨E,N⟩|⟨E,N⟩
    ·clear * - E O;omega
    ·linarith only[B,hk,D,A,F,C,S,N,d,I,y,rv,lmu,O]
    ·rcases h.vCases with l|⟨l,B0,C0,D0,E0,F0⟩
     ·rcases uca nuq with P|⟨P,m⟩;linarith only[B,N,F,l,A,hk,C,D,I,y,P,lmu,t,E];linarith only[P,s,rv,ur,d,C,B,D,x,I,m,N,y,E]
     ·have vr:=hv l
      rcases uca nuq with P|⟨P,m⟩;linarith only[B,N,V,A,hk,C,D,F,U,I,y,P,lmu,E];linarith only[vr,P,ie,D,F,C,B,U,I,m,hk,N,y,E]
    ·linarith only[B,hk,D,N,A,C,S,F,d,I,y,rv,lmu,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,J,uv,U,uk,ur,ue,yn,ya,ay,Q,rb⟩,l,_,S,_,d,K,P,N,_,B0,m,M0,O,_,_,_,V,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,I,E,D0⟩|⟨A,I,E⟩|⟨A,I,E⟩|⟨A,I⟩|⟨A,I,E,D0⟩|⟨A,I,E⟩|⟨A,I,E,_⟩|⟨A,I⟩
   ·linarith only[hw,high.eq,m,V,O,d,P,A,hg]
   ·linarith only[d,high.eq,m,hw,V,A,O,P,hg]
   ·linarith only[hw,high.eq,M0,O,d,U,l,P,hg,la,J,I,E,A]
   ·obtain F|F:=step53 r 14;obtain B|B:=h.byR74 6;linarith only[B,high.eq,P,d,V,m,hg,A,O,N];linarith only[B,high.eq,F,V,P,O,ie,hg,d,A];rcases h.vCases with B|⟨B,R,g,j,s,H0⟩;rcases h.uCases with C|⟨C,t,x,I0,J0⟩;linarith only[N,K,C,F,D,O,B,P,Q,high.eq,J,S,I,la];linarith only[P,um,A,K,l,O,B,x,hg,t,high.eq,S,I,N];obtain C|C:=h.byR74 7;linarith only[N,j,C,hg,R,high.eq,A];linarith only[ie,high.eq,C,hw,K,D,B,R]
   ·linarith only[high.eq,U,P,la,O,l,B0,hg,M0,J,I,D0,A]
   ·obtain F|F:=h.byR74 5;obtain B|B:=step53 k 9;linarith only[P,m,d,V,O,high.eq,hg,B,A];obtain C|C:=step53 i 0;linarith only[d,la,F,V,high.eq,O,N,hg,C,A];linarith only[N,B,V,high.eq,l,m,Q,C,U,J,S,E,A];rcases h.vCases with B|⟨B,R,g,j,s,H0⟩;rcases h.uCases with C|⟨C,t,x,I0,J0⟩;rcases h.ueM high with ⟨W,o⟩|W|⟨W,o,E0,K0⟩|⟨W,o,E0,K0⟩;linarith only[P,K,B,Q,D,O,B0,F,C,S,E,W,A];linarith only[F,high.eq,B0,B,D,Q,K,C,J,S,E,W,A];obtain F0|F0:=ubS (ubj a) (by decide) 0;linarith only[ay,o,F0];obtain A0|A0:=step53 r 12;linarith only[d,high.eq,P,o,A0,O,ie,hg,F,A];linarith only[F,P,K,D,O,A0,Q,C,J,S,E,B,A];linarith only[N,high.eq,E0,K,O,l,P,d,C,J,S,E,hg,A];linarith only[N,high.eq,P,B,x,l,O,hg,K,t,um,S,E,A];linarith only[U,high.eq,F,D,ie,Q,K,B,J,S,E,R,A]
   ·rcases h.vCases with F|⟨F,L0,O0,P0,Q0,R0⟩;rcases h.ubv high with ⟨B,R⟩|⟨B,R,g,j⟩|⟨B,R,g,j⟩|⟨B,R,g,j,s⟩|⟨B,R,g,j,s⟩;linarith only[N,F,Q,V,lm,D,K,B,high.eq,U,I,E,A];obtain C|C:=step53 k 13;obtain W|W:=step53 r 10;linarith only[d,hg,m,R,V,high.eq,W,lm];linarith only[high.eq,R,C,m,W,D,Q,g,B,J,I,E,A];linarith only[F,g,C,high.eq,V,N,Q,K,U,J,I,E,A];obtain C|C:=step53 k 13;linarith only[C,N,F,lm,D,high.eq,R,A];linarith only[C,Q,high.eq,V,l,F,N,B,J,I,E,K,A];linarith only[F,lm,B0,ie,D,Q,high.eq,B,J,I,E,R,A];linarith only[K,high.eq,Q,lm,D,ie,R,F,B,J,I,E,A];linarith only[F,K,high.eq,D,N,Q,high.w2,uv,J,I,E,L0,A]
   ·rcases se D A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[K,lm,N,U,D,high.eq,Q,high.w2,J,S,y7,uv,A]
    ·linarith only[ge8,K,lm,N,high.eq,D,U,Q,high.w2,J,S,I,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,high.eq,la,n,high.w2,lm,O,N,P,K,J,S,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,n,la,high.w2,lm,high.eq,O,N,P,K,J,S,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,high.eq,la,high.w2,n,lm,O,N,P,K,J,S,y,D]
