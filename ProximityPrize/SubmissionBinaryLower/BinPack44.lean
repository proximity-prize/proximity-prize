import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
section ProofsLocalA512Price72
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgv:Rules53 .a 512 ⟨31020188877,28671698368,-32674994521,9252307227,17420862983,-26673169809,0,0,7098620893,40000000120,589436765,1624199126,-15963209875,11146319472,1091229008,855541381,602111327⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,N,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,E,I,F,J,R,V,D0,x,K,U,W,s,E0,t,P,S,_,H0,Q0,R0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨C,D,g,J0⟩|⟨C,D,g,J0,N0⟩|⟨C,D⟩|⟨C,D,g⟩|⟨C,D⟩|⟨C,D,g⟩|⟨C,D,g⟩|⟨C,D⟩
  ·linarith only[E,V,R,Q0,J,I,t,s,re,ezr,erz,C,D,g,J0]
  ·linarith only[E,V,R,Q0,J,t,s,re,ezr,erz,C,D,g,J0,N0]
  ·rcases h.noGPay with j|⟨j,O0⟩|j
   ·linarith only[U,R,W,E0,D0,az,hz.hw,C,j]
   ·rcases h.cash67 with B|⟨B,f⟩;clear * - j B;omega;linarith only[E,F,K,V,R,J,I,H0,un,ezr,erz,az,hz.hw,C,D,f]
   ·rcases h.ucJ with ⟨B,f⟩|⟨B,f⟩|⟨B,f,n,l⟩|⟨B,f,n,l⟩|⟨B,f,n,l⟩|⟨B,f,n,l⟩|⟨B,f,n,l⟩
    ·rcases h.cash67 with O|⟨O,B0⟩;clear * - B O;omega;linarith only[E,F,K,V,R,J,I,un,ezr,erz,az,hz.hw,C,D,j,B0]
    ·linarith only[E,F,K,x,V,J,I,S,s,un,ez,ezr,C,D,j,f]
    ·rcases h.ucM with O|O|O|O|⟨O,B0⟩|O|O|O;clear * - B O;omega;clear * - f O;omega;linarith only[E,F,K,U,V,R,P,J,I,N,erz,C,D,B,l,O];linarith only[E,F,K,U,R,W,P,J,I,S,N,erz,C,D,B,O];linarith only[E,F,K,U,R,J,I,S,s,un,ezr,erz,C,D,O,B0];linarith only[E,F,K,U,W,P,J,I,N,erz,hz.hw,C,D,B,n,O];linarith only[E,F,K,U,R,W,J,I,S,s,un,ezr,erz,C,D,O];linarith only[E,F,K,U,R,W,J,I,S,s,un,ezr,erz,C,D,O]
    ·rcases h.zero66 with O|O|O|O;clear * - B O;omega;clear * - f O;omega;rcases h.zero67 with A|A|A|⟨A,d⟩|A|A|A;clear * - B A;omega;clear * - f A;omega;rcases h.ucM with Q|Q|Q|Q|⟨Q,G0⟩|Q|Q|Q;clear * - B Q;omega;clear * - f Q;omega;linarith only[E,F,K,U,V,P,J,I,N,erz,hz.hw,C,D,B,A,Q];linarith only[E,F,K,U,W,P,J,I,S,N,erz,hz.hw,C,D,B,Q];linarith only[E,F,K,P,J,I,S,N,ezr,erz,C,D,B,O,Q,G0];linarith only[E,F,K,U,P,J,I,N,ezr,erz,C,D,B,n,l,Q];linarith only[E,F,K,W,P,J,I,S,N,ezr,erz,C,D,B,O,Q];linarith only[E,F,K,U,R,W,P,J,I,S,N,erz,C,D,B,Q];rcases h.ucM with Q|Q|Q|Q|⟨Q,G0⟩|Q|Q|Q;clear * - B Q;omega;clear * - f Q;omega;linarith only[E,F,K,V,P,J,I,N,ezr,erz,C,D,B,O,d,Q];linarith only[E,F,K,U,W,P,J,I,S,N,erz,hz.hw,C,D,B,Q];linarith only[E,F,K,W,P,J,I,S,N,ezr,erz,C,D,B,O,G0];linarith only[E,F,K,U,P,J,I,N,ezr,erz,C,D,B,n,l,Q];linarith only[E,F,K,W,P,J,I,S,N,ezr,erz,C,D,B,O,Q];linarith only[E,F,K,W,P,J,I,S,N,erz,hz.hw,C,D,B,O,Q];linarith only[E,F,K,V,P,J,I,N,av,erz,C,D,B,l,O,A];rcases h.ucM with Q|Q|Q|Q|⟨Q,G0⟩|Q|Q|Q;clear * - B Q;omega;clear * - f Q;omega;linarith only[E,F,K,V,P,J,I,N,ezr,erz,C,D,B,O,A,Q];linarith only[E,F,K,U,W,P,J,I,S,N,erz,hz.hw,C,D,B,Q];linarith only[E,F,K,W,P,J,I,S,N,ezr,erz,C,D,B,O,G0];linarith only[E,F,K,U,P,J,I,N,ezr,erz,C,D,B,n,l,Q];linarith only[E,F,K,W,P,J,I,S,N,ezr,erz,C,D,B,O,Q];linarith only[E,F,K,W,P,J,I,S,N,erz,hz.hw,C,D,B,O,Q];linarith only[E,F,K,U,R,W,P,J,I,S,N,erz,C,D,B,A];rcases h.zero67 with A|A|A|⟨A,d⟩|A|A|A;clear * - B A;omega;clear * - f A;omega;linarith only[E,F,K,V,R,J,I,s,un,ezr,erz,C,D,l,O,A];linarith only[E,F,K,V,R,J,I,s,un,ezr,erz,hz.hw,C,D,O,A];linarith only[E,F,K,V,R,J,I,s,un,ezr,erz,hz.hw,C,D,l,A];linarith only[E,F,K,U,V,R,J,I,s,un,ezr,erz,C,D,O,A];linarith only[E,F,K,P,J,I,re,N,ezr,erz,C,D,B,n,O,A]
    ·linarith only[E,F,K,R,P,J,I,N,ez,ezr,erz,C,D,B,n,l]
    ·rcases h.zero67 with O|O|O|⟨O,B0⟩|O|O|O;clear * - B O;omega;clear * - f O;omega;rcases h.ucM with A|A|A|A|⟨A,d⟩|A|A|A;clear * - B A;omega;clear * - f A;omega;linarith only[E,F,K,U,V,R,P,J,I,N,erz,C,D,B,O,A];linarith only[E,F,K,U,R,W,P,J,I,S,N,erz,C,D,B,A];linarith only[E,F,K,R,P,J,I,S,N,ezr,erz,C,D,B,A,d];linarith only[E,F,K,U,R,P,J,I,N,ez,erz,C,D,B,l,A];linarith only[E,F,K,U,P,J,I,S,N,ez,ezr,erz,C,D,B,A];linarith only[E,F,K,U,R,P,J,I,S,N,ez,erz,C,D,B,A];rcases h.ucM with A|A|A|A|⟨A,d⟩|A|A|A;clear * - B A;omega;clear * - f A;omega;linarith only[E,F,K,V,R,P,J,I,N,ezr,erz,C,D,B,B0,A];linarith only[E,F,K,U,W,P,J,I,S,N,erz,hz.hw,C,D,B,A];linarith only[E,F,K,R,P,J,I,S,N,ez,ezr,erz,C,D,B,d];linarith only[E,F,K,U,W,P,J,I,N,erz,hz.hw,C,D,B,l,A];linarith only[E,F,K,U,P,J,I,S,N,ez,ezr,erz,C,D,B,A];linarith only[E,F,K,U,R,P,J,I,S,N,ez,erz,C,D,B,A];linarith only[E,F,K,U,W,P,J,I,N,erz,hz.hw,C,D,B,l,O];rcases h.ucM with A|A|A|A|⟨A,d⟩|A|A|A;clear * - B A;omega;clear * - f A;omega;linarith only[E,F,K,V,R,P,J,I,N,ezr,erz,C,D,B,O,A];linarith only[E,F,K,U,P,J,I,S,N,ez,erz,hz.hw,C,D,B,A];linarith only[E,F,K,P,J,I,S,re,N,ez,ezr,erz,C,D,B,d];linarith only[E,F,K,U,W,P,J,I,N,erz,hz.hw,C,D,B,l,A];linarith only[E,F,K,R,W,P,J,I,S,N,ezr,erz,C,D,B,A];linarith only[E,F,K,R,W,P,J,I,S,N,erz,hz.hw,C,D,B,A];linarith only[E,F,K,R,W,P,J,I,S,N,erz,hz.hw,C,D,B,O]
    ·rcases h.zero67 with O|O|O|⟨O,B0⟩|O|O|O;clear * - B O;omega;clear * - f O;omega;rcases h.ucM with A|A|A|A|⟨A,d⟩|A|A|A;clear * - B A;omega;clear * - f A;omega;linarith only[E,F,K,U,V,R,P,J,I,N,erz,C,D,B,O,A];linarith only[E,F,K,U,R,W,P,J,I,S,N,erz,C,D,B,A];linarith only[E,F,K,R,P,J,I,S,N,ezr,erz,C,D,B,A,d];linarith only[E,F,K,U,R,P,J,I,N,ez,erz,C,D,B,l,A];linarith only[E,F,K,U,P,J,I,S,N,ez,ezr,erz,C,D,B,A];linarith only[E,F,K,U,R,P,J,I,S,N,ez,erz,C,D,B,A];rcases h.ucM with A|A|A|A|⟨A,d⟩|A|A|A;clear * - B A;omega;clear * - f A;omega;linarith only[E,F,K,V,R,P,J,I,N,ezr,erz,C,D,B,B0,A];linarith only[E,F,K,U,W,P,J,I,S,N,erz,hz.hw,C,D,B,A];linarith only[E,F,K,R,P,J,I,S,N,ez,ezr,erz,C,D,B,d];linarith only[E,F,K,U,R,W,P,J,I,N,erz,C,D,B,l,A];linarith only[E,F,K,U,P,J,I,S,N,ez,ezr,erz,C,D,B,A];linarith only[E,F,K,U,R,P,J,I,S,N,ez,erz,C,D,B,A];linarith only[E,F,K,R,W,P,J,I,N,erz,hz.hw,C,D,B,l,O];rcases h.ucM with A|A|A|A|⟨A,d⟩|A|A|A;clear * - B A;omega;clear * - f A;omega;linarith only[E,F,K,V,R,P,J,I,N,ezr,erz,C,D,B,O,A];linarith only[E,F,K,U,P,J,I,S,N,ez,erz,hz.hw,C,D,B,A];linarith only[E,F,K,P,J,I,S,re,N,ez,ezr,erz,C,D,B,d];linarith only[E,F,K,R,W,P,J,I,N,erz,hz.hw,C,D,B,l,A];linarith only[E,F,K,R,W,P,J,I,S,N,ezr,erz,C,D,B,A];linarith only[E,F,K,R,W,P,J,I,S,N,erz,hz.hw,C,D,B,A];linarith only[E,F,K,R,W,P,J,I,S,N,erz,hz.hw,C,D,B,O]
  ·linarith only[E,F,K,R,J,H0,re,rb,ez,ezr,erz,az,hz.hw,C,D,g]
  ·linarith only[E,F,K,R,J,I,H0,re,rb,ez,ezr,erz,az,hz.hw,C,D]
  ·rcases h.vCases with j|⟨j,O0,V0,P0,W0,K0⟩
   ·rcases h.fix with B|⟨B,f,n⟩;obtain O|O:=h.byR74 63;linarith only[R,ez,kwz,C,O];rcases h.ucJ with ⟨A,d⟩|⟨A,d⟩|⟨A,d,o,C0⟩|⟨A,d,o,C0⟩|⟨A,d,o,C0⟩|⟨A,d,o,C0⟩|⟨A,d,o,C0⟩;clear * - B A;omega;obtain Q|Q:=ubS (ubj a) (by decide) 0;obtain m|m:=step53 r 128;linarith only[E,F,V,R0,J,I,t,N,D,g,j,B,O,m];linarith only[E,F,x,V,J,I,t,N,ay,C,D,g,j,B,d,Q,m];obtain m|m:=step53 w 0;linarith only[E,F,V,R0,J,I,t,N,C,D,g,j,B,O,m];linarith only[E,F,x,R,E0,D0,I,t,N,ez,C,D,g,B,m];linarith only[E,F,x,E0,D0,I,H0,N,ez,C,D,g,j,B,d,o];linarith only[E,F,x,V,E0,D0,I,N,C,D,g,j,B,d,o,C0];linarith only[E,F,x,E0,D0,I,H0,N,ez,C,D,g,j,B,d,o];linarith only[E,F,x,V,E0,D0,I,N,C,D,g,j,B,d,o,C0];linarith only[E,F,x,V,E0,D0,I,N,C,D,g,j,B,d,o,C0];rcases h.cash67 with O|⟨O,B0⟩;clear * - B O;omega;rcases h.uCases with A|⟨A,d,o,C0,X0⟩;obtain Q|Q:=h.byR74 63;linarith only[R,ez,kwz,C,Q];obtain m|m:=h.byT74 0;linarith only[B,A,m];linarith only[E,F,x,V,E0,D0,I,t,C,D,g,j,A,Q,m];obtain Q|Q:=h.byR74 63;linarith only[R,ez,kwz,C,Q];obtain m|m:=step53 T 10;linarith only[E,F,x,V,J,I,uk,C,D,g,j,B0,A,o,Q,m];linarith only[E,F,x,V,J,I,t,um,uk,D,g,j,Q,m]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
    rcases h.neg hz with B|⟨B,f⟩;linarith only[E,F,V,J,I,t,s,C,D,g,j,P0,K0,ve,B];linarith only[E,F,V,J,I,t,s,kz,C,D,g,j,K0,ve,f]
  ·linarith only[E,F,K,V,J,t,N,uv,uk,ez,kz,kwz,C,D,g]
  ·linarith only[E,F,K,V,J,I,t,N,uv,uk,ez,kz,kwz,C,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨n,g,j,R,O,S,l,o,s,t,x,ay,D,rb⟩,_,E,K,W,d,F,P,_,I,U,_,V,Q,N,_,_,f,m,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩;rcases hf with C|C;linarith only[K,I,F,W,E,N,V,g,O,l,D,hg,ie,A,C];linarith only[K,I,U,F,d,f,Q,P,E,N,V,S,D,hg,B,A,C];rcases hf with C|C;linarith only[K,I,U,F,Q,P,E,N,R,O,D,hg,ie,B,J,C];linarith only[K,I,U,F,d,f,Q,P,E,N,V,S,D,hg,A,J,C];linarith only[I,F,Q,P,E,N,j,R,O,D,hg,ie,gr,B,A,J];linarith only[K,I,F,W,E,m,R,O,S,D,hg,ie,gr,her,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨t,W,x,d,f,g,uk,j,s,yn,ya,ay,n,rb⟩,Q,B,_,_,l,C,D,_,_,O,_,P,E,F,_,_,m,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,J⟩|⟨I,J,N,R⟩|⟨I,J,N,R⟩|⟨I,J,N⟩;rcases nu with A|A;linarith only[Q,O,C,l,m,E,D,B,F,P,g,hg,hk,hL,hX,I,J,A];linarith only[Q,O,C,E,D,B,F,d,f,hg,ie,hk,hL,hX,I,J,A];rcases nu with A|A;linarith only[Q,O,C,l,m,E,D,B,F,P,g,hg,hk,I,J,N,R,A];linarith only[Q,O,C,E,D,B,F,d,f,hg,ie,hk,I,J,N,R,A];rcases nu with A|A;linarith only[Q,O,C,l,m,E,D,B,F,P,g,hg,hk,I,J,N,R,A];linarith only[Q,O,C,E,D,B,F,d,f,hg,ie,hk,I,J,N,R,A];linarith only[Q,C,E,D,B,F,P,W,j,ie,hk,rv,K,I,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[O,C,l,m,E,D,B,F,P,g,n,hk,hX,lmu,xmu,K,y,A];rcases uca nuq with S|⟨S,o⟩;linarith only[O,C,E,D,B,F,d,f,n,ie,hk,lmu,xmu,K,y,A,S];rcases h.bucket hg with U|⟨U,V⟩|⟨U,V⟩|⟨U,V⟩;clear * - K U;omega;linarith only[C,E,D,B,F,P,W,j,ie,hk,rv,xmu,K,y,S,o,V];linarith only[C,E,D,B,F,P,W,j,ie,hk,rv,xmu,y,S,o,U,V];linarith only[C,E,D,B,F,P,W,j,s,n,ie,hk,xmu,y,A,S,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,s,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,F,g,P,R,N,d,B0,O,S,F0,f,U,m,_,_,j,G0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,x⟩|⟨D,x⟩|⟨D,x⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,E,I0⟩|⟨A,B,E⟩|⟨A,B,E⟩|⟨A,B⟩|⟨A,B,E,I0⟩|⟨A,B,E⟩|⟨A,B,E,_⟩|⟨A,B⟩
   ·linarith only[R,F0,j,U,d,hg,hw,high.eq,A]
   ·linarith only[R,F0,j,U,d,hg,hw,high.eq,A]
   ·linarith only[J,O,R,j,U,d,F,m,f,n,hg,ie,hw,high.eq,A,B,E]
   ·linarith only[J,g,O,S,N,R,j,U,d,F,m,f,n,hg,high.eq,A,B]
   ·linarith only[J,S,N,R,j,U,d,F,m,f,n,hg,high.eq,A,B,E,I0]
   ·obtain K|K:=step53 r 358;obtain C|C:=h.byR74 178;linarith only[B0,R,F0,j,U,d,hg,high.eq,A,C];linarith only[R,j,U,d,hg,ie,high.eq,A,K,C];rcases h.uCases with C|⟨C,V,o,L0,M0⟩;rcases h.vCases with I|⟨I,A0,J0,C0,K0,D0⟩;obtain W|W:=h.byR74 179;linarith only[J,g,N,U,F,m,f,la,high.eq,D,B,E,K,C,I,W];linarith only[J,g,S,N,U,d,F,m,f,D,A,B,E,C,I,W];obtain W|W:=h.byR74 179;linarith only[B0,hg,high.eq,A,A0,C0,W];linarith only[J,g,N,P,F,f,G0,ie,high.eq,D,A,B,E,C,I,A0,W];obtain I|I:=step53 k 333;linarith only[J,g,R,U,d,F,m,um,hg,ie,high.eq,A,B,E,V,o,I];linarith only[J,g,S,N,P,F,m,uv,hg,high.eq,A,B,E,C,V,o,I]
   ·rcases h.ubv high with ⟨K,Q⟩|⟨K,Q,t,l⟩|⟨K,Q,t,l⟩|⟨K,Q,t,l,N0⟩|⟨K,Q,t,l,N0⟩;rcases h.cash67 with C|⟨C,V⟩;clear * - K C;omega;linarith only[J,O,S,N,P,F,G0,n,ie,lm,high.eq,high.w2,D,A,B,E,V];rcases h.high72 high with ⟨C,V⟩|C|⟨C,V,o⟩|⟨C,V,o⟩;clear * - K C;omega;rcases h.vCases with I|⟨I,A0,J0,C0,K0,D0⟩;obtain W|W:=step53 e 0;obtain E0|E0:=step53 p 1679;linarith only[R,ie,high.eq,D,A,Q,l,C,W,E0];linarith only[J,O,S,N,P,F,s,high.eq,D,A,B,E,K,Q,C,I,E0];linarith only[J,O,P,F,s,high.eq,D,A,B,E,K,Q,t,l,C,I,W];linarith only[J,O,N,P,F,f,ie,high.eq,high.w2,D,A,B,E,l,C,I,D0];obtain I|I:=h.byR74 170;linarith only[J,O,B0,R,F0,j,P,F,s,high.w2,D,A,B,E,K,o,I];linarith only[J,O,N,P,F,s,ie,high.eq,D,A,B,E,K,Q,t,o,I];rcases h.vCases with I|⟨I,A0,J0,C0,K0,D0⟩;linarith only[J,O,N,P,F,s,lm,high.eq,D,A,B,E,K,Q,V,o,I];linarith only[B0,N,high.w2,V,I,A0];rcases h.vCases with C|⟨C,V,o,L0,M0,Q0⟩;linarith only[J,O,N,j,P,F,s,lm,high.eq,D,A,B,E,K,Q,l,C];linarith only[B0,N,high.w2,t,C,V];linarith only[J,O,S,R,P,F,s,ie,lm,high.eq,D,A,B,E,K,Q,l];linarith only[J,O,S,R,P,F,s,ie,lm,high.eq,D,A,B,E,K,Q,l]
   ·rcases se D A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[J,g,O,S,j,P,F,f,G0,n,ie,lm,high.eq,high.w2,D,A,B]
    ·linarith only[J,g,O,S,j,P,F,f,G0,n,ie,lm,high.eq,high.w2,D,B,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g,O,S,N,U,d,F,m,f,un,n,lm,high.eq,high.w2,D,x,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g,O,S,N,U,d,F,m,f,un,n,lm,high.eq,high.w2,D,x,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g,O,S,N,R,U,d,F,m,f,un,n,high.eq,high.w2,D,x,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalA512Price72
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBRh:Rules53 .g 128 ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,J,m,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,_,E,_,x,R,L0,_,F,K,U,d,M0,P0,V,P,_,D0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,C,N0,O0⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·linarith only[ezr,D,B,R,P0,d,un,C,N0,O0]
  ·rcases h.fix with I|⟨I,G0,Q0⟩
   ·rcases h.noGPay with Q|⟨Q,W⟩|Q
    ·linarith only[hz.hw,K,az,Q,M0,x,U,L0,B]
    ·clear * - Q I;omega
    ·rcases h.ucJ with ⟨s,l⟩|⟨s,l⟩|⟨s,l,t,S⟩|⟨s,l,t,S⟩|⟨s,l,t,S⟩|⟨s,l,t,S⟩|⟨s,l,t,S⟩
     ·clear * - s I;omega
     ·linarith only[Q,P,ez,ezr,U,D,l,d,J,E,F,C,R,B]
     ·rcases h.ucM with O|O|O|O|⟨O,f⟩|O|O|O;clear * - O I;omega;clear * - O l;omega;linarith only[S,ezr,K,erz,D,hz.hw,R,V,J,E,F,C,O,B];obtain A|A:=step53 r 21;obtain N|N:=h.byR74 10;linarith only[O,K,D,hz.hw,N,erz,I,J,E,F,C,P,B];linarith only[K,N,A];linarith only[O,D0,A,D,erz,Q,K,I,J,E,F,C,U,B];linarith only[J,D,d,P,f,ezr,erz,E,F,C,K,B];linarith only[O,I,S,ezr,t,D,erz,K,J,E,F,C,B];linarith only[O,d,D,K,erz,ezr,J,E,F,C,P,B];linarith only[O,erz,P,x,D,K,d,J,E,F,C,ezr,B]
     ·rcases h.vCases with O|⟨O,f,H0,I0,J0,K0⟩
      ·rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - l A;omega;rcases h.ucM with N|N|N|N|⟨N,B0⟩|N|N|N;clear * - I N;omega;clear * - l N;omega;linarith only[V,J,K,erz,D,R,A,I,x,E,F,C,N,B];linarith only[N,x,R,S,erz,D,P,I,J,E,F,C,K,B];linarith only[V,B0,erz,D,O,P,I,J,E,F,C,K,B];linarith only[N,t,K,ezr,D,O,erz,I,J,E,F,C,B];linarith only[N,erz,K,P,D,V,O,I,J,E,F,C,B];linarith only[N,K,P,D,V,erz,I,J,E,F,C,O,B];linarith only[P,n,erz,D,ezr,K,d,J,E,F,C,B];linarith only[S,A,K,V,D,ezr,av,erz,d,J,E,F,C,B];linarith only[A,erz,K,D,ezr,P,d,J,E,F,C,B];linarith only[A,erz,P,K,D,ezr,V,I,J,E,F,C,B]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
       rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - A l;omega;linarith only[S,vr,R,U,D,ez,A,m,J,E,F,C,f,B];linarith only[S,n,ez,vr,D,R,U,m,J,E,F,C,f,B];linarith only[S,A,ez,vr,D,R,U,m,J,E,F,C,f,B];linarith only[A,vr,ez,U,D,R,S,m,J,E,F,C,f,B];linarith only[A,vr,S,ez,D,R,U,m,J,E,F,C,f,B]
     ·linarith only[S,I,ez,t,D,erz,K,m,J,E,F,C,av,B]
     ·rcases h.vCases with O|⟨O,f,H0,I0,J0,K0⟩
      ·rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - A l;omega;rcases h.ucM with N|N|N|N|⟨N,B0⟩|N|N|N;clear * - I N;omega;clear * - N l;omega;linarith only[V,R,I,K,D,hz.hw,A,J,erz,E,F,C,N,B];linarith only[S,N,R,x,K,D,P,I,J,E,F,C,erz,B];linarith only[ezr,B0,K,D,P,erz,d,J,E,F,C,B];linarith only[S,N,K,V,O,D,erz,R,I,J,E,F,C,B];linarith only[N,V,O,P,K,D,erz,I,J,E,F,C,B];linarith only[N,erz,P,K,D,V,I,J,E,F,C,O,B];linarith only[n,erz,K,D,P,ezr,d,J,E,F,C,B];linarith only[S,A,K,O,V,D,erz,R,I,J,E,F,C,B];linarith only[A,O,V,D,erz,P,I,J,E,F,C,K,B];linarith only[A,ezr,V,D,erz,P,I,J,E,F,C,K,B]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
       rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - A l;omega;linarith only[S,R,O,ezr,D,vr,A,K,d,E,F,C,f,B];linarith only[S,n,vr,ez,D,R,K,m,J,E,F,C,f,B];linarith only[S,A,ez,vr,D,R,U,m,J,E,F,C,f,B];linarith only[A,vr,ez,U,D,R,S,m,J,E,F,C,f,B];linarith only[A,vr,ez,U,D,R,S,m,J,E,F,C,f,B]
     ·rcases h.vCases with O|⟨O,f,H0,I0,J0,K0⟩
      ·rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - A l;omega;rcases h.ucM with N|N|N|N|⟨N,B0⟩|N|N|N;clear * - N I;omega;clear * - N l;omega;linarith only[V,R,I,hz.hw,D,N,A,J,K,E,F,C,erz,B];linarith only[S,N,x,K,D,P,I,J,E,F,C,erz,B];linarith only[B0,J,D,K,erz,ezr,P,d,E,F,C,B];linarith only[S,N,K,erz,O,D,V,I,J,E,F,C,B];linarith only[N,V,K,D,O,erz,I,J,E,F,C,P,B];linarith only[N,V,K,O,D,erz,I,J,E,F,C,P,B];linarith only[n,J,K,D,ezr,erz,P,d,E,F,C,B];linarith only[S,A,K,ezr,D,erz,V,I,J,E,F,C,B];linarith only[A,V,K,O,D,erz,I,J,E,F,C,P,B];linarith only[A,V,P,ezr,D,erz,I,J,E,F,C,K,B]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
       rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - A l;omega;linarith only[S,R,K,ezr,D,vr,A,d,un,E,F,C,f,B];linarith only[S,n,vr,ez,D,R,K,m,J,E,F,C,f,B];linarith only[S,A,ez,vr,D,R,U,m,J,E,F,C,f,B];linarith only[A,U,ez,vr,D,R,S,m,J,E,F,C,f,B];linarith only[A,U,ez,vr,D,R,S,m,J,E,F,C,f,B]
   ·rcases h.cash67 with Q|⟨Q,W⟩;clear * - I Q;omega;linarith only[D0,hz.hw,V,ur,h.oddLimit,D,erz,W,K,av,E,F,C,yn,B]
  ·rcases h.noGPay with I|⟨I,G0⟩|I;linarith only[L0,hz.hw,K,az,I,M0,x,U,B];rcases h.cash67 with Q|⟨Q,W⟩;clear * - I Q;omega;linarith only[D0,hz.hw,V,ur,h.oddLimit,D,erz,W,K,av,E,F,C,yn,B];rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩;linarith only[W,hz.hw,ez,az,V,D,U,I,erz,E,F,C,ezr,B];linarith only[I,P,ez,ezr,U,D,W,d,J,E,F,C,R,B];linarith only[j,erz,K,U,D,hz.hw,P,Q,J,E,F,C,I,B];linarith only[j,ezr,ez,I,D,R,U,d,un,E,F,C,P,B];linarith only[j,Q,ez,o,D,erz,K,m,J,E,F,C,av,B];linarith only[j,I,ez,R,D,ezr,U,d,J,E,F,C,P,B];linarith only[j,I,ez,R,D,ezr,U,d,J,E,F,C,P,B]
  ·rcases h.noGPay with I|⟨I,G0⟩|I;linarith only[L0,hz.hw,K,az,I,M0,x,U,B];rcases h.cash67 with Q|⟨Q,W⟩;clear * - I Q;omega;linarith only[D0,hz.hw,V,ur,h.oddLimit,D,erz,W,K,av,E,F,C,yn,B];rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩;linarith only[W,hz.hw,ez,az,V,D,U,I,erz,E,F,C,ezr,B];linarith only[I,P,ez,ezr,U,D,W,d,J,E,F,C,R,B];linarith only[j,erz,K,U,D,hz.hw,P,Q,J,E,F,C,I,B];linarith only[j,ezr,ez,I,D,R,U,d,un,E,F,C,P,B];linarith only[j,Q,ez,o,D,erz,K,m,J,E,F,C,av,B];linarith only[j,I,ez,R,D,ezr,U,d,J,E,F,C,P,B];linarith only[j,I,ez,R,D,ezr,U,d,J,E,F,C,P,B]
  ·linarith only[ez,kwz,U,D,R,P0,m,J,E,F,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,t,J,j,O,d,ur,ue,yn,ya,ay,l,rb⟩,S,_,C,_,n,W,D0,f,D,A0,I,G0,E0,s,_,_,I0,U,_,V⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨P,A⟩|⟨P,A⟩|⟨P,A,x⟩|⟨P,A,x⟩|⟨P,A⟩;rcases h.fix with B|⟨B,C0,F0⟩;rcases hf with E|E;obtain K|K:=h.byR74 127;obtain N|N:=step53 p 5069;obtain F|F:=step53 w (-1286);linarith only[n,I0,U,N,ie,I,V,F];obtain R|R:=ubV hb0 (by decide) (-49);linarith only[f,V,n,K,I,F,R];linarith only[U,E,n,V,K,S,O,I,R,B,J,C,D,A,hg];obtain F|F:=step53 w (-1286);obtain R|R:=ubS (ubj a) (by decide) 0;obtain m|m:=step53 p 5073;linarith only[V,K,lf,I,m,n,F,B,d,f];obtain Q|Q:=ubV hb0 (by decide) (-49);linarith only[lf,ie,I,J,K,E,S,l,B,d,C,D,A,Q];linarith only[K,E,ie,lf,J,I,S,Q,hg,F,B,C,D,A];obtain m|m:=step53 p 5074;obtain Q|Q:=ubV hb0 (by decide) (-49);linarith only[m,f,R,V,ya,K,n,U,I,Q];linarith only[n,lf,Q,I,F,B,J,m];obtain Q|Q:=ubV hb0 (by decide) (-49);linarith only[lf,ie,J,S,K,E,l,B,d,C,D,A,I,Q];linarith only[K,E,ie,lf,Q,I,S,hg,F,B,J,C,D,A];obtain R|R:=ubV hb0 (by decide) (-49);linarith only[f,n,K,F,V,I,R];linarith only[E,f,R,K,S,I,hg,B,J,C,D,A,N];rcases h.bucket hg with N|⟨N,o⟩|⟨N,o⟩|⟨N,o⟩;obtain F|F:=ubV hb0 (by decide) (-49);linarith only[l,U,f,B,ie,N,O,W,lf,d,J,C,D,A,F];linarith only[O,l,B,N,ie,U,W,F,V,J,C,D,A,K];linarith only[d,N,o,V,U,E,ie,O,I,lf,j,B,C,D,A];linarith only[O,o,f,V,ie,E,U,d,lf,j,B,C,D,A,N];linarith only[O,f,V,ie,o,E,U,d,lf,j,B,C,D,A,N];linarith only[P,E,ie,D0,W,S,E0,A0,O,s,G0,un,C,D,A,hg];rcases hf with E|E;linarith only[ie,E,F0,t,C0,U,S,O,A0,s,C,D,A,d,hg];linarith only[A0,E,D0,P,C0,B,S,E0,O,W,s,un,C,D,A,hg];rcases hf with B|B;linarith only[P,I,W,S,ie,B,s,j,J,C,D,A,hg];linarith only[D0,P,ie,A0,W,S,E0,O,B,s,G0,un,C,D,A,hg];linarith only[s,ie,her,gr,j,l,W,J,C,D,x,t,P];linarith only[hw,U,ie,j,her,gr,J,l,O,W,C,D,x,t,P];linarith only[hw,U,ie,j,her,gr,O,l,W,J,C,D,A,t,P]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,N,m,K,O,P,n,f,l,o,s,t,W,x⟩,J,_,_,_,_,D,R,_,_,S,d,U,V,E,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,Q,I⟩|⟨B,C,Q,I⟩|⟨B,C,Q⟩;rcases nu with A|A;linarith only[hk,S,R,D,A,J,V,ie,P,E,U,N,B,hX,C,lmu,hg];linarith only[hk,d,D,A,J,ie,E,O,K,B,hX,C,lmu,hg];rcases nu with A|A;linarith only[hk,S,R,D,A,J,V,ie,P,E,U,N,I,B,hg,xmu,C];linarith only[hk,d,D,A,J,ie,E,O,K,I,B,hg,xmu,C];rcases nu with A|A;linarith only[hk,S,R,D,B,J,V,ie,P,E,U,N,hg,A,xmu,lmu,I];linarith only[hk,d,D,B,J,ie,E,O,K,hg,A,xmu,lmu,I];linarith only[f,j,hk,ie,F,D,E,l,K,C,W,B,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,S,R,D,A,P,V,ie,W,E,U,N,y,hX,xmu,lmu,F];linarith only[hk,D,A,ie,W,E,f,K,y,rv,xmu,lmu,O,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,P,uv,f,uk,ur,ue,yn,ya,ay,K,rb⟩,s,_,R,_,V,O,t,K0,E,Q,L0,M0,x,j,_,_,A0,l,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,B0⟩|⟨D,B0⟩|⟨D,B0⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,F,I0⟩|⟨A,B,F⟩|⟨A,B,F⟩|⟨A,B⟩|⟨A,B,F,I0⟩|⟨A,B,F⟩|⟨A,B,F,_⟩|⟨A,B⟩
   ·linarith only[hw,high.eq,x,L0,V,t,A0,A,hg]
   ·linarith only[V,A0,L0,A,x,hw,t,high.eq,hg]
   ·linarith only[hw,V,P,f,ie,t,s,x,A0,hg,high.eq,j,B,E,F,A]
   ·linarith only[ie,high.eq,t,Q,O,s,x,f,hg,j,M0,un,R,E,B,A]
   ·linarith only[x,high.eq,t,Q,O,s,ie,j,hg,f,M0,un,B,F,I0,A]
   ·obtain C|C:=step53 r 89;linarith only[V,t,C,A0,high.eq,s,x,j,hg,ie,f,P,R,B,F,A];rcases h.vCases with N|⟨N,S,N0,O0,P0,Q0⟩;rcases h.uCases with U|⟨U,F0,J0,R0,S0⟩;linarith only[Q,O,C,U,D,N,K,j,P,R,B,F,A];linarith only[O,high.eq,t,J0,x,s,N,hg,j,F0,um,R,B,F,Q,A];linarith only[ie,high.eq,O,t,S,j,s,f,x,hg,N,P,R,B,F,A]
   ·rcases h.ubv high with ⟨C,I⟩|⟨C,I,W,J⟩|⟨C,I,W,J⟩|⟨C,I,W,J,C0⟩|⟨C,I,W,J,C0⟩;rcases h.cash67 with N|⟨N,S⟩;clear * - C N;omega;obtain U|U:=h.byR74 42;linarith only[V,A0,K0,high.w2,lm,s,l,S,L0,U,f,B,E,F,A];rcases h.uCases with d|⟨d,W0,T0,X0,Y0⟩;obtain m|m:=h.byT74 42;obtain n|n:=step53 k 106;linarith only[V,K,high.eq,n,ie,U,D,lm,S,m,d,B,E,F,A];linarith only[m,O,ie,U,high.eq,D,high.w2,S,n,d,B,E,F,A,K];obtain n|n:=step53 k 106;linarith only[n,U,V,K,lm,D,ie,S,d,l,B,E,F,high.eq,A];rcases h.vCases with G0|⟨G0,Z0,A1,B1,U0,C1⟩;obtain H0|H0:=step53 T 174;obtain o|o:=h.byT74 43;linarith only[n,o,K,Q,U,G0,D,high.eq,S,d,B,E,F,O,A];linarith only[H0,o,un];obtain o|o:=h.byT74 43;linarith only[d,o,H0];linarith only[n,d,K,U,Q,O,D,G0,l,o,B,E,F,high.eq,A];linarith only[U0,m,un];obtain m|m:=h.byR74 43;linarith only[high.eq,K,T0,ie,m,D,l,S,lm,d,B,E,F,uv,A];linarith only[l,K,high.eq,high.w5,O,D,ie,S,uv,Q,B,E,F,m,A];obtain N|N:=h.byR74 42;linarith only[J,f,lm,I,high.eq,s,hg,K0,M0,un,B,E,F,N,A];rcases h.vCases with U|⟨U,F0,J0,R0,S0,D1⟩;obtain d|d:=step53 p 399;linarith only[J,high.eq,U,d,ie,D,I,K,C,P,B,E,F,N,A];linarith only[Q,O,N,D,K,d,ie,C,P,B,E,F,A];linarith only[J,high.eq,high.w2,U,O,D,ie,K,uv,P,B,E,F,F0,A];rcases h.vCases with N|⟨N,S,N0,O0,P0,Q0⟩;linarith only[J,K,high.w5,lm,D,O,I,N,C,P,B,E,F,high.eq,A];linarith only[O,W,high.w2,K0,N,S];linarith only[J,V,K,high.eq,lm,I,D,Q,C,P,B,E,F,ie,A];linarith only[J,Q,V,I,high.eq,D,K,lm,C,P,B,E,F,ie,A]
   ·rcases se D A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨C,I⟩|⟨C,I,W,J⟩|⟨C,I,W,J⟩|⟨C,I,W,J,C0⟩|⟨C,I,W,J,C0⟩;rcases h.cash67 with N|⟨N,S⟩;clear * - C N;omega;linarith only[l,K,high.eq,ie,O,D,lm,S,high.w2,Q,f,R,E,y7,A];linarith only[J,high.eq,O,I,Q,D,K,V,C,P,R,E,y7,high.w2,A];linarith only[J,O,K,high.w5,high.w2,D,ie,C,uv,P,R,E,y7,high.eq,A];linarith only[J,V,Q,high.eq,lm,D,I,K,C,P,R,E,y7,ie,A];linarith only[J,V,K,I,Q,D,high.eq,lm,C,P,R,E,y7,ie,A]
    ·rcases h.ubv high with ⟨C,I⟩|⟨C,I,W,J⟩|⟨C,I,W,J⟩|⟨C,I,W,J,C0⟩|⟨C,I,W,J,C0⟩;rcases h.cash67 with N|⟨N,S⟩;clear * - C N;omega;linarith only[l,K,Q,ie,high.eq,D,O,S,high.w2,lm,f,R,E,B,ge8];linarith only[J,high.eq,V,I,Q,D,K,O,high.w2,C,P,R,E,B,ge8];linarith only[J,ie,K,high.w5,O,D,high.w2,C,uv,P,R,E,B,high.eq,ge8];linarith only[J,lm,Q,high.eq,I,D,V,K,C,P,R,E,B,ie,ge8];linarith only[J,V,K,I,Q,D,high.eq,lm,C,P,R,E,B,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[f,high.eq,Q,B0,high.w2,A0,O,l,j,ie,P,R,E,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[f,B0,Q,high.w2,A0,high.eq,O,l,j,ie,P,R,E,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[f,high.eq,Q,high.w2,B0,A0,O,l,j,ie,P,R,E,y,D]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uAYc {P:ℤ} (hp0:256≤P):Rules53 .p P ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,o,um,N,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,_,t,E,m,l,J,n,B0,x,C0,g,_,_,F0,G0,_,_,f,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,S⟩|⟨A,B,C,S,U⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·rcases h.ucJ with ⟨K,F⟩|⟨K,F⟩|⟨K,F,O,d⟩|⟨K,F,O,d⟩|⟨K,F,O,d⟩|⟨K,F,O,d⟩|⟨K,F,O,d⟩
   ·obtain I|I:=h.byT74 0
    ·linarith only[D,n,f,E,J,ez,ezr,A,B,C,S,K,I]
    ·obtain Q|Q:=step53 k (-1)
     ·linarith only[D,x,m,F0,J,ez,ezr,A,B,C,S,I,Q]
     ·rcases h.vCases with R|⟨R,J0,K0,L0,D0,M0⟩
      ·obtain V|V:=step53 r 0;linarith only[D,E,J,re,o,ezr,A,B,C,S,I,Q,V];rcases h.uCases with W|⟨W,N0,O0,P0,Q0⟩;obtain j|j:=step53 e 0;linarith only[D,E,J,G0,s,A,B,C,S,I,Q,R,V,j];linarith only[D,f,E,ez,ezr,erz,A,B,C,S,I,V,j];linarith only[D,n,f,E,J,ez,ezr,A,B,C,S,I,W]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv R
       linarith only[o,I,D0]
   ·obtain I|I:=step53 k (-1)
    ·linarith only[D,x,m,F0,J,N,ez,A,B,C,S,K,I]
    ·rcases h.vCases with Q|⟨Q,E0,R0,S0,T0,U0⟩
     ·obtain R|R:=step53 r 0;linarith only[D,E,g,o,ezr,erz,A,B,C,S,I,R];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[D,E,N,ay,ez,erz,A,B,C,S,K,F,Q,R,V];obtain W|W:=step53 e 0;linarith only[D,E,J,N,A,B,C,S,K,I,Q,R,W];linarith only[D,m,E,N,ez,erz,A,B,C,S,K,R,W]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
      linarith only[D,l,C0,E,g,ezr,A,B,C,S,F,E0,ve,vr]
   ·linarith only[D,E,J,g,N,s,ez,erz,A,B,C,S,F,O]
   ·linarith only[D,x,E,J,N,ez,ezr,erz,A,B,C,S,F,O]
   ·linarith only[D,l,E,J,N,ez,ezr,erz,A,B,C,S,F,O]
   ·linarith only[D,l,E,J,N,ez,ezr,erz,A,B,C,S,F,O]
   ·linarith only[D,l,E,J,N,ez,ezr,erz,A,B,C,S,F,O]
  ·rcases h.ucJ with ⟨K,F⟩|⟨K,F⟩|⟨K,F,O,d⟩|⟨K,F,O,d⟩|⟨K,F,O,d⟩|⟨K,F,O,d⟩|⟨K,F,O,d⟩
   ·obtain I|I:=h.byT74 0
    ·linarith only[D,n,f,E,J,ez,ezr,A,B,C,U,K,I]
    ·obtain Q|Q:=step53 k (-1)
     ·linarith only[D,x,m,F0,J,ez,ezr,A,B,C,U,I,Q]
     ·rcases h.vCases with R|⟨R,J0,K0,L0,D0,M0⟩
      ·obtain V|V:=step53 r 0;linarith only[D,E,J,re,o,ezr,A,B,C,U,I,Q,V];rcases h.uCases with W|⟨W,N0,O0,P0,Q0⟩;obtain j|j:=step53 e 0;linarith only[D,E,J,G0,s,A,B,C,U,I,Q,R,V,j];linarith only[D,f,E,ez,ezr,erz,A,B,C,U,I,V,j];linarith only[D,n,f,E,J,ez,ezr,A,B,C,U,I,W]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv R
       linarith only[o,I,D0]
   ·obtain I|I:=step53 k (-1)
    ·linarith only[D,x,m,F0,J,N,ez,A,B,C,U,K,I]
    ·rcases h.vCases with Q|⟨Q,E0,R0,S0,T0,U0⟩
     ·obtain R|R:=step53 r 0;linarith only[D,E,g,o,ezr,erz,A,B,C,U,I,R];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[D,E,N,ay,ez,erz,A,B,C,U,K,F,Q,R,V];obtain W|W:=step53 e 0;linarith only[D,E,J,N,A,B,C,U,K,I,Q,R,W];linarith only[D,m,E,N,ez,erz,A,B,C,U,K,R,W]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
      linarith only[D,l,C0,E,g,ezr,A,B,C,U,F,E0,ve,vr]
   ·linarith only[D,E,J,g,N,s,ez,erz,A,B,C,U,F,O]
   ·linarith only[D,x,E,J,N,ez,ezr,erz,A,B,C,U,F,O]
   ·linarith only[D,l,E,J,N,ez,ezr,erz,A,B,C,U,F,O]
   ·linarith only[D,l,E,J,N,ez,ezr,erz,A,B,C,U,F,O]
   ·linarith only[D,l,E,J,N,ez,ezr,erz,A,B,C,U,F,O]
  ·linarith only[D,t,B0,m,C0,E,g,re,hmin,ezr,erz,A,B]
  ·linarith only[D,t,B0,C0,f,E,G0,re,N,s,hmin,ez,erz,A,C]
  ·linarith only[D,t,B0,C0,E,G0,re,N,s,hmin,ez,erz,az,A,B]
  ·linarith only[D,t,n,f,E,J,g,uv,hmin,ez,kwz,A,B,C]
  ·linarith only[D,t,B0,n,f,E,J,g,uv,hmin,ez,kwz,A,C]
  ·linarith only[D,t,B0,n,f,E,J,N,uv,hmin,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,Q,um,ut,uv,K,uk,ur,ue,yn,ya,ay,cm,rb⟩,I,_,E0,D,_,U,R,O,E,_,N,J,_,_,_,_,G0,_,L0,Q0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,A⟩|⟨C,A,F⟩|⟨C,A,F⟩|⟨C,A⟩;rcases hf with B|B;linarith only[I,E0,E,O,U,N,Q0,D,R,J,uv,hmin,hg,A,B];linarith only[I,E0,E,O,N,G0,L0,D,R,J,K,hmin,hg,C,A,B];linarith only[E0,E,O,U,D,R,J,uv,cm,hmin,ie,gr,her,A,F];rcases hf with B|B;linarith only[I,E,O,N,L0,D,R,J,uv,hmin,hg,C,A,F,B];rcases h.vCases with S|⟨S,J0,N0,K0,O0,P0⟩;linarith only[E,O,G0,D,R,ut,K,cm,hmin,ie,her,C,A,F,B,S];obtain V|V:=step53 r 257;linarith only[hmin,hg,C,B,J0,K0,V];obtain W|W:=h.byR74 128;linarith only[O,V,W];obtain d|d:=step53 k 130;linarith only[I,E,O,G0,D,R,ut,K,ie,her,A,F,B,S,W,d];obtain f|f:=h.byR74 129;linarith only[I,E,O,U,N,D,J,Q,K,hg,C,A,F,B,d,f];obtain g|g:=step53 k 131;linarith only[I,E,N,D,R,J,Q,K,hg,C,A,F,B,S,f,g];obtain j|j:=h.byR74 130;linarith only[I,E,O,U,N,D,J,Q,K,hg,C,A,F,B,g,j];obtain l|l:=step53 k 132;linarith only[I,E,N,D,R,J,Q,K,hg,C,A,F,B,S,j,l];obtain m|m:=h.byR74 131;linarith only[I,E,O,U,N,D,J,Q,K,hg,C,A,F,B,l,m];obtain n|n:=step53 k 133;linarith only[I,E,N,D,R,J,Q,K,hg,C,A,F,B,S,m,n];obtain o|o:=h.byR74 132;linarith only[I,E,O,U,N,D,J,Q,K,hg,C,A,F,B,n,o];obtain s|s:=step53 k 134;linarith only[I,E,N,D,R,J,Q,K,hg,C,A,F,B,S,o,s];obtain t|t:=h.byR74 133;linarith only[I,E,O,U,N,D,J,Q,K,hg,C,A,F,B,s,t];obtain x|x:=step53 k 135;linarith only[I,E,N,D,R,J,Q,K,hg,C,A,F,B,S,t,x];obtain A0|A0:=h.byR74 134;linarith only[I,E,O,U,N,D,J,Q,K,hg,C,A,F,B,x,A0];obtain B0|B0:=step53 k 136;linarith only[I,E,N,D,R,J,Q,K,hg,C,A,F,B,S,A0,B0];obtain C0|C0:=h.byR74 135;linarith only[I,E,O,U,N,D,J,Q,K,hg,C,A,F,B,B0,C0];obtain D0|D0:=step53 k 137;linarith only[I,E,N,D,R,J,Q,K,hg,C,A,F,B,S,C0,D0];linarith only[I,E,O,D,R,J,Q,K,hg,ie,C,A,F,B,S,D0];linarith only[I,E0,E,O,U,N,D,R,J,um,hmin,gr,hw,C,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨W,un,um,f,s,S,uk,ur,ue,yn,ya,ay,O,rb⟩,U,_,K0,B,n,o,F,C,_,L0,I,N,_,_,M0,N0,l,_,V,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step hg
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,D⟩|⟨E,D,K,d⟩|⟨E,D,K,d⟩|⟨E,D,K⟩
   ·rcases nu with A|A;linarith only[U,C,I,l,V,B,F,N,S,hmin,hg,hs,lmu,xmu,E,D,A];linarith only[U,C,I,V,B,F,N,s,hmin,hg,hs,lmu,xmu,E,D,A]
   ·rcases nu with A|A;linarith only[U,C,I,l,V,B,F,N,S,hmin,hg,hs,xmu,E,D,d,A];linarith only[U,C,n,I,B,F,N,s,hmin,hg,hs,xmu,E,D,d,A]
   ·rcases nu with A|A;linarith only[U,C,I,l,V,B,F,N,S,hmin,hg,hs,lmu,xmu,E,d,A];linarith only[U,C,n,I,B,F,f,s,hmin,hg,hk,lmu,xmu,E,d,A]
   ·rcases nu with A|A
    ·linarith only[U,C,o,I,l,V,B,N,W,S,O,hmin,hs,lmu,xmu,K,A]
    ·rcases h.vCases with g|⟨g,t,C0,D0,E0,F0⟩
     ·rcases h.uCases with Q|⟨Q,x,G0,H0,I0⟩;rcases uca nuq with R|⟨R,J0⟩;linarith only[C,o,I,B,F,N,um,O,hmin,hs,J,E,D,K,A,R];obtain j|j:=step53 k (-1);linarith only[C,n,V,W,ie,hk,j];obtain m|m:=step53 b 0;linarith only[B,F,W,f,O,hk,J,D,K,g,Q,R,j,m];linarith only[C,I,B,W,f,O,hk,J,D,K,Q,R,j,m];linarith only[C,B,W,f,uk,O,ie,hk,J,E,D,K,g,Q]
     ·have vr:=hv g
      rcases uca nuq with Q|⟨Q,x⟩;linarith only[C,I,V,B,F,N,S,O,hmin,hs,J,E,D,K,A,t,Q];obtain R|R:=h.byR74 0;linarith only[C,vr,R];linarith only[C,o,B,F,N,S,O,ie,hs,J,D,K,t,Q,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[K0,C,n,I,M0,l,B,F,N,S,O,hmin,hs,hX,J,y,A];linarith only[L0,o,I,B,F,N0,W,f,S,O,hmin,hs,lmu,xmu,J,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,un,um,F,uv,g,uk,ur,ue,yn,ya,ay,d,rb⟩,V,_,W,B,O,U0,S,C,Q,P1,E,n,Q1,_,_,_,j,_,R1,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with U|⟨U,x⟩|⟨U,x⟩|⟨U,x⟩
  ·specialize one U
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,D,K,Q0⟩|⟨I,D,K⟩|⟨I,D,K⟩|⟨I,D⟩|⟨I,D,K,Q0⟩|⟨I,D,K⟩|⟨I,D,K,_⟩|⟨I,D⟩
   ·linarith only[O,E,j,R1,hmin,hg,hw,high.eq,I]
   ·linarith only[V,W,C,O,E,j,B,S,n,um,hmin,hg,high.eq,I,D,K]
   ·rcases h.uCases with A|⟨A,J,N,D0,O0⟩;obtain R|R:=h.byR74 127;linarith only[C,O,E,j,Q1,hmin,hg,la,high.eq,I,R];obtain o|o:=step53 k 127;linarith only[V,Q,C,O,j,B,S,F,g,hg,ie,high.eq,D,K,R,o];obtain f|f:=h.byR74 128;linarith only[C,j,hg,hw,high.eq,I,o,f];obtain m|m:=step53 k 128;linarith only[V,Q,C,O,j,B,S,n,g,hg,ie,high.eq,D,K,f,m];obtain s|s:=h.byR74 129;linarith only[V,Q,C,O,E,F,g,hg,la,hw,high.eq,I,D,K,m,s];obtain t|t:=step53 k 129;linarith only[V,Q,O,E,j,B,S,F,hg,ie,high.eq,D,K,A,s,t];obtain l|l:=h.byR74 130;linarith only[V,Q,C,O,E,F,hg,la,hw,high.eq,I,D,K,A,t,l];obtain B0|B0:=step53 k 130;linarith only[V,Q,O,E,j,B,S,F,hg,ie,high.eq,D,K,A,l,B0];obtain E0|E0:=h.byR74 131;linarith only[V,Q,C,O,E,F,hg,la,hw,high.eq,I,D,K,A,B0,E0];obtain F0|F0:=step53 k 131;linarith only[V,Q,O,E,j,B,S,F,hg,ie,high.eq,D,K,A,E0,F0];obtain G0|G0:=h.byR74 132;linarith only[V,Q,C,O,E,F,hg,la,hw,high.eq,I,D,K,A,F0,G0];obtain H0|H0:=step53 k 132;linarith only[V,Q,O,E,j,B,S,F,hg,ie,high.eq,D,K,A,G0,H0];obtain I0|I0:=h.byR74 133;linarith only[V,Q,C,O,E,F,hg,la,hw,high.eq,I,D,K,A,H0,I0];obtain J0|J0:=step53 k 133;linarith only[V,Q,O,E,j,B,S,F,hg,ie,high.eq,D,K,A,I0,J0];obtain K0|K0:=h.byR74 134;linarith only[V,Q,C,O,E,F,hg,la,hw,high.eq,I,D,K,A,J0,K0];obtain L0|L0:=step53 k 134;linarith only[V,Q,O,E,j,B,S,F,hg,ie,high.eq,D,K,A,K0,L0];obtain M0|M0:=h.byR74 135;linarith only[V,Q,C,O,E,F,hg,la,hw,high.eq,I,D,K,A,L0,M0];obtain N0|N0:=step53 k 135;linarith only[V,Q,O,E,j,B,S,F,hg,ie,high.eq,D,K,A,M0,N0];linarith only[V,Q,O,E,S,F,hg,ie,la,hw,high.eq,I,D,K,A,N0];linarith only[V,Q,C,O,B,S,g,hmin,hg,ie,high.eq,I,D,K,J,N]
   ·linarith only[V,W,Q,C,O,E,B,S,n,g,hmin,hg,la,high.eq,I,D]
   ·rcases h.uCases with A|⟨A,J,N,D0,O0⟩;linarith only[V,O,E,B,S,F,hmin,hg,ie,la,high.eq,I,D,K,Q0,A];linarith only[V,C,O,E,B,S,um,hmin,hg,high.eq,I,D,K,Q0,J,N]
   ·rcases h.uCases with A|⟨A,J,N,D0,O0⟩;obtain R|R:=step53 r 179;linarith only[V,W,C,O,S,F,hmin,hg,ie,la,high.eq,I,D,K,A,R];obtain o|o:=h.byR74 89;linarith only[C,R,o];obtain f|f:=step53 w 336;rcases h.vCases with m|⟨m,A1,I1,B1,J1,K1⟩;linarith only[V,W,C,B,S,F,hg,ie,la,high.eq,D,K,A,o,f,m];linarith only[V,W,C,U0,E,B,F,g,hmin,hg,high.eq,I,D,K,A1,B1];obtain m|m:=step53 k 167;linarith only[V,W,C,O,S,F,hg,ie,la,high.eq,I,D,K,A,f,m];obtain s|s:=h.byR74 90;linarith only[V,W,C,O,F,hg,ie,la,high.eq,I,D,K,A,f,m,s];obtain t|t:=step53 w 340;rcases h.vCases with l|⟨l,C1,L1,M1,N1,O1⟩;linarith only[V,W,C,B,S,F,ie,la,high.eq,I,D,K,A,s,t,l];linarith only[V,W,C,E,B,S,F,hg,high.eq,I,D,K,A,s,l,C1];obtain l|l:=step53 k 169;linarith only[V,W,O,E,S,F,hg,ie,la,high.eq,I,D,K,A,t,l];obtain B0|B0:=h.byR74 91;linarith only[V,W,E,B,S,F,hg,ie,la,high.eq,I,D,K,A,l,B0];linarith only[V,W,O,E,B,S,F,hg,ie,la,high.eq,I,D,K,A,B0];linarith only[V,W,C,O,E,B,S,g,hmin,hg,high.eq,I,D,K,J,N]
   ·linarith only[Q,C,E,B,S,F,uv,d,hmin,high.w2,high.w5,U,I,D,K]
   ·rcases se U I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨A,J⟩|⟨A,J,N,D0⟩|⟨A,J,N,D0⟩|⟨A,J,N,D0,O0⟩|⟨A,J,N,D0,O0⟩;rcases h.vCases with R|⟨R,P0,R0,V0,S0,D1⟩;linarith only[W,Q,E,j,B,g,d,hmin,ie,lm,high.eq,U,I,D,A,R];clear * - A S0;omega;obtain R|R:=h.byR74 84;linarith only[W,Q,C,E,j,B,n,g,d,hmin,high.eq,high.w2,I,D,J,R];obtain o|o:=step53 p 2088;linarith only[W,Q,C,B,F,d,ie,high.eq,U,I,D,A,J,N,D0,R,o];obtain f|f:=step53 k 277;linarith only[W,Q,E,B,F,d,high.eq,high.w2,U,I,D,A,J,N,R,f];obtain m|m:=step53 p 2090;linarith only[W,Q,O,E,B,F,g,d,ie,high.eq,U,I,D,N,D0,f,m];obtain s|s:=step53 w 343;linarith only[W,Q,C,E,B,F,d,high.eq,high.w2,U,I,D,A,N,f,s];obtain t|t:=step53 r 171;linarith only[O,j,ie,N,s,t];obtain l|l:=h.byR74 85;linarith only[C,t,l];linarith only[W,Q,C,B,F,d,ie,high.eq,high.w2,U,I,D,A,J,N,l];rcases h.vCases with R|⟨R,P0,R0,V0,S0,D1⟩;linarith only[W,Q,C,j,B,F,d,hmin,lm,high.eq,U,I,D,A,J,R];linarith only[W,Q,C,B,n,g,d,hmin,high.eq,high.w2,U,I,D,N,R,P0];linarith only[W,Q,C,B,F,d,hmin,ie,lm,high.eq,U,I,D,A,J,N];linarith only[W,Q,C,B,F,d,hmin,ie,lm,high.eq,U,I,D,A,J,N]
    ·linarith only[W,Q,C,E,B,S,F,uv,d,hmin,high.w2,high.w5,U,D,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 U with A|⟨A,J⟩|A;linarith only[W,Q,C,O,E,B,S,n,g,hmin,la,high.eq,U,x,y,A];linarith only[Q,C,O,E,B,S,n,g,hmin,la,high.eq,U,x,y,A,J];linarith only[W,Q,C,U0,E,B,F,g,hmin,lm,high.w2,high.w5,U,x,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 U with A|⟨A,J,N⟩|A;linarith only[W,Q,C,O,E,B,S,n,g,hmin,la,high.eq,U,x,y,A];rcases h.uCases with R|⟨R,P0,R0,V0,S0⟩;rcases h.ubv high with ⟨o,A0⟩|⟨o,A0,C0,T0⟩|⟨o,A0,C0,T0⟩|⟨o,A0,C0,T0,E1⟩|⟨o,A0,C0,T0,E1⟩;linarith only[C,O,E,B,S,g,hmin,la,high.eq,U,x,y,A,J,N,o];rcases h.vCases with f|⟨f,W0,F1,X0,G1,H1⟩;obtain m|m:=h.byR74 255;linarith only[C,U0,E,B,n,g,hmin,lm,la,U,x,y,A,J,N,m];obtain s|s:=step53 k 512;linarith only[C,E,B,F,d,la,high.eq,y,A,J,N,R,A0,f,m,s];obtain t|t:=step53 r 513;linarith only[E,B,n,d,ie,la,high.eq,U,y,A,J,N,R,f,s,t];obtain l|l:=h.byR74 256;linarith only[C,t,l];obtain B0|B0:=step53 k 514;linarith only[C,B,F,d,ie,la,high.eq,y,A,J,N,R,A0,C0,l,B0];obtain E0|E0:=step53 r 515;linarith only[E,j,B,n,d,la,high.eq,U,y,A,J,N,R,f,B0,E0];obtain F0|F0:=h.byR74 257;linarith only[C,E0,F0];obtain G0|G0:=step53 k 516;linarith only[C,B,F,d,ie,la,high.eq,y,A,J,N,R,A0,C0,F0,G0];obtain H0|H0:=step53 r 517;linarith only[E,j,B,n,d,la,high.eq,U,y,A,J,N,R,f,G0,H0];obtain I0|I0:=h.byR74 258;linarith only[C,H0,I0];obtain J0|J0:=step53 k 518;linarith only[C,B,F,d,ie,la,high.eq,y,A,J,N,R,A0,C0,I0,J0];obtain K0|K0:=step53 r 519;linarith only[E,j,B,n,d,la,high.eq,U,y,A,J,N,R,f,J0,K0];obtain L0|L0:=h.byR74 259;linarith only[C,K0,L0];obtain M0|M0:=step53 k 520;linarith only[C,B,F,d,ie,la,high.eq,y,A,J,N,R,A0,C0,L0,M0];obtain N0|N0:=step53 r 521;linarith only[E,j,B,n,d,la,high.eq,U,y,A,J,N,R,f,M0,N0];linarith only[E,B,F,d,ie,la,high.eq,U,y,A,J,N,R,C0,f,N0];linarith only[C,B,n,d,hmin,ie,high.eq,high.w2,U,y,A,J,N,R,C0,f];rcases h.vCases with f|⟨f,W0,F1,X0,G1,H1⟩;linarith only[C,B,S,n,hmin,lm,la,high.eq,U,x,y,J,N,R,A0,f];linarith only[C,B,S,F,g,hmin,high.eq,high.w2,x,y,A,J,N,C0,W0,X0];linarith only[C,O,B,S,F,d,hmin,ie,lm,high.eq,y,A,J,N,R,A0];linarith only[O,E,B,S,F,g,hmin,ie,lm,high.eq,x,y,A,J,N,A0];linarith only[C,E,B,S,g,hmin,high.eq,high.w2,high.w5,x,y,A,J,N,P0,R0];linarith only[W,Q,P1,U0,E,B,n,g,hmin,lm,high.w2,high.w5,U,x,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[W,Q,C,O,E,B,S,n,g,d,hmin,la,high.eq,high.w2,x,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
open ProximityPrize.SubmissionBinaryLower.uiD
section ProofsLocalA64At2048x65


section UnitLocalA64At2048x65
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWl {P:ℤ} (hp0:2048≤P):Rules53 .a P ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨I,K,W,b4⟩|⟨I,K,W,b4,c2⟩|⟨I,K⟩|⟨I,K,W⟩|⟨I,K⟩|⟨I,K,W⟩|⟨I,K,W⟩|⟨I,K⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,I,K,W,b4]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,hmin,ezr,erz,kz,I,K,W,b4,c2]
  ·rcases h.ucJ with ⟨D,B⟩|⟨D,B⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ez,ezr,erz,I,K,B];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,hmin,ez,ezr,I,K,B];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,hz.hw,I,K,j];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,I,K,j];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,hmin,ezr,erz,I,K,a1,j];rcases h.noGPay with F|⟨F,a0⟩|F;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,I,F];linarith only[D,F];obtain N|N:=step53 k 579;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,I,K,j,N];obtain U|U:=h.byH74 128;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,I,K,j,F,N,U];obtain V|V:=step53 k 584;obtain l|l:=step53 p 8209;obtain o|o:=step53 e 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,I,K,j,U,V,o];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,I,K,D,j,U,V,l,o];obtain o|o:=h.byH74 129;obtain a5|a5:=step53 k 583;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,I,K,j,U,a5];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,K,l,o,a5];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,I,K,j,V,o];obtain l|l:=ubV hwke (by decide) 258;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,I,K,j,F,V,l];obtain o|o:=ubV h4 (by decide) 129;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,ez,I,K,j,F,V,l,o];obtain a5|a5:=step53 k 588;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,I,K,j,o,a5];obtain b8|b8:=h.byH74 130;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,I,K,j,F,a5,b8];obtain c1|c1:=step53 k 593;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,I,K,j,b8,c1];obtain c5|c5:=ubV hwke (by decide) 262;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,I,K,j,F,c1,c5];obtain c7|c7:=ubV h4 (by decide) 131;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,ez,I,K,j,F,c1,c5,c7];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,I,K,j,F,c7];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,I,K,j]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,rb,hmin,ez,ezr,erz,I,K,W]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,rb,hmin,ezr,erz,I,K]
  ·obtain D|D:=ubV hwke (by decide) (-1)
   ·linarith only[h.q.hv.1,ez,kwz,D]
   ·rcases h.neg hz with F|⟨F,a0⟩
    ·rcases h.vCases with N|⟨N,s,b2,a7,b9,b6⟩
     ·rcases h.uCases with U|⟨U,a2,a4,a6,c6⟩;rcases h.ucJ with ⟨V,a9⟩|⟨V,a9⟩|⟨V,a9,b1,b7⟩|⟨V,a9,b1,b7⟩|⟨V,a9,b1,b7⟩|⟨V,a9,b1,b7⟩|⟨V,a9,b1,b7⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,hmin,I,K,W,D,N,U,V];obtain l|l:=ubS (ubj a) (by decide) 0;obtain o|o:=step53 e 0;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,I,K,W,D,F,U,o];linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,hmin,I,K,W,D,N,U,a9,l,o];obtain o|o:=step53 w 0;linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,I,K,W,D,N,U,o];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,ez,I,K,W,U,o];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hmin,I,K,W,N,U,a9,b1];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,I,K,W,N,U,a9,b1,b7];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hmin,I,K,W,N,U,a9,b1];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,I,K,W,N,U,a9,b1,b7];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,I,K,W,N,U,a9,b1,b7];rcases h.fix with V|⟨V,a9,b1⟩;linarith only[a2,V];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,hmin,ez,I,K,W,F,N,U,a4,b1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv N
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,I,K,W,F,N,a7,b6,ve]
    ·rcases h.vCases with N|⟨N,s,b2,a7,b9,b6⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,hmin,kwz,I,K,W,D,F,N]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv N
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,I,K,W,F,a0,N,b6,ve]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uk,hmin,ez,kwz,I,K,W]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,I,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨I,K⟩|⟨I,K,W⟩|⟨I,K,W⟩|⟨I,K⟩;rcases hf with D|D;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,hmin,hg,ie,K,D];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,I,K,D];rcases hf with D|D;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,ie,I,W,D];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,K,W,D];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,ie,gr,her,I,K,W];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,gr,her,hw,I,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,O⟩|⟨J,O,S,a3⟩|⟨J,O,S,a3⟩|⟨J,O,S⟩
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,lmu,xmu,J,O,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,lmu,xmu,J,O,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,J,O,S,a3,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hs,J,O,S,a3,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,lmu,xmu,J,a3,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hs,lmu,xmu,J,a3,D]
   ·rcases h.vCases with D|⟨D,B,a1,j,c0,c9⟩
    ·obtain F|F:=step53 w 0;linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hmin,hk,Q,J,O,S,D,F];linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,ue,hmin,hs,Q,J,O,S,F]
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;linarith only[h.q.he.2,vr,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hk,Q,J,O,S,D,c9,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hmin,hs,lmu,xmu,Q,y,D]
   ·rcases uca nuq with F|⟨F,a0⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,cm,hmin,hk,hs,lmu,xmu,Q,y,D,F]
    ·rcases h.bucket hg with N|⟨N,s⟩|⟨N,s⟩|⟨N,s⟩
     ·linarith only[hmin,Q,N]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hmin,hk,hs,rv,xmu,Q,y,F,a0,s]
     ·rcases h.vCases with U|⟨U,a2,a4,a6,c6,d0⟩
      ·obtain V|V:=step53 w 0;linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,cm,hmin,hk,xmu,y,F,a0,N,U,V];linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,ue,cm,hmin,hs,xmu,y,F,a0,N,V]
      ·have vr:=hv U
       obtain V|V:=h.byR74 0;linarith only[h.q.he.2,vr,V];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,hmin,hk,xmu,y,F,a0,N,U,d0,V]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hmin,hk,rv,xmu,y,F,a0,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with Q|⟨Q,a8⟩|⟨Q,a8⟩|⟨Q,a8⟩
  ·specialize one Q
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,O,S,a3⟩|⟨J,O,S⟩|⟨J,O,S⟩|⟨J,O⟩|⟨J,O,S,a3⟩|⟨J,O,S⟩|⟨J,O,S,_⟩|⟨J,O⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,J]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,J]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,hw,high.eq,J,O,S]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,J,O]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,J,O,S,a3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,J,O,S]
   ·rcases h.ubv high with ⟨D,B⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j,c0⟩|⟨D,B,a1,j,c0⟩;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,hmin,lm,high.eq,high.w2,Q,J,O,S,B];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,high.w2,Q,J,O,S,D,a1,j];rcases h.vCases with F|⟨F,a0,b5,b3,c4,c3⟩;obtain N|N:=step53 r 1365;linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,B,F,N];obtain U|U:=ubV hkpe (by decide) 427;linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,Q,J,B,N,U];obtain V|V:=ubV hgap (by decide) 342;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,U,V];obtain l|l:=ubV hwke (by decide) 2226;obtain o|o:=ubV htri (by decide) (-1);linarith only[h.q.he.2,h.q.ha,lm,B,F,o];linarith only[h.q.he.2,high.eq,Q,J,V,l,o];obtain o|o:=ubV hgre (by decide) 1;obtain a5|a5:=h.byH74 128;linarith only[high.eq,Q,J,V,l,a5];obtain b8|b8:=ubV hgap (by decide) 344;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,a5,b8];obtain c1|c1:=ubV hkpe (by decide) 431;linarith only[h.q.ha,lm,high.eq,Q,J,B,F,o,b8,c1];obtain c5|c5:=ubV hgap (by decide) 345;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,c1,c5];obtain c7|c7:=ubV hwke (by decide) 2246;linarith only[high.eq,Q,J,o,c5,c7];obtain d7|d7:=h.byH74 129;linarith only[high.eq,Q,J,c5,c7,d7];obtain d2|d2:=step53 k 1733;linarith only[h.q.he.2,lm,high.eq,Q,J,B,F,d7,d2];obtain d8|d8:=ubV hwke (by decide) 2253;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,J,O,S,D,j,F,d2,d8];obtain d3|d3:=ubV h4 (by decide) 780;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,Q,J,O,S,D,j,F,d2,d8,d3];obtain d9|d9:=ubV hkpe (by decide) 434;linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,Q,J,B,d3,d9];obtain e0|e0:=h.byR74 694;linarith only[h.q.he.2,hg,high.eq,J,d3,d9,e0];obtain e1|e1:=ubV hwke (by decide) 2259;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,e0,e1];obtain e2|e2:=ubV hkpe (by decide) 435;linarith only[h.q.hi,h.q.ha,lm,high.eq,Q,J,B,F,e1,e2];obtain e3|e3:=ubV hgap (by decide) 348;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,e2,e3];obtain e4|e4:=ubV hkpe (by decide) 436;linarith only[h.q.ha,lm,high.eq,Q,J,B,F,o,e3,e4];obtain e5|e5:=ubV hgap (by decide) 349;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,e4,e5];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,o,e5];linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,B,o];linarith only[h.q.he.2,h.q.hi,high.w2,a1,F,a0];linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,Q,J,O,S,D,B,j];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,Q,J,O,S,D,B,j]
   ·rcases se Q J with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,Q,J,O]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,Q,O,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,Q,a8,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,Q,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,Q,a8,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitLocalA64At2048x65
end ProofsLocalA64At2048x65
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBRj:Rules53 .g 256 ⟨615407334101410982655693035520,615407334101410982655693035520,-1018536755694036415753963545600,271170907690022412608420184072,467989777792644424963418173944,-739160685482666837571838358016,-177881106282646314142259892216,0,483417301470452965487436526556,1478321370965333675143676716032,5366300649314266319516547072,7987769357312614808935549952,-250858883624396042863132292334,0,23708667917746600846433715252,1005145856438149363665035781,17000974931566132376266924887⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨O,j,um,S,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,_,E,_,I,s,D0,I0,F,V,R,U,E0,F0,K,Q,J0,x,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,C,B0,C0⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·linarith only[B,O,erz,ezr,D,s,F0,U,I,C,B0,C0]
  ·rcases h.noGPay with l|⟨l,t⟩|l
   ·linarith only[D0,hz.hw,V,az,l,E0,I,R,B]
   ·rcases h.cash67 with J|⟨J,d⟩;clear * - l J;omega;linarith only[x,O,K,R,ezr,D,erz,d,I,av,E,F,C,B]
   ·rcases h.ucJ with ⟨J,d⟩|⟨J,d⟩|⟨J,d,m,W⟩|⟨J,d,m,W⟩|⟨J,d,m,W⟩|⟨J,d,m,W⟩|⟨J,d,m,W⟩
    ·rcases h.cash67 with P|⟨P,n⟩;clear * - J P;omega;linarith only[l,V,R,av,D,n,erz,ezr,K,E,F,C,I,B]
    ·linarith only[l,Q,ez,ezr,R,D,d,U,j,E,F,C,s,B]
    ·rcases h.ucM with P|P|P|P|⟨P,n⟩|P|P|P;clear * - P J;omega;clear * - P d;omega;linarith only[W,ezr,I,erz,D,hz.hw,U,j,E,F,C,P,B];linarith only[P,erz,Q,D,hz.hw,R,I,J,S,E,F,C,K,B];linarith only[P,erz,I,D,U,Q,n,ezr,j,E,F,C,V,B];linarith only[P,U,I,ezr,m,D,erz,V,j,E,F,C,R,B];linarith only[P,R,Q,erz,U,D,V,ezr,j,E,F,C,I,B];linarith only[P,R,ezr,Q,U,D,V,erz,j,E,F,C,I,B]
    ·rcases h.zero66 with P|P|P|P;clear * - P J;omega;clear * - d P;omega;rcases h.zero67 with A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;rcases h.ucM with N|N|N|N|⟨N,o⟩|N|N|N;clear * - J N;omega;clear * - d N;omega;linarith only[K,I,erz,D,ezr,A,U,V,E,F,C,N,B];linarith only[N,erz,ez,Q,D,V,J,I,S,E,F,C,K,B];linarith only[N,erz,o,U,D,V,Q,ezr,j,E,F,C,I,B];linarith only[N,U,I,W,ezr,D,erz,K,O,E,F,C,B];linarith only[N,V,ez,Q,D,erz,U,ezr,j,E,F,C,I,B];linarith only[N,V,Q,R,D,I,erz,ezr,j,E,F,C,U,B];rcases h.ucM with N|N|N|N|⟨N,o⟩|N|N|N;clear * - N J;omega;clear * - d N;omega;linarith only[f,O,K,D,ezr,erz,U,I,E,F,C,N,B];linarith only[N,R,S,K,Q,D,J,erz,V,E,F,C,I,B];linarith only[Q,o,J,K,D,O,erz,I,S,E,F,C,ez,B];linarith only[N,O,W,D,J,erz,ezr,S,E,F,C,K,B];linarith only[N,R,K,erz,D,I,Q,U,ezr,O,E,F,C,B];linarith only[N,erz,Q,O,D,J,R,I,S,E,F,C,K,B];linarith only[W,A,O,D,J,erz,ezr,S,E,F,C,K,B];rcases h.ucM with N|N|N|N|⟨N,o⟩|N|N|N;clear * - N J;omega;clear * - d N;omega;linarith only[A,K,O,erz,D,ezr,W,U,I,E,F,C,N,B];linarith only[R,V,I,K,erz,D,N,Q,S,E,F,C,J,B];linarith only[erz,O,J,ez,D,Q,o,I,S,E,F,C,K,B];linarith only[ezr,I,W,D,erz,N,U,K,O,E,F,C,B];linarith only[N,erz,R,D,I,Q,U,ezr,O,E,F,C,K,B];linarith only[N,erz,Q,O,D,J,R,I,S,E,F,C,K,B];rcases h.ucM with N|N|N|N|⟨N,o⟩|N|N|N;clear * - N J;omega;clear * - d N;omega;linarith only[A,K,W,O,D,ezr,erz,U,I,E,F,C,N,B];linarith only[K,R,V,Q,erz,D,N,I,S,E,F,C,J,B];linarith only[I,erz,ez,D,U,V,ezr,o,j,E,F,C,Q,B];linarith only[erz,N,W,ezr,O,D,K,J,S,E,F,C,B];linarith only[I,erz,ezr,ez,D,U,V,N,j,E,F,C,Q,B];linarith only[N,erz,Q,O,D,J,R,I,S,E,F,C,K,B];rcases h.zero67 with A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;linarith only[s,erz,K,I,m,D,P,A,J,S,E,F,C,B];linarith only[U,f,P,I,K,D,ezr,O,E,F,C,erz,B];linarith only[W,A,I,D,U,V,ezr,O,E,F,C,erz,B];linarith only[A,P,ezr,I,D,W,V,U,O,E,F,C,erz,B];linarith only[A,P,U,m,I,D,K,ezr,O,E,F,C,erz,B]
    ·linarith only[W,J,ez,O,erz,D,m,I,V,S,E,F,C,B]
    ·rcases h.zero67 with P|P|P|⟨P,n⟩|P|P|P;clear * - P J;omega;clear * - P d;omega;rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - A d;omega;linarith only[K,I,ezr,D,hz.hw,P,erz,S,E,F,C,A,B];linarith only[Q,A,ez,erz,D,I,K,J,S,E,F,C,V,B];linarith only[ezr,f,Q,I,D,erz,V,U,j,E,F,C,R,B];linarith only[W,A,V,R,U,D,I,ezr,O,E,F,C,erz,B];linarith only[A,I,ez,Q,erz,D,V,ezr,O,E,F,C,U,B];linarith only[A,I,ez,Q,erz,D,V,ezr,O,E,F,C,U,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;linarith only[n,erz,O,D,K,ezr,U,I,E,F,C,A,B];linarith only[R,ezr,erz,Q,V,D,S,A,K,I,E,F,C,B];linarith only[f,erz,Q,O,D,K,ezr,U,I,E,F,C,R,B];linarith only[W,A,I,K,D,erz,R,J,S,E,F,C,O,B];linarith only[ezr,Q,I,erz,V,D,R,A,U,j,E,F,C,B];linarith only[A,Q,K,I,D,erz,R,J,S,E,F,C,O,B];linarith only[W,P,I,R,D,erz,K,O,J,S,E,F,C,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;linarith only[P,K,O,erz,D,ezr,W,U,I,E,F,C,A,B];linarith only[K,R,V,Q,erz,D,A,I,S,E,F,C,J,B];linarith only[ezr,Q,erz,f,O,D,K,U,I,E,F,C,R,B];linarith only[K,O,A,I,D,erz,W,J,S,E,F,C,R,B];linarith only[A,R,I,K,D,erz,Q,O,J,S,E,F,C,B];linarith only[A,R,Q,I,D,erz,K,O,J,S,E,F,C,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - A d;omega;linarith only[P,K,O,ezr,D,W,erz,U,I,E,F,C,A,B];linarith only[K,R,V,Q,erz,D,A,I,S,E,F,C,J,B];linarith only[V,O,ez,I,D,erz,f,J,S,E,F,C,Q,B];linarith only[ezr,A,V,I,D,W,R,K,S,E,F,C,erz,B];linarith only[erz,V,I,A,D,Q,R,U,j,E,F,C,ezr,B];linarith only[A,R,Q,I,D,erz,K,O,J,S,E,F,C,B]
    ·rcases h.zero67 with P|P|P|⟨P,n⟩|P|P|P;clear * - P J;omega;clear * - P d;omega;rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - A d;omega;linarith only[K,I,ezr,D,hz.hw,P,S,erz,E,F,C,A,B];linarith only[Q,A,ez,erz,D,I,K,J,S,E,F,C,V,B];linarith only[R,f,Q,D,I,V,ezr,U,j,E,F,C,erz,B];linarith only[W,A,ez,erz,I,D,V,U,O,E,F,C,ezr,B];linarith only[A,I,Q,U,D,ez,V,ezr,O,E,F,C,erz,B];linarith only[A,I,ez,Q,U,D,V,ezr,O,E,F,C,erz,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;linarith only[n,O,K,D,ezr,erz,U,I,E,F,C,A,B];linarith only[Q,R,K,S,D,I,A,J,erz,E,F,C,hz.hw,B];linarith only[f,O,Q,K,D,ezr,erz,U,I,E,F,C,R,B];linarith only[W,I,K,D,erz,R,A,J,S,E,F,C,O,B];linarith only[I,erz,O,K,D,ez,Q,A,J,S,E,F,C,B];linarith only[A,erz,I,K,D,Q,R,J,S,E,F,C,O,B];linarith only[W,P,O,R,D,erz,K,J,S,E,F,C,I,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;linarith only[P,erz,O,K,D,ezr,W,U,I,E,F,C,A,B];linarith only[K,R,Q,J,D,V,A,I,S,E,F,C,erz,B];linarith only[erz,f,O,Q,K,D,ezr,U,I,E,F,C,R,B];linarith only[R,A,O,K,erz,D,W,J,S,E,F,C,I,B];linarith only[A,K,O,R,D,erz,Q,J,S,E,F,C,I,B];linarith only[A,erz,O,K,D,Q,R,J,S,E,F,C,I,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - A d;omega;linarith only[P,ezr,O,K,D,W,erz,U,I,E,F,C,A,B];linarith only[K,R,V,Q,D,erz,A,I,S,E,F,C,J,B];linarith only[V,I,O,ez,D,Q,f,J,S,E,F,C,erz,B];linarith only[R,erz,O,A,D,W,K,J,S,E,F,C,I,B];linarith only[V,erz,A,ez,D,Q,I,U,j,E,F,C,ezr,B];linarith only[A,erz,I,R,D,Q,K,J,S,E,F,C,O,B]
  ·rcases h.noGPay with l|⟨l,t⟩|l;linarith only[D0,hz.hw,az,l,E0,I,R,V,B];linarith only[t,J0,I,O,K,D,erz,R,x,ezr,E,F,C,B];linarith only[l,K,ez,az,hz.hw,D,erz,I,S,E,F,C,ezr,B]
  ·linarith only[rb,hz.hw,K,az,x,D,erz,I,ezr,E,F,C,ez,B]
  ·linarith only[I0,ez,kwz,D,s,uk,F0,S,E,F,C,kz,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,f,I,t,O,x,ur,ue,yn,ya,ay,P,rb⟩,E,_,F,_,V,R,S,_,J,W,L0,M0,U,K,_,_,o,d,_,s⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,j⟩|⟨A,B,j⟩|⟨A,B⟩;rcases h.fix with C|⟨C,l,A0⟩;rcases hf with D|D;obtain N|N:=h.byR74 255;linarith only[C,D,V,d,N,E,O,L0,lf,s,I,F,J,B,hg];obtain Q|Q:=ubV hb0 (by decide) (-49);linarith only[P,N,x,s,ie,E,R,lf,t,C,F,J,B,Q];linarith only[O,P,C,ie,E,d,R,Q,s,I,F,J,B,N];linarith only[A,D,ie,S,o,E,U,W,V,K,O,I,F,J,B,hg];rcases hf with D|D;linarith only[ie,D,A0,s,l,d,E,W,K,o,F,J,B,x,hg];linarith only[W,D,S,A,V,C,E,U,O,ie,K,un,F,J,B,hg];rcases hf with C|C;linarith only[S,A,R,E,U,ie,C,K,W,I,F,J,B,f,hg];rcases h.far1 hg more A with D|D;obtain N|N:=step53 r 281;linarith only[V,A,ie,S,o,E,U,O,C,K,M0,N,F,D,B,hg];rcases h.uCases with Q|⟨Q,B0,C0,F0,G0⟩;obtain m|m:=step53 k 115;linarith only[A,ie,m,P,S,E,U,V,K,Q,I,F,D,B,N];rcases h.vCases with n|⟨n,D0,H0,I0,J0,K0⟩;linarith only[P,A,n,R,ie,N,m,E,K,Q,I,F,D,B];linarith only[hg,A,n,R,S,E,U,D0,C,K,Q,I,F,D,B,ie];linarith only[hg,A,W,C0,B0,S,E,U,t,C,K,ie,F,D,B,V];linarith only[V,A,P,ie,o,C,U,S,W,K,O,I,F,J,B,D];rcases id hp with C|⟨C,l⟩|C;clear * - C A;omega;linarith only[K,S,ie,her,E,U,W,P,R,I,l,J,j,f,A];linarith only[hw,d,ie,her,E,P,R,O,I,F,J,j,f,C];linarith only[hw,d,ie,her,E,I,P,O,R,F,J,j,f,A];linarith only[hw,d,ie,her,E,O,P,R,I,F,J,B,f,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨l,m,V,C,n,Q,o,d,s,t,x,ay,W,rb⟩,K,_,_,_,S,P,E,_,_,J,_,_,F,I,f,_,U,_,j,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,D⟩|⟨B,D,R,N⟩|⟨B,D,R,N⟩|⟨B,D,R⟩;rcases nu with A|A;linarith only[hk,J,E,U,A,K,F,ie,S,I,Q,C,B,hX,D,lmu,hg];linarith only[E,hk,P,A,K,F,ie,I,J,C,B,hX,D,lmu,V,hg];rcases nu with A|A;linarith only[hk,J,E,U,A,K,F,ie,S,I,Q,C,N,B,hg,xmu,D];linarith only[E,hk,P,A,K,F,ie,I,J,C,N,B,hg,xmu,V,D];rcases nu with A|A;linarith only[hk,J,E,U,B,K,F,ie,S,I,Q,C,hg,A,xmu,lmu,N];linarith only[E,hk,P,B,K,F,ie,I,J,C,hg,A,xmu,lmu,V,N];linarith only[f,J,d,ie,K,F,E,P,I,hk,C,D,W,B,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,J,E,U,A,S,F,ie,W,I,Q,C,y,hX,hL,lmu,O];linarith only[E,hk,P,A,ie,F,j,W,I,d,C,y,rv,xmu,lmu,O]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,R,uv,t,uk,ur,ue,yn,ya,ay,J,rb⟩,f,_,U,_,W,P,m,K0,F,V,C0,Y0,l,n,_,_,s,A0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,G0⟩|⟨K,G0⟩|⟨K,G0⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,N,P0⟩|⟨A,B,N⟩|⟨A,B,N⟩|⟨A,B⟩|⟨A,B,N,P0⟩|⟨A,B,N⟩|⟨A,B,N,_⟩|⟨A,B⟩
   ·linarith only[hw,high.eq,l,C0,W,m,s,A,hg]
   ·linarith only[W,s,C0,A,l,hw,m,high.eq,hg]
   ·linarith only[hw,W,R,t,ie,m,f,l,s,hg,high.eq,n,B,F,N,A]
   ·obtain C|C:=step53 r 230;obtain E|E:=h.byR74 114;linarith only[E,high.eq,K0,W,s,m,l,hg,C0,A];linarith only[E,high.eq,m,s,C,l,A,hg,W,ie];rcases h.uCases with E|⟨E,d,D0,Q0,R0⟩;obtain D|D:=h.byR74 115;rcases h.vCases with I|⟨I,B0,E0,F0,V0,Z0⟩;linarith only[D,n,E,C,A,f,l,I,m,J,R,U,F,B,P];linarith only[D,A,K0,F0,B0,hg,high.eq];obtain I|I:=step53 k 141;linarith only[D,J,n,E,I,ie,f,l,m,R,U,F,B,W,A];linarith only[D,V,I,n,P,f,A,J,R,U,F,B,E,ie];obtain D|D:=step53 k 141;obtain I|I:=step53 e 0;linarith only[m,W,ie,D,l,hg,D0,high.eq,I,A];linarith only[hg,W,d,C0,m,f,l,I,D0,high.eq,um,U,F,B,n,A];rcases h.fix with I|⟨I,B0,E0⟩;clear * - d I;omega;rcases h.cash67 with Q|⟨Q,W0⟩;clear * - Q d;omega;obtain j|j:=step53 r 232;linarith only[j,D0,D,hg,high.eq,A];linarith only[n,P,D,high.eq,uv,J,f,V,W0,j,U,F,B,E,A]
   ·linarith only[l,high.eq,m,V,W,f,ie,n,hg,t,Y0,un,B,N,P0,A]
   ·obtain C|C:=h.byR74 89;obtain E|E:=step53 k 165;linarith only[high.eq,W,C0,s,m,l,hg,E,A];linarith only[la,l,t,E,high.eq,f,s,n,hg,C,Y0,un,U,B,N,A];rcases h.uCases with E|⟨E,d,D0,Q0,R0⟩;rcases h.ueM high with ⟨D,H0⟩|D|⟨D,H0,L0,S0⟩|⟨D,H0,L0,S0⟩;obtain I|I:=h.byT74 0;linarith only[D,E,I];obtain Q|Q:=step53 k 166;linarith only[E,l,m,C,f,J,I,W,n,Q,U,B,N,ie,A];linarith only[C,E,f,I,Q,V,n,J,P,U,B,N,ie,A];linarith only[ie,high.eq,C,n,V,J,K,E,P,R,U,B,N,D,A];linarith only[R,high.eq,E,m,ie,f,l,hg,n,W,H0,U,B,N,V,A];linarith only[A0,K0,high.eq,m,C0,f,l,L0,hg,E,R,U,B,N,W,A];linarith only[l,high.eq,m,n,D0,ie,f,V,hg,d,W,U,B,N,uv,A]
   ·rcases h.ubv high with ⟨C,O⟩|⟨C,O,o,S⟩|⟨C,O,o,S⟩|⟨C,O,o,S,I0⟩|⟨C,O,o,S,I0⟩;rcases h.cash67 with E|⟨E,d⟩;clear * - C E;omega;obtain D|D:=h.byR74 85;obtain I|I:=h.byT74 87;obtain Q|Q:=step53 r 170;linarith only[ie,hg,s,W,C0,lm,Q];linarith only[A0,J,Q,high.w2,D,K,I,d,lm,high.eq,t,B,F,N,A];obtain Q|Q:=step53 r 170;linarith only[hg,C0,W,Q,s,lm,ie];linarith only[J,D,high.w2,high.eq,lm,f,ie,d,Q,t,A0,B,F,N,A];rcases h.uCases with I|⟨I,B0,E0,F0,V0⟩;obtain Q|Q:=step53 k 213;linarith only[W,J,high.eq,ie,K,D,d,A0,Q,I,B,F,N,lm,A];rcases h.vCases with j|⟨j,A1,B1,C1,X0,D1⟩;obtain x|x:=ubS (ubj a) (by decide) 0;linarith only[A0,P,x,V,ay,high.eq,K,ie,d,A,I,B,F,N,D,J];obtain M0|M0:=step53 T 347;linarith only[M0,P,A,ya,high.eq,f,j,d,x,Q,I,B,F,N,V,J];linarith only[Q,M0,J,D,high.eq,f,j,V,A0,P,B,F,N,I,A];clear * - C X0;omega;obtain Q|Q:=step53 k 213;obtain j|j:=ubS (ubj a) (by decide) 1;linarith only[W,high.eq,D,ay,lm,K,j,Q,ie,A];obtain x|x:=step53 r 172;linarith only[W,ie,lm,x,j,hg,D,ya];linarith only[W,J,high.eq,high.w5,A0,K,d,x,Q,um,B,F,N,ie,A];obtain j|j:=step53 r 172;linarith only[Q,E0,high.eq,j,A,hg];obtain x|x:=h.byR74 86;linarith only[A0,x,A,J,uv,P,d,f,Q,I,B,F,N,j,high.eq];linarith only[A0,P,A,V,high.eq,x,uv,d,Q,f,I,B,F,N,J];obtain E|E:=h.byR74 85;obtain D|D:=step53 r 170;linarith only[W,C0,O,D,lm,hg,high.eq,s];linarith only[S,high.eq,D,o,ie,J,K,high.w2,C,R,B,F,N,E,A];rcases h.vCases with D|⟨D,H0,L0,S0,E1,F1⟩;rcases h.ueM high with ⟨I,B0⟩|I|⟨I,B0,E0,F0⟩|⟨I,B0,E0,F0⟩;clear * - C I;omega;linarith only[S,high.eq,V,P,ie,K,J,E,C,R,B,F,N,I,A];obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[B0,ay,Q];obtain j|j:=step53 p 829;linarith only[F0,high.eq,D,j,ie,E,K,O,J,C,R,B,F,N,A];linarith only[O,high.eq,D,V,f,B0,j,P,C,R,B,F,N,J,A];linarith only[F0,D,O,P,high.eq,K,J,E0,C,R,B,F,N,E,A];linarith only[S,ie,D,high.eq,K,P,J,E,uv,R,B,F,N,H0,A];rcases h.vCases with E|⟨E,d,D0,Q0,R0,G1⟩;obtain D|D:=step53 k 213;linarith only[lm,E,K,K0,O,D,high.eq,A];linarith only[S,high.eq,o,hg,f,D,O,E,C,R,B,F,N,P,A];linarith only[P,o,high.w2,K0,E,d];linarith only[S,P,V,high.eq,lm,K,O,J,C,R,B,F,N,ie,A];linarith only[S,V,J,O,high.eq,K,P,lm,C,R,B,F,N,ie,A]
   ·rcases se K A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨C,O⟩|⟨C,O,o,S⟩|⟨C,O,o,S⟩|⟨C,O,o,S,I0⟩|⟨C,O,o,S,I0⟩;rcases h.cash67 with E|⟨E,d⟩;clear * - C E;omega;obtain D|D:=h.byR74 85;linarith only[W,J,t,high.w2,D,f,A0,d,lm,ie,un,U,F,y7,A];linarith only[A0,J,D,high.eq,K,P,d,t,ie,V,U,F,y7,lm,A];linarith only[S,high.eq,P,O,V,K,J,W,C,R,U,F,y7,high.w2,A];linarith only[S,P,J,O,high.w2,K,ie,C,lm,R,U,F,y7,high.eq,A];linarith only[S,P,V,high.eq,lm,K,O,J,C,R,U,F,y7,ie,A];linarith only[S,P,J,O,V,K,high.eq,lm,C,R,U,F,y7,ie,A]
    ·rcases h.ubv high with ⟨C,O⟩|⟨C,O,o,S⟩|⟨C,O,o,S⟩|⟨C,O,o,S,I0⟩|⟨C,O,o,S,I0⟩;rcases h.cash67 with E|⟨E,d⟩;clear * - C E;omega;linarith only[A0,J,V,ie,high.eq,K,P,d,high.w2,t,lm,U,F,B,ge8];linarith only[S,high.eq,W,O,V,K,J,P,high.w2,t,R,U,F,B,ge8];linarith only[S,ie,J,O,P,K,high.w2,C,lm,R,U,F,B,high.eq,ge8];linarith only[S,lm,V,high.eq,O,K,P,J,C,R,U,F,B,ie,ge8];linarith only[S,P,J,O,V,K,high.eq,lm,C,R,U,F,B,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,high.eq,V,G0,s,lm,l,ie,m,n,t,R,U,F,y,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,G0,V,s,lm,high.eq,l,ie,m,n,t,R,U,F,y,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,high.eq,V,s,G0,lm,l,ie,m,n,t,R,U,F,y,K]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
section ProofsH16PassP267
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChc:Rules53 .p 16 ⟨576214657,288103274,-272386279,100000200,123622022,-223621622,-65989593,3424552,6050555,50,0,100000000,-58930621,20,5977962,3025253,4323844⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,D,j,E,l,m,n,o,s,K,t,g,x,rb⟩,F,P,N,I,O,J,Q,W,R,_,_,_,_,_,d,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,S⟩|⟨A,B,C,S,f⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩;linarith only[F,J,O,I,Q,P,D,E,K,ezr,erz,A,B,C,S];linarith only[F,J,O,I,Q,D,E,K,ezr,erz,A,B,C,S,f];linarith only[F,N,R,J,O,d,I,P,V,D,E,K,erz,A,B];linarith only[F,N,R,J,O,d,I,V,D,E,K,erz,A,B,C];linarith only[F,N,R,J,O,d,I,P,V,D,E,K,erz,A,B];obtain U|U:=h.byR74 1;linarith only[O,ez,kwz,A,U];linarith only[F,N,W,J,I,Q,P,D,E,g,ez,az,A,B,C,U];linarith only[F,N,R,W,J,I,Q,D,E,K,ez,kwz,A,B,C];linarith only[F,N,R,W,J,I,Q,P,D,E,K,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,D,g,E,U,j,l,m,n,F,o,s,I,t⟩,_,J,R,K,V,N,S,O,P,_,_,_,_,_,_,_,W,_,_,d⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,A⟩|⟨C,A,Q⟩|⟨C,A,Q⟩|⟨C,A⟩;rcases hf with B|B;linarith only[R,P,O,N,d,K,S,J,D,E,U,F,I,hg,A,B];linarith only[R,P,O,N,V,W,K,S,J,D,E,F,I,hg,C,A,B];rcases hf with B|B;linarith only[R,P,O,N,K,S,J,D,E,U,F,I,hg,A,Q,B];linarith only[R,P,O,N,V,W,K,S,J,D,E,F,I,hg,A,Q,B];linarith only[P,O,N,K,S,J,D,E,U,F,I,gr,her,C,A,Q];linarith only[R,P,O,N,K,J,D,E,U,F,I,gr,her,hw,C,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,O,um,P,o,av,uk,ur,ue,C,ya,ay,cm,rb⟩,R,F,_,J,f,K,N,I,_,_,_,n,_,_,B0,_,l,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,E⟩|⟨D,E,Q,U⟩|⟨D,E,Q,U⟩|⟨D,E,Q⟩
   ·rcases nu with A|A;linarith only[R,I,K,f,l,J,N,F,O,P,C,hg,hk,hL,hX,D,E,A];linarith only[R,I,K,J,N,F,O,P,o,C,hg,hk,hL,hX,D,E,A]
   ·rcases nu with A|A;linarith only[R,I,K,f,l,J,N,F,O,P,C,hg,hk,D,E,Q,U,A];linarith only[R,I,K,J,N,F,O,P,o,C,hg,hk,D,E,Q,U,A]
   ·rcases h.vCases with A|⟨A,m,s,t,x,d⟩
    ·rcases nu with B|B;linarith only[R,I,K,f,l,J,N,F,O,P,C,hg,hk,D,E,Q,U,B];linarith only[R,I,K,J,N,F,O,P,C,hg,hk,D,E,Q,U,A,B]
    ·have vr:=hv A
     rcases nu with B|B;linarith only[R,I,K,J,N,F,n,C,hg,hk,D,E,Q,U,A,m,d,B];linarith only[R,I,K,J,N,F,n,C,hg,hk,D,E,Q,U,A,d,B]
   ·rcases h.vCases with A|⟨A,m,s,t,x,d⟩
    ·obtain B|B:=step53 w 0;linarith only[R,K,B0,J,F,W,O,P,C,hk,S,D,E,Q,A,B];obtain g|g:=step53 k 0;obtain j|j:=step53 b 0;linarith only[R,I,f,N,F,O,P,C,hs,S,D,E,Q,B,g,j];linarith only[R,I,J,N,F,W,O,P,C,hk,S,D,E,Q,A,j];linarith only[R,I,K,J,F,O,P,C,hk,S,D,E,Q,A,B,g]
    ·have vr:=hv A
     obtain B|B:=h.byR74 0;linarith only[I,vr,B];linarith only[R,I,K,J,N,F,n,C,hk,S,D,E,Q,A,d,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[I,K,f,l,J,N,F,O,P,C,cm,hk,hX,lmu,xmu,S,y,A];rcases h.bucket hg with B|⟨B,V⟩|⟨B,V⟩|⟨B,V⟩;clear * - S B;omega;linarith only[I,K,J,N,F,W,O,P,C,hk,rv,lmu,xmu,S,y,A,V];linarith only[I,K,J,N,F,W,O,P,C,hk,rv,lmu,xmu,y,A,B,V];linarith only[I,K,J,N,F,W,O,P,C,hk,rv,lmu,xmu,y,A,B,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,U,um,Q,uv,av,uk,ur,ue,N,ya,s,cm,rb⟩,W,E,P,F,j,K,d,D,O,_,t,g,H0,_,_,_,o,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,S⟩|⟨A,S⟩|⟨A,S⟩
  ·specialize one A
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,J,f,A0⟩|⟨I,J,f⟩|⟨I,J,f⟩|⟨I,J⟩|⟨I,J,f,A0⟩|⟨I,J,f⟩|⟨I,J,f,_⟩|⟨I,J⟩
   ·linarith only[j,t,o,H0,d,hg,hw,high.eq,I]
   ·linarith only[j,t,o,H0,d,hg,hw,high.eq,I]
   ·linarith only[W,O,D,j,t,d,E,U,Q,N,hg,la,hw,high.eq,I,J,f]
   ·linarith only[W,P,O,D,K,j,F,d,E,U,Q,N,hg,la,high.eq,I,J]
   ·obtain C|C:=step53 r 13;linarith only[W,D,K,j,F,E,U,Q,N,hg,la,high.eq,I,J,f,A0,C];linarith only[W,D,K,F,d,E,U,Q,N,hg,la,high.eq,I,J,f,A0,C]
   ·obtain C|C:=h.byR74 5;linarith only[W,P,D,j,o,F,E,U,Q,N,hg,la,high.eq,I,J,f,C];rcases h.vCases with B|⟨B,R,l,x,C0,G0⟩;linarith only[W,P,D,K,F,d,E,U,Q,s,high.eq,A,I,J,f,C,B];linarith only[W,P,K,F,E,g,N,ie,high.eq,A,I,J,f,C,B,R,G0]
   ·linarith only[W,O,D,K,F,E,U,Q,s,lm,high.eq,high.w2,high.w5,A,I,J,f]
   ·rcases se A I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with C|⟨C,m,D0,E0,F0,n⟩;rcases h.ubv high with ⟨B,R⟩|⟨B,R,l,x⟩|⟨B,R,l,x⟩|⟨B,R,l,x,C0⟩|⟨B,R,l,x,C0⟩;linarith only[W,P,O,D,K,o,F,E,av,N,lm,high.eq,A,I,J,C,B];obtain V|V:=step53 k 17;linarith only[W,P,O,o,F,E,g,Q,N,lm,high.eq,A,I,J,C,l,V];linarith only[W,P,O,D,K,o,F,E,g,Q,N,high.eq,A,J,eq7,C,V];obtain V|V:=step53 k 17;linarith only[D,lm,high.eq,A,I,C,R,V];linarith only[W,P,O,D,K,o,F,E,g,Q,N,high.eq,A,J,eq7,C,V];linarith only[W,P,O,D,t,F,E,g,Q,s,lm,high.eq,A,I,J,C,R];linarith only[W,P,O,D,t,F,E,g,Q,s,lm,high.eq,A,I,J,C,R];linarith only[W,P,O,D,K,F,E,g,N,high.eq,high.w2,A,I,J,C,m,n]
    ·linarith only[W,P,O,D,K,F,E,U,Q,s,lm,high.eq,high.w2,high.w5,A,J,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with C|⟨C,m,D0,E0,F0,n⟩;rcases hb2 A with B|⟨B,R⟩|B;linarith only[P,O,D,K,j,F,d,E,U,Q,N,la,high.eq,A,S,y,B];linarith only[O,D,K,j,F,d,E,U,Q,N,la,high.eq,A,S,y,B,R];obtain V|V:=step53 r 21;linarith only[P,O,D,j,o,F,E,U,Q,N,lm,high.w2,A,S,y,B,V];obtain B0|B0:=h.byR74 10;linarith only[D,V,B0];linarith only[P,O,D,K,F,E,U,Q,s,high.eq,high.w5,A,S,y,C,B,B0];rcases hb2 A with B|⟨B,R⟩|B;linarith only[P,O,D,K,F,d,E,g,N,high.eq,A,S,y,C,m,n,B];linarith only[O,D,K,F,d,E,g,N,high.eq,A,S,y,C,m,n,B,R];linarith only[P,O,D,K,F,E,g,N,high.eq,high.w2,A,S,y,C,m,n,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with C|⟨C,m,D0,E0,F0,n⟩;rcases hb3 A with B|⟨B,R,l⟩|B;linarith only[P,O,D,K,j,F,d,E,U,Q,N,la,high.eq,A,S,y,B];obtain V|V:=h.byR74 15;linarith only[D,j,t,o,lm,A,V];linarith only[D,K,F,d,E,U,Q,s,high.eq,A,S,y,C,B,R,l,V];linarith only[P,O,D,K,o,F,E,U,Q,N,lm,high.eq,A,S,y,C,B];rcases hb3 A with B|⟨B,R,l⟩|B;linarith only[P,O,D,K,F,d,E,g,N,high.eq,A,S,y,C,m,n,B];linarith only[D,K,F,E,g,N,high.eq,high.w2,A,S,y,C,m,n,B,R,l];linarith only[P,O,D,K,F,E,g,N,high.eq,high.w2,A,S,y,C,m,n,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,O,D,K,F,d,E,U,Q,N,lm,la,high.eq,high.w2,A,S,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof

end ProofsH16PassP267


section ProofsH16PassF167
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChW:Rules53 .f 16 ⟨446484530,163111762,-409856911,100000200,119849754,-182572903,-45846919,0,39805591,239311066,0,100000000,-86731436,20,5097229,0,2211419⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,W,um,J,n,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,B,C,D,E,j,I,R,S,_,l,K0,O,_,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[B,I,j,E,C,W,J,ezr,erz,kz,t0,l0,y0]
  ·linarith only[B,D,l,I,j,E,C,W,J,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   obtain d|d:=h.byR74 1
   ·linarith only[j,ez,kwz,tf,d]
   ·obtain P|P:=ubV hb0 (by decide) (-2)
    ·obtain Q|Q:=h.byR74 3
     ·linarith only[j,ez,kwz,P,Q]
     ·obtain A|A:=ubV hb0 (by decide) (-3)
      ·linarith only[B,D,S,I,E,C,W,J,ez,kz,kwz,y0,A]
      ·rcases h.neg hz with F|⟨F,K⟩
       ·rcases h.vCases with U|⟨U,C0,D0,o,E0,s⟩
        ·linarith only[B,D,S,I,E,R,C,W,J,y0,Q,A,U]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
         linarith only[B,D,I,E,C,O,y0,P,F,U,o,s,ve]
       ·linarith only[B,D,I,E,C,W,J,n,ez,y0,P,F,K]
    ·rcases h.neg hz with Q|⟨Q,m⟩
     ·rcases h.vCases with A|⟨A,F0,G0,t,H0,x⟩
      ·rcases h.ucJ with ⟨F,K⟩|⟨F,K⟩|⟨F,K,N,g⟩|⟨F,K,N,g⟩|⟨F,K,N,g⟩|⟨F,K,N,g⟩|⟨F,K,N,g⟩;linarith only[B,D,S,I,E,R,C,uk,y0,d,P,A,F];obtain U|U:=ubS (ubj a) (by decide) 0;obtain V|V:=step53 w 0;linarith only[B,D,l,I,E,C,O,J,y0,d,P,A,V];linarith only[B,D,j,K0,R,C,O,J,ay,ez,tf,y0,K,U,V];obtain V|V:=step53 w 0;linarith only[B,D,l,I,E,C,O,J,y0,d,P,A,V];linarith only[B,D,S,j,E,R,C,O,J,ez,tf,y0,V];linarith only[B,D,S,I,E,R,C,O,J,tf,y0,A,K,N];linarith only[B,D,S,I,E,R,C,O,J,tf,y0,A,K,N];linarith only[B,D,S,I,E,R,C,O,J,tf,y0,A,K,N];linarith only[B,D,S,I,E,R,C,O,J,tf,y0,A,K,N];linarith only[B,D,S,I,E,R,C,O,J,tf,y0,A,K,N]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv A
       linarith only[B,D,I,E,C,O,tf,y0,Q,A,t,x,ve]
     ·obtain A|A:=h.byR74 2
      ·rcases h.vCases with F|⟨F,K,N,g,I0,J0⟩
       ·linarith only[B,D,I,E,C,W,J,y0,d,P,Q,m,F]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
        linarith only[tf,m,A,F,ve]
      ·linarith only[B,D,l,I,E,C,W,J,n,y0,P,Q,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,C,j,D,R,P,l,m,n,V,W,o,E,s⟩,_,I,N,J,_,Q,O,_,_,d,U,_,_,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,B⟩|⟨K,B⟩;rcases more (by omega) with A|A;linarith only[N,Q,J,O,I,C,D,P,V,W,E,hg,ie,K,B,A];linarith only[N,U,J,O,I,C,D,R,E,hg,ie,K,B,A];rcases hf with A|A;linarith only[N,U,J,O,I,C,D,R,E,hg,ie,K,B,A];rcases hp with F|⟨F,S⟩|F;linarith only[N,d,Q,J,O,I,C,D,P,E,hg,ie,B,A,F];linarith only[Q,J,O,I,C,D,P,E,hg,ie,ef,B,A,F,S];linarith only[N,Q,J,I,C,D,R,P,E,ie,her,hw,B,A,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,C,um,D,g,j,uk,ur,ue,yn,ya,ay,o,rb⟩,P,B,_,E,A0,d,K,m,_,U,n,F0,V,_,_,_,G0,_,B0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,F⟩|⟨O,F,l,Q⟩|⟨O,F,l,Q⟩|⟨O,F,l⟩
   ·rcases nu with A|A;linarith only[P,U,V,E,K,B,C,D,j,hg,ie,hk,hL,O,F,A];linarith only[P,n,E,K,B,C,D,g,hg,ie,hk,hL,O,F,A]
   ·rcases nu with A|A;linarith only[P,U,V,E,K,B,C,D,j,hg,ie,hk,O,F,Q,A];linarith only[P,n,E,K,B,C,D,g,hg,ie,hk,O,F,Q,A]
   ·rcases nu with A|A
    ·linarith only[P,U,V,E,K,B,C,D,j,hg,ie,hk,O,F,Q,A]
    ·obtain I|I:=h.byR74 3
     ·obtain J|J:=step53 w 5;linarith only[P,m,E,B,C,D,hg,ie,hk,O,F,Q,A,I,J];linarith only[m,A0,n,hs,I,J]
     ·obtain J|J:=step53 w 4
      ·linarith only[P,d,E,B,C,D,g,ie,hk,N,F,Q,I,J]
      ·rcases h.vCases with W|⟨W,C0,D0,s,E0,t⟩
       ·obtain R|R:=step53 k 2;linarith only[P,A0,K,B,C,D,ie,hk,hs,N,F,Q,I,R];linarith only[P,U,d,E,B,C,D,hk,N,F,Q,I,W,R]
       ·have vr:=hv W
        obtain R|R:=step53 k 4;linarith only[J,s,R];linarith only[P,d,E,B,F0,ie,hk,N,F,Q,J,W,t,R]
   ·linarith only[P,d,B0,E,K,B,C,D,ie,hk,rv,N,O,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[G0,V,E,K,B,C,D,j,o,ie,hs,rv,lmu,N,y,A];rcases h.bucket hg with I|⟨I,S⟩|⟨I,S⟩|⟨I,S⟩;clear * - N I;omega;linarith only[U,V,E,K,B,C,D,ie,hk,rv,lmu,N,y,A,S];rcases uca nuq with J|⟨J,x⟩;linarith only[m,E,K,B,C,D,g,ie,hk,lmu,y,A,I,S,J];linarith only[d,B0,E,K,B,C,D,ie,hk,rv,y,I,S,J,x];linarith only[U,V,E,K,B,C,D,o,ie,hk,rv,lmu,y,A,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,d,um,I,uv,t,uk,ur,ue,yn,ya,ay,cm,rb⟩,N,F,m,O,W,U,o,F0,_,j,s,l,C0,_,_,_,D0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,x⟩|⟨C,x⟩|⟨C,x⟩
  ·specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,E,J,G0⟩|⟨A,E,J⟩|⟨A,E,J⟩|⟨A,E⟩|⟨A,E,J,G0⟩|⟨A,E,J⟩|⟨A,E,J,_⟩|⟨A,E⟩
   ·linarith only[W,s,D0,C0,o,hg,hw,high.eq,A]
   ·linarith only[W,s,D0,C0,o,hg,hw,high.eq,A]
   ·linarith only[N,W,D0,o,F,d,I,hg,ie,la,hw,high.eq,A,E,J]
   ·obtain D|D:=step53 r 14;linarith only[N,m,W,o,F,d,I,t,hg,ie,la,high.eq,A,E,D];rcases h.vCases with P|⟨P,K,V,g,A0,H0⟩;obtain B|B:=h.byR74 7;linarith only[N,m,U,O,F,d,I,hg,la,high.eq,A,E,D,P,B];linarith only[N,m,j,U,O,o,F,d,I,C,A,E,P,B];obtain B|B:=h.byR74 7;linarith only[F0,hg,high.eq,A,K,g,B];linarith only[U,ie,hw,high.eq,C,P,K,B]
   ·linarith only[N,j,C0,O,o,F,d,I,t,hg,ie,high.eq,A,E,G0]
   ·obtain D|D:=h.byR74 5;linarith only[N,m,W,O,F,d,I,t,hg,ie,la,high.eq,A,J,D];rcases h.vCases with P|⟨P,K,V,g,A0,H0⟩;obtain B|B:=step53 k 10;linarith only[N,m,W,C0,o,F,d,I,ie,C,A,J,D,B];linarith only[N,m,j,U,O,F,d,I,C,A,J,D,P,B];linarith only[N,m,U,O,F,l,ie,high.eq,C,A,J,D,P,K,H0]
   ·rcases h.vCases with D|⟨D,B0,M0,N0,J0,K0⟩;rcases h.ubv high with ⟨P,K⟩|⟨P,K,V,g⟩|⟨P,K,V,g⟩|⟨P,K,V,g,A0⟩|⟨P,K,V,g,A0⟩;linarith only[N,j,O,F,t,ie,lm,high.eq,high.w2,C,A,E,J,D,P];obtain B|B:=h.byR74 5;obtain n|n:=step53 r 10;linarith only[W,s,D0,hg,lm,high.eq,K,n];linarith only[N,D0,O,F,l,I,high.eq,C,A,E,J,D,V,B,n];linarith only[N,j,U,O,F,l,I,high.eq,C,A,E,J,D,K,B];obtain B|B:=step53 k 13;linarith only[F0,lm,high.eq,C,A,D,K,B];linarith only[N,U,D0,O,F,l,I,hg,high.eq,A,E,J,D,V,B];obtain B|B:=ubS (ubj a) (by decide) 0;linarith only[W,ay,ie,lm,high.eq,K,B];obtain n|n:=step53 p 71;obtain Q|Q:=step53 r 11;linarith only[W,s,ya,hg,ie,lm,B,Q];obtain R|R:=step53 k 13;obtain S|S:=step53 e 0;linarith only[W,ie,lm,high.eq,C,A,R,S];linarith only[N,O,F,l,I,lm,high.eq,C,A,E,J,D,V,Q,S];linarith only[N,j,U,O,F,l,I,high.eq,C,A,E,J,D,g,n,R];obtain Q|Q:=step53 w 22;linarith only[j,ya,hg,high.eq,K,B,Q];obtain R|R:=step53 r 12;obtain S|S:=step53 e 0;linarith only[W,ie,lm,high.eq,C,Q,R,S];linarith only[N,s,O,F,l,I,lm,high.eq,C,A,E,J,D,Q,S];linarith only[N,j,U,O,F,l,I,high.w5,C,A,E,J,D,R];obtain B|B:=ubS (ubj a) (by decide) 0;linarith only[W,ay,ie,lm,high.eq,K,B];obtain n|n:=step53 p 71;obtain Q|Q:=step53 r 11;linarith only[W,s,ya,hg,ie,lm,B,Q];obtain R|R:=step53 k 13;obtain S|S:=step53 e 0;linarith only[W,ie,lm,high.eq,C,A,R,S];linarith only[N,O,F,l,I,lm,high.eq,C,A,E,J,D,V,Q,S];linarith only[N,j,U,O,F,l,I,high.eq,C,A,E,J,D,g,n,R];obtain Q|Q:=step53 w 22;linarith only[j,ya,hg,high.eq,K,B,Q];obtain R|R:=step53 r 12;obtain S|S:=step53 e 0;linarith only[W,ie,lm,high.eq,C,Q,R,S];linarith only[N,s,O,F,l,I,lm,high.eq,C,A,E,J,D,Q,S];linarith only[N,j,U,O,F,l,I,high.w5,C,A,E,J,D,R];rcases h.ubv high with ⟨P,K⟩|⟨P,K,V,g⟩|⟨P,K,V,g⟩|⟨P,K,V,g,A0⟩|⟨P,K,V,g,A0⟩;clear * - J0 P;omega;obtain B|B:=h.byR74 5;linarith only[F0,s,hg,high.eq,high.w2,D,B0,B];linarith only[N,U,O,F,l,ie,high.eq,C,A,E,J,D,B0,K0,B];linarith only[F0,U,high.w2,D,B0,V];linarith only[ie,high.w2,D,B0,K];linarith only[ie,high.w2,D,B0,K]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[N,m,U,O,F,d,I,ie,lm,high.eq,high.w2,high.w5,C,A,y7]
    ·linarith only[N,m,U,O,F,d,I,ie,lm,high.eq,high.w2,high.w5,C,E,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[m,j,C0,O,o,F,d,I,t,ie,high.eq,high.w2,C,x,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[m,j,C0,O,o,F,d,I,t,ie,high.eq,high.w2,C,x,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[m,U,O,F,d,I,t,cm,ie,lm,la,high.eq,high.w2,x,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof

end ProofsH16PassF167
end
section
open ProximityPrize.SubmissionBinaryLower.uiD
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBFd {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨U,V,um,I,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,C,D,g,E,F,j,N,_,_,t,l,K,_,_,m,_,_,_,x,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by have :=ubV hb0 (by omega) (-1);omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.ucJ with ⟨B,A⟩|⟨B,A⟩|⟨B,A,J,Q⟩|⟨B,A,J,Q⟩|⟨B,A,J,Q⟩|⟨B,A,J,Q⟩|⟨B,A,J,Q⟩
   ·linarith only[C,F,E,N,D,U,ez,ezr,erz,t0,l0,y0,B]
   ·obtain O|O:=step53 e 0
    ·obtain S|S:=step53 k (-1)
     ·linarith only[C,F,l,m,N,D,K,I,t0,l0,y0,O,S]
     ·rcases h.vCases with R|⟨R,W,n,o,s,d⟩
      ·linarith only[C,m,x,E,D,K,I,t0,l0,y0,O,S,R]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv R
       linarith only[C,j,E,D,K,t0,l0,y0,A,O,R,W,d,vr]
    ·linarith only[C,F,E,D,K,U,I,ez,erz,t0,l0,y0,O]
   ·linarith only[C,F,E,N,D,K,I,ez,erz,t0,l0,y0,A,J]
   ·linarith only[C,F,E,N,D,K,I,ez,erz,t0,l0,y0,A,J]
   ·linarith only[C,F,E,N,D,K,I,ez,erz,t0,l0,y0,A,J]
   ·linarith only[C,F,E,N,D,K,I,ez,erz,t0,l0,y0,A,J]
   ·linarith only[C,F,E,N,D,K,I,ez,erz,t0,l0,y0,A,J]
  ·linarith only[C,g,t,F,l,E,D,U,V,I,hmin,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   obtain B|B:=ubV hwke (by decide) (-1);linarith only[F,ez,kwz,B];linarith only[C,g,j,F,E,N,D,V,I,hmin,ez,tf,y0,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨d,D,g,E,j,U,l,m,n,o,s,t,V,x⟩,O,F,I,J,K,_,N,Q,_,_,R,_,_,_,_,_,W,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,B⟩|⟨C,B⟩;rcases hf with S|S;rcases more (by omega) with A|A;linarith only[O,I,Q,K,R,J,N,F,D,E,U,hmin,hg,B,S,A];linarith only[O,I,Q,K,R,J,N,F,D,E,hmin,hg,C,B,A];rcases more (by omega) with A|A;linarith only[O,I,Q,K,R,W,J,N,F,D,E,hmin,hg,C,B,A];linarith only[O,I,Q,K,J,N,F,D,E,hmin,hg,ie,C,B,A];linarith only[I,K,R,J,N,F,D,E,V,hmin,ie,gr,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨l,E,um,F,uv,av,t,ur,ue,yn,ya,ay,W,rb⟩,S,B,_,C,Q,_,I,O,_,_,N,B0,_,_,C0,_,s,_,D0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨K,U⟩|⟨K,U,d,V⟩|⟨K,U,d,V⟩|⟨K,U,d⟩
   ·rcases nu with A|A;linarith only[S,O,Q,N,s,C,I,B,E,F,hmin,hg,hk,hL,K,U,A];linarith only[S,O,Q,N,C,I,B,E,F,hmin,hg,hk,hL,K,U,A]
   ·rcases nu with A|A;linarith only[S,O,Q,N,s,C,I,B,E,F,hmin,hg,hk,K,U,V,A];linarith only[S,O,Q,N,C,I,B,E,F,hmin,hg,hk,K,U,V,A]
   ·rcases nu with A|A;linarith only[S,O,Q,N,s,C,I,B,E,F,hmin,hg,hk,lmu,K,V,A];obtain D|D:=step53 w 42;linarith only[S,O,N,C,I,B,E,F,hmin,hg,hk,lmu,K,V,A,D];obtain J|J:=h.byH74 8;linarith only[S,O,Q,N,C,I,B,E,F,hk,R,U,V,D,J];linarith only[S,O,Q,N,C,I,B,E,F,hg,hk,lmu,K,V,A,J]
   ·obtain A|A:=step53 w 1
    ·rcases h.vCases with D|⟨D,g,E0,F0,G0,x⟩
     ·obtain J|J:=step53 e 0;linarith only[S,C0,D0,C,B,E,F,t,hmin,ie,R,K,d,D,J];linarith only[S,C,I,B,l,E,F,hmin,hk,R,K,d,A,D,J]
     ·have vr:=hv D
      linarith only[S,O,N,C,I,B,B0,hmin,hk,R,K,d,D,x,vr]
    ·linarith only[S,O,Q,N,C,I,B,E,F,hmin,hk,R,K,d,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[O,Q,s,C,I,B,l,E,F,W,hmin,ie,hk,lmu,R,y,A]
   ·rcases uca nuq with D|⟨D,g⟩
    ·linarith only[O,Q,N,C,I,B,E,F,W,hmin,hk,lmu,R,y,A,D]
    ·rcases h.bucket hg with J|⟨J,m⟩|⟨J,m⟩|⟨J,m⟩
     ·linarith only[hmin,R,J]
     ·linarith only[Q,N,C,I,B,l,E,F,hmin,ie,hk,R,y,D,g,m]
     ·obtain n|n:=step53 w 1
      ·rcases h.vCases with j|⟨j,H0,I0,J0,K0,A0⟩
       ·obtain o|o:=step53 e 0;linarith only[C0,D0,C,B,E,F,t,W,hmin,ie,y,A,D,J,j,o];linarith only[C,I,B,l,E,F,W,hmin,hk,y,D,g,J,n,j,o]
       ·have vr:=hv j
        linarith only[O,N,C,I,B,B0,W,hmin,hk,y,D,g,J,j,A0,vr]
      ·linarith only[O,Q,N,C,I,B,E,F,W,hmin,hk,y,D,g,J,n]
     ·linarith only[Q,N,C,I,B,l,E,F,W,hmin,ie,hk,y,D,g,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨o,C,s,D,t,x,uk,ur,ue,yn,ya,ay,n,rb⟩,N,I,O,Q,B,_,V,R,_,_,K,_,m,_,_,_,S,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,U⟩|⟨E,U⟩|⟨E,U⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,F,J,l⟩|⟨A,F,J⟩|⟨A,F,J⟩|⟨A,F⟩|⟨A,F,J,l⟩|⟨A,F,J⟩|⟨A,F,J,_⟩|⟨A,F⟩
   ·linarith only[B,K,S,m,V,hmin,hg,hw,high.eq,A]
   ·linarith only[B,K,S,m,V,hmin,hg,hw,high.eq,A]
   ·linarith only[N,B,K,V,I,C,D,hmin,hg,ie,la,hw,high.eq,A,F,J]
   ·linarith only[N,O,B,K,S,Q,I,C,D,hmin,hg,ie,la,high.eq,A,F]
   ·linarith only[N,B,K,S,Q,I,C,D,hmin,hg,ie,la,high.eq,A,F,l]
   ·obtain W|W:=ubV hgre (by decide) (-5);obtain d|d:=ubV hrp (by decide) (-20);obtain g|g:=h.byH74 8;linarith only[high.eq,E,W,d,g];obtain j|j:=ubV htri (by decide) 6;linarith only[N,O,R,B,K,S,I,C,D,hg,la,high.eq,A,J,g,j];linarith only[N,O,R,B,Q,V,I,C,D,hg,ie,la,high.eq,A,J,j];linarith only[N,O,R,B,Q,V,I,C,D,hmin,hg,ie,A,J,d];linarith only[N,O,R,B,S,I,C,D,hmin,hg,ie,la,high.eq,A,J,W]
   ·linarith only[N,R,B,K,Q,I,C,D,hmin,lm,high.eq,high.w2,E,A,F,J]
   ·rcases se E A with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[N,O,R,B,K,Q,I,C,D,hmin,lm,high.eq,high.w2,E,A,y7]
    ·linarith only[N,O,R,B,K,Q,I,C,D,hmin,lm,high.eq,high.w2,E,F,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,R,B,K,S,Q,I,C,D,hmin,lm,la,high.eq,E,U,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,R,B,K,S,Q,I,C,D,n,hmin,lm,la,high.eq,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,R,B,K,S,Q,I,C,D,hmin,lm,la,high.eq,E,U,y]

theorem uDNd {P:ℤ} (hp:128≤P):Rules53 .f P ⟨222552560,109817879,-415363707,93639859,114042044,-96854764,-36799570,0,35389610,27503659,0,5000000000,-80476446,20,5283145,0,1996190⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.bi,h.q.hr,h.q.he.1,h.so,A,un,h.q.hc,h.cz,ezr,erz,kz,l,y]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,h.q.he.1,A,un,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.bi,h.q.hv.2,h.so,A,ut,uv,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,I,F,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x]
   ·linarith only[lev,I,F,J,A,un,uv,ue,yn,h.q.hc,K,D,hg,her,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1;linarith only[lev,h.q.hi,I,J,A,un,uv,yn,cm,K,D,ie,gr,her,t,y,B];linarith only[lev,h.q.hi,I,J,A,un,uv,ue,yn,cm,K,D,gr,her,a1,y,B];linarith only[lev,h.q.hi,I,F,J,A,uv,ue,yn,cm,K,D,gr,her,a1,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩;rcases nu with s0|s0;linarith only[lev,F,D,N,B,I,A,un,uv,K,J,hg,hs,rv,lmu,t,y,s0];linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hk,rv,lmu,t,y,s0];rcases nu with s0|s0;linarith only[lev,F,D,N,B,re,I,A,uv,K,J,hg,hs,rv,t,l,y,s0];linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hk,rv,t,l,y,s0];rcases nu with s0|s0;linarith only[lev,F,D,N,B,re,I,A,uv,K,J,hg,hs,rv,lmu,t,y,s0];linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hk,rv,lmu,t,y,s0];linarith only[lev,h.q.hi,F,B,I,A,ut,uv,ue,cm,J,hk,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,F,D,N,B,I,A,uv,ue,K,J,hs,rv,hL,lmu,g,y,s0];rcases uca nuq with s1|⟨s1,s11⟩;linarith only[lev,F,D,B,I,A,un,uv,cm,J,hk,rv,lmu,g,y,s0,s1];rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩;linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,g,y,s1,s11,s2];linarith only[lev,F,D,B,I,A,uv,ue,J,hk,rv,hL,g,y,s1,s11,s21];linarith only[lev,h.q.hi,F,B,I,A,ut,uv,ue,J,hk,rv,y,s1,s11,s2,s21];linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,hL,y,s1,s11,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.bi
  have M:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,K,B,D,M,A,uv,F,J,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,K,B,D,M,A,uv,F,J,hg,high.eq,hw,high.w2,la,y,l,h.limit]
   ·linarith only[lev,h.q.hi,h.b0,B,h.q.ha,D,A,uv,F,J,I,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,K,B,D,M,A,uv,F,J,hg,high.eq,hw,high.w2,la,y,l,h.limit]
   ·linarith only[lev,h.q.hi,h.b0,B,h.q.ha,D,A,uv,av,F,J,I,hg,high.eq,la,y,t]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,K,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     linarith only[lev,K,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,K,B,D,M,A,uv,cm,J,I,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,K,B,D,M,A,uv,cm,J,I,high.eq,high.w2,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   linarith only[lev,K,B,D,M,A,uv,F,J,I,high.eq,high.w2,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,cg,y]
theorem uAH4 {P:ℤ} (hp:128≤P):Rules53 .f P ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,h.bi,A,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y,B]
  ·linarith only[lev,h.q.hi,h.bi,A,un,ue,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,kwz,t,y,B]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.q.hi,h.bi,h.q.he.2,h.so,A,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,kwz,low,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,D,I,h.q.ha,M,A,un,uv,ue,ya,cm,J,F,ef,her,y,x,B]
   ·linarith only[lev,D,I,h.q.he.2,M,A,un,uv,ue,cm,J,F,gr,her,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1;rcases hf with s0|s0;linarith only[lev,D,I,M,A,un,uv,ue,cm,J,F,ef,her,a1,y,B,s0];linarith only[lev,D,I,K,h.q.ha,M,A,uv,ya,cm,J,F,ef,her,a1,y,B,s0];rcases hf with s0|s0;linarith only[lev,D,I,M,A,un,uv,ue,cm,J,F,ef,her,a1,y,B,s0];linarith only[lev,D,I,K,h.q.ha,M,A,uv,ya,cm,J,ef,her,a1,l,y,B,s0];linarith only[lev,D,I,K,h.q.he.2,A,uv,cm,J,F,hw,ef,gr,her,a1,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,t,y,s0];linarith only[lev,F,I,D,J,A,uv,ue,N,K,hg,hs,rv,lmu,t,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hg,hs,rv,t,l,y,s0];linarith only[lev,F,I,D,J,A,un,uv,N,K,hg,hs,rv,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,t,y,s0]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,I,h.q.hv.2,D,J,A,ut,N,K,hg,hk,hs,lmu,t,y,B,s0,s1]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[lev,F,I,D,J,A,uv,ya,N,K,hg,hs,rv,lmu,t,y,B,s0,s11]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,I,re,J,A,ue,cm,K,hs,rv,hL,l,y,g,B,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hs,rv,l,y,g,B,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hs,rv,hL,lmu,g,y,s0];rcases uca nuq with s1|⟨s1,s11⟩;linarith only[lev,F,I,D,J,A,un,uv,cm,K,hs,rv,lmu,g,y,B,s0,s1];rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩;linarith only[lev,F,I,D,J,A,uv,ue,cm,K,hs,rv,g,y,B,s0,s1,s2];linarith only[lev,F,I,D,J,A,uv,ue,K,hs,rv,hL,g,y,B,s0,s1,s21];linarith only[lev,F,I,D,J,A,uv,ue,K,hs,rv,hL,y,B,s0,s1,s2,s21];linarith only[lev,F,I,D,J,A,uv,ue,cm,K,hs,rv,hL,y,B,s0,s1,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.oddLimit
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,hg,high.w2,lm,la,y,t,l,J]
   ·linarith only[lev,D,N,B,K,A,uv,ue,ya,M,I,F,hg,high.w2,lm,la,y,t]
   ·linarith only[lev,D,N,B,K,A,uv,ue,ya,M,I,hg,high.w2,high.w5,lm,la,y,l]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,F,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,D,N,B,K,A,uv,ue,ya,M,I,hg,high.w2,high.w5,lm,la,y,l]
   ·linarith only[lev,D,N,h.q.hv.1,B,K,A,ut,ya,M,I,F,hg,high.eq,lm,la,y,t]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,D,h.bi,h.q.ha,B,A,av,ya,cm,I,high.eq,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,h.bi,B,A,ut,ya,cm,I,high.w2,high.w5,lm,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,h.bi,B,K,A,uv,ya,cm,I,F,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,D,h.bi,B,K,A,uv,ya,cm,I,F,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   linarith only[lev,D,B,K,A,uv,ue,ya,I,F,high.w2,high.w5,lm,la,g,cg,y,J]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   linarith only[lev,D,B,K,A,uv,ue,ya,I,F,high.w2,high.w5,lm,la,g,cg,y,J]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,B,K,A,uv,ue,ya,cm,I,F,high.w2,high.w5,lm,la,cg,y,J]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
section ProofsH16PassF367
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChV:Rules53 .f 16 ⟨8665986809,7729226918,-7259613170,2234746599,3763566188,-5998296786,-1233505709,0,988963578,3848003699,109129969,865469566,-2368878315,100,180152921,0,54942421⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,U,um,Q,uv,av,o,ur,l,yn,ya,s,cm,rb⟩,B,C,E,F,P,S,m,j,_,B0,_,O,M0,N,n,V,N0,O0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[B,S,F,m,C,N,O,U,l,ezr,erz,t0,l0,y0]
  ·rcases h.ucJ with ⟨D,R⟩|⟨D,R⟩|⟨D,R,W,I⟩|⟨D,R,W,I⟩|⟨D,R,W,I⟩|⟨D,R,W,I⟩|⟨D,R,W,I⟩;linarith only[B,E,S,P,F,C,N,U,av,ezr,erz,hz.hw,t0,y0,R];linarith only[B,E,S,F,C,V,O,O0,Q,rb,ez,ezr,t0,y0,R];linarith only[B,E,B0,S,P,n,F,C,V,Q,erz,t0,y0,D,I];linarith only[B,E,j,S,P,F,C,V,O,U,ezr,erz,t0,y0,I];linarith only[B,E,P,N0,F,C,O,Q,l,ezr,erz,t0,y0,W,I];rcases h.noGPay with A|⟨A,t⟩|A;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[B,E,B0,n,F,C,O,U,l,s,ezr,erz,t0,y0,I,J];obtain K|K:=step53 k 4;linarith only[B,E,P,F,C,N,h.oddLimit,Q,ez,erz,t0,y0,D,J,K];obtain d|d:=step53 a 2;linarith only[B,E,P,F,C,N,O,h.oddLimit,U,ezr,y0,I,A,J,K,d];obtain g|g:=step53 w 0;linarith only[B,E,F,C,V,N,O,U,ez,ezr,y0,A,K,d,g];linarith only[B,E,P,F,C,N,Q,ez,erz,y0,D,I,A,K,g];clear * - D A;omega;linarith only[B,E,P,F,C,V,N,O,U,ezr,erz,t0,y0,I,A];rcases h.noGPay with A|⟨A,t⟩|A;obtain J|J:=step53 k 4;obtain K|K:=ubS (ubj a) (by decide) 0;linarith only[B,E,n,F,C,O,re,Q,s,ezr,erz,t0,y0,I,A,K];linarith only[B,E,P,F,C,N,h.oddLimit,Q,ez,erz,t0,y0,D,J,K];linarith only[B,E,F,C,V,N,O,Q,ez,ezr,erz,y0,I,A,J];clear * - D A;omega;linarith only[B,E,P,F,C,V,N,O,U,ezr,erz,t0,y0,I,A]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   obtain D|D:=h.byR74 1
   ·linarith only[P,ez,kwz,tf,D]
   ·obtain A|A:=ubV hb0 (by decide) (-2)
    ·linarith only[B,E,j,S,F,m,C,N,Q,o,ez,kwz,y0,A]
    ·rcases h.vCases with J|⟨J,F0,G0,H0,I0,x⟩
     ·rcases h.uCases with K|⟨K,A0,J0,K0,L0⟩;linarith only[B,E,j,S,M0,m,C,N,O,y0,D,A,J,K];linarith only[B,E,j,S,F,C,N,o,y0,D,A,J,K,A0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[B,E,S,F,C,N,O,kz,y0,D,A,J,x,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,j,l,P,Q,U,m,n,o,s,t,x,C,rb⟩,_,E,F,_,V,I,J,O,_,_,S,W,K,N,_,_,d,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨D,B⟩|⟨D,B⟩;rcases hf with R|R;rcases more (by omega) with A|A;linarith only[F,O,I,V,d,K,J,E,N,W,U,C,hg,B,R,A];linarith only[F,O,I,S,K,J,E,N,P,Q,C,hg,D,B,A];rcases more (by omega) with A|A;linarith only[F,O,I,V,d,K,J,E,N,W,U,C,hg,D,B,A];linarith only[F,O,I,S,K,J,E,N,P,Q,C,hg,D,B,A];linarith only[F,I,S,K,J,E,N,P,Q,C,ie,ef,gr,her,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,t,um,W,d,g,uk,ur,j,yn,ya,ay,x,rb⟩,S,B,_,J0,n,D,E,J,_,K0,A0,K,F,C,_,_,o,_,L0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨N,O⟩|⟨N,O,l,U⟩|⟨N,O,l,U⟩|⟨N,O,l⟩;rcases nu with A|A;linarith only[S,J,D,n,o,F,E,B,C,K,g,hg,hs,hL,N,O,A];linarith only[S,J,D,F,E,B,C,K,t,d,hg,hs,hL,N,O,A];rcases nu with A|A;linarith only[S,J,D,n,o,F,E,B,C,K,g,hg,hs,N,O,U,A];linarith only[S,J,D,F,E,B,C,K,t,d,hg,hs,N,O,U,A];rcases nu with A|A;linarith only[S,J,D,n,o,F,E,B,C,K,g,hg,hs,N,O,U,A];obtain I|I:=h.byR74 3;linarith only[S,J,A0,F,E,B,C,W,d,hg,hs,N,O,U,A,I];linarith only[S,D,A0,F,E,B,C,W,d,ie,hs,Q,O,U,I];linarith only[S,K0,D,F,E,B,C,K,W,j,hs,rv,Q,N,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[J,D,n,o,F,E,B,C,K,g,j,x,hs,lmu,Q,y,A]
   ·rcases h.bucket hg with I|⟨I,P⟩|⟨I,P⟩|⟨I,P⟩
    ·clear * - Q I;omega
    ·linarith only[J,D,F,E,B,C,K,W,j,hs,rv,lmu,Q,y,A,P]
    ·rcases h.vCases with V|⟨V,F0,G0,H0,I0,s⟩
     ·rcases uca nuq with R|⟨R,m⟩;linarith only[J,D,F,E,B,C,um,W,hs,lmu,y,A,I,P,V,R];linarith only[D,L0,J0,B,C,K,re,uk,ur,hs,y,I,P,V,R,m]
     ·have vr:=hv V
      rcases uca nuq with R|⟨R,m⟩;linarith only[J,D,F,E,B,C,K,hk,lmu,y,A,I,P,V,s,R];linarith only[J,D,F,E,B,C,K,hs,y,I,P,V,s,vr,R,m]
    ·linarith only[J,D,F,E,B,C,K,W,j,x,hs,rv,lmu,y,A,P]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,d,uv,o,uk,ur,ue,yn,ya,ay,cm,rb⟩,N,F,g,j,m,U,n,K,_,E0,t,l,V,R,_,_,x,O0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,A0⟩|⟨E,A0⟩|⟨E,A0⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,I,O,F0⟩|⟨A,I,O⟩|⟨A,I,O⟩|⟨A,I⟩|⟨A,I,O,F0⟩|⟨A,I,O⟩|⟨A,I,O,_⟩|⟨A,I⟩
   ·linarith only[m,t,x,V,n,hg,hw,high.eq,A]
   ·linarith only[m,t,x,V,n,hg,hw,high.eq,A]
   ·linarith only[N,K,m,V,n,F,R,d,o,hg,la,hw,high.eq,A,I,O]
   ·obtain C|C:=step53 r 14;linarith only[N,g,m,V,F,R,l,un,o,hg,ie,la,high.eq,A,I,C];rcases h.uCases with B|⟨B,J,W,Q,B0⟩;rcases h.vCases with D|⟨D,D0,G0,I0,J0,R0⟩;linarith only[N,g,K,U,V,n,F,R,l,E,A,I,C,B,D];linarith only[N,g,K,U,V,n,F,R,l,hg,high.eq,A,I,B,D,D0];linarith only[N,g,K,U,m,V,n,F,R,um,hg,high.eq,A,I,J,W]
   ·linarith only[N,K,U,m,V,F,R,l,d,o,hg,la,high.eq,A,I,F0]
   ·obtain C|C:=step53 r 11;obtain B|B:=h.byR74 5;obtain D|D:=step53 i 0;linarith only[m,x,V,hg,la,high.eq,A,C,B,D];obtain P|P:=step53 r 10;linarith only[m,t,x,V,n,hg,high.eq,A,P];rcases h.uCases with S|⟨S,S0,K0,T0,U0⟩;obtain s|s:=step53 k 9;linarith only[m,t,V,n,A,P,s];linarith only[N,g,K,t,j,F,R,l,E,A,O,D,P,S,s];linarith only[m,t,hg,lm,C,B,K0];linarith only[E0,C,B];rcases h.vCases with B|⟨B,J,W,Q,B0,L0⟩;rcases h.uCases with D|⟨D,D0,G0,I0,J0⟩;obtain P|P:=h.byR74 5;linarith only[K,C,P];obtain S|S:=step53 k 10;linarith only[N,g,m,V,n,F,R,l,ie,E,A,O,D,P,S];linarith only[N,g,U,j,F,R,l,E,A,O,C,B,D,P,S];linarith only[N,g,K,U,m,V,n,F,R,um,hg,high.eq,A,O,D0,G0];obtain D|D:=step53 r 12;linarith only[hg,high.eq,A,J,Q,D];linarith only[N,g,K,U,j,F,R,l,high.eq,E,A,O,B,J,L0,D]
   ·rcases h.vCases with C|⟨C,C0,V0,W0,M0,N0⟩;rcases h.ubv high with ⟨B,J⟩|⟨B,J,W,Q⟩|⟨B,J,W,Q⟩|⟨B,J,W,Q,B0⟩|⟨B,J,W,Q,B0⟩;linarith only[N,E0,U,j,F,R,o,lm,high.eq,high.w2,E,A,I,O,C,J];obtain D|D:=h.byR74 4;linarith only[K,m,t,x,hg,lm,D];obtain P|P:=step53 r 10;linarith only[x,hg,high.eq,J,D,P];obtain S|S:=step53 k 13;linarith only[N,j,F,R,d,high.eq,E,A,I,O,C,B,J,W,P,S];obtain s|s:=step53 p 34;linarith only[N,K,j,F,d,high.eq,E,A,I,O,C,B,W,Q,S,s];linarith only[N,K,U,j,F,d,E,A,I,O,C,B,P,S,s];obtain D|D:=step53 k 13;linarith only[K,lm,high.eq,E,A,C,J,D];obtain P|P:=step53 p 34;obtain S|S:=step53 a 0;linarith only[K,high.eq,E,A,C,W,Q,D,P,S];linarith only[N,K,U,j,F,d,high.eq,E,A,I,O,C,B,Q,D,S];linarith only[N,K,U,x,j,F,d,hg,high.eq,A,I,O,C,B,D,P];linarith only[N,E0,j,F,d,ie,lm,high.eq,E,A,I,O,C,B,J,Q];linarith only[N,E0,j,F,d,ie,lm,high.eq,E,A,I,O,C,B,J,Q];rcases h.ubv high with ⟨B,J⟩|⟨B,J,W,Q⟩|⟨B,J,W,Q⟩|⟨B,J,W,Q,B0⟩|⟨B,J,W,Q,B0⟩;clear * - M0 B;omega;linarith only[N,K,U,j,F,l,high.eq,high.w2,E,A,I,O,C,C0,N0,Q];linarith only[K,U,high.w2,C,C0,W];linarith only[ie,high.w2,C,C0,J];linarith only[ie,high.w2,C,C0,J]
   ·rcases se E A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[N,g,K,j,F,R,l,O0,d,o,lm,high.eq,high.w2,E,A,y7]
    ·linarith only[N,g,K,t,j,F,l,O0,d,o,lm,high.eq,high.w2,E,I,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g,K,U,V,F,R,l,d,o,lm,la,high.eq,high.w2,E,A0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g,K,U,V,F,R,l,d,o,lm,la,high.eq,high.w2,E,A0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g,K,U,V,F,R,l,d,o,cm,lm,la,high.eq,high.w2,A0,y]

theorem uChY:Rules53 .f 16 ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,ezr,kwz,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,d,g,D,O,R,j,l,m,S,U,n,E,o⟩,_,F,I,_,V,J,K,P,_,_,Q,_,N,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩;rcases more (by omega) with C|C;linarith only[I,P,J,V,N,K,F,D,R,S,U,E,hg,A,B,C];linarith only[I,P,J,Q,N,K,F,D,O,E,hg,A,B,C];linarith only[I,J,Q,N,K,F,D,O,E,ie,gr,her,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,S,um,F,d,n,uk,ur,W,yn,ya,ay,s,rb⟩,R,B,_,F0,l,C,D,J,_,_,_,t,E,_,x,_,m,_,G0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨K,N⟩|⟨K,N,g,U⟩|⟨K,N,g,U⟩|⟨K,N,g⟩;rcases nu with A|A;linarith only[R,J,C,l,m,E,D,B,F,n,hg,hs,hL,K,N,A];linarith only[R,J,C,E,D,B,S,F,d,hg,hk,hL,K,N,A];rcases nu with A|A;linarith only[R,J,C,l,m,E,D,B,F,n,hg,hs,K,N,U,A];linarith only[R,J,C,E,D,B,S,F,d,hg,hk,K,N,U,A];rcases nu with A|A;linarith only[R,J,C,l,m,E,D,B,F,n,hg,hs,K,N,U,A];obtain I|I:=h.byR74 3;linarith only[R,J,E,D,B,F,d,hg,ie,hk,K,N,U,A,I];linarith only[R,J,C,E,D,B,F,d,ie,hk,P,N,U,I];linarith only[R,C,x,E,D,B,S,F,W,hk,rv,P,K,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[J,C,l,m,E,D,B,S,F,W,s,hs,lmu,P,y,A]
   ·rcases h.bucket hg with I|⟨I,O⟩|⟨I,O⟩|⟨I,O⟩
    ·clear * - P I;omega
    ·linarith only[J,C,E,D,B,S,F,W,hk,rv,lmu,P,y,A,O]
    ·rcases h.vCases with V|⟨V,B0,C0,D0,E0,o⟩
     ·rcases uca nuq with Q|⟨Q,j⟩;linarith only[J,C,E,D,B,um,F,hk,lmu,y,A,I,O,V,Q];linarith only[C,x,G0,F0,B,S,F,W,hk,y,I,O,V,Q,j]
     ·have vr:=hv V
      rcases uca nuq with Q|⟨Q,j⟩;linarith only[J,C,E,D,B,t,hk,lmu,y,A,I,O,V,o,Q];linarith only[J,C,E,D,B,t,hk,y,I,O,V,o,vr,Q,j]
    ·linarith only[J,C,E,D,B,S,F,W,s,hk,rv,lmu,y,A,O]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,m,um,R,uv,g,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,D,S,V,U,P,d,N,_,B0,n,t,O,_,_,_,l,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,o⟩|⟨B,o⟩|⟨B,o⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,E,I,C0⟩|⟨A,E,I⟩|⟨A,E,I⟩|⟨A,E⟩|⟨A,E,I,C0⟩|⟨A,E,I⟩|⟨A,E,I,_⟩|⟨A,E⟩
   ·linarith only[U,n,l,O,d,hg,hw,high.eq,A]
   ·linarith only[U,n,l,O,d,hg,hw,high.eq,A]
   ·linarith only[J,U,O,d,D,m,R,g,hg,la,hw,high.eq,A,E,I]
   ·obtain F|F:=step53 r 14;linarith only[J,S,U,O,D,m,R,g,hg,ie,la,high.eq,A,E,F];rcases h.uCases with C|⟨C,Q,j,s,x⟩;linarith only[J,S,N,P,O,d,D,t,hg,la,high.eq,A,E,F,C];linarith only[J,S,N,P,U,O,d,D,um,hg,high.eq,A,E,Q,j]
   ·linarith only[J,B0,P,U,O,d,D,R,g,hg,la,high.eq,A,E,C0]
   ·obtain F|F:=h.byR74 5;obtain C|C:=step53 i 0;linarith only[N,U,l,O,hg,la,high.eq,A,F,C];obtain K|K:=step53 r 10;linarith only[U,n,l,O,d,hg,high.eq,A,K];rcases h.uCases with W|⟨W,K0,E0,L0,M0⟩;obtain A0|A0:=step53 k 9;linarith only[U,n,O,d,A,K,A0];linarith only[J,S,N,n,V,D,t,B,A,I,C,K,W,A0];linarith only[N,U,n,O,d,hg,high.eq,A,F,E0];rcases h.vCases with C|⟨C,Q,j,s,x,F0⟩;rcases h.uCases with K|⟨K,G0,H0,N0,O0⟩;obtain W|W:=step53 k 10;linarith only[J,S,U,O,d,D,t,ie,B,A,I,F,K,W];linarith only[J,S,B0,P,V,D,t,B,A,I,F,C,K,W];linarith only[J,S,N,P,U,O,d,D,um,hg,high.eq,A,I,G0,H0];linarith only[J,S,P,V,D,t,ie,high.eq,B,A,I,F,C,Q,F0]
   ·rcases h.vCases with F|⟨F,I0,P0,Q0,R0,J0⟩;rcases h.ubv high with ⟨C,Q⟩|⟨C,Q,j,s⟩|⟨C,Q,j,s⟩|⟨C,Q,j,s,x⟩|⟨C,Q,j,s,x⟩;linarith only[J,N,P,l,V,D,g,lm,high.eq,B,A,E,I,F,C];obtain K|K:=step53 k 13;obtain W|W:=step53 r 10;linarith only[U,n,l,hg,lm,high.eq,Q,W];linarith only[J,V,D,R,high.eq,B,A,E,I,F,C,Q,j,K,W];linarith only[J,N,P,l,V,D,R,high.eq,B,A,E,I,F,C,K];obtain K|K:=step53 k 13;linarith only[N,lm,high.eq,B,A,F,Q,K];linarith only[J,N,P,l,V,D,R,high.eq,B,A,E,I,F,C,K];linarith only[J,B0,V,D,R,ie,lm,high.eq,B,A,E,I,F,C,Q];linarith only[J,B0,V,D,R,ie,lm,high.eq,B,A,E,I,F,C,Q];linarith only[J,N,P,V,D,t,high.eq,high.w2,B,A,E,I,F,I0,J0]
   ·rcases se B A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[J,S,N,P,V,D,m,R,g,lm,high.eq,high.w2,B,A,y7]
    ·linarith only[J,S,N,P,V,D,m,R,g,lm,high.eq,high.w2,B,E,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,N,P,O,D,m,R,g,lm,la,high.eq,high.w2,B,o,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,N,P,O,D,m,R,g,lm,la,high.eq,high.w2,B,o,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,N,P,O,D,m,R,g,lm,la,high.eq,high.w2,B,o,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof

end ProofsH16PassF367

section ProofsH16PassP367
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgO:Rules53 .p 16 ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,N,um,R,uv,av,V,n,ue,F,ya,S,cm,o⟩,D,K,J,_,g,E,s,j,_,O,t,I,x,Q,l,W,_,A0,m,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,P,U⟩|⟨A,B,P,U,d⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩;linarith only[D,E,l,m,K,Q,I,N,F,ezr,kz,A,B,U];linarith only[D,E,l,m,Q,I,N,F,ezr,kz,A,B,U,d];rcases h.zero67 with C|C|C|⟨C,f⟩|C|C|C;linarith only[D,J,O,E,K,Q,N,F,ezr,erz,hz.hw,A,B,C];linarith only[D,J,O,E,t,K,W,I,A0,N,S,ezr,A,B,C];linarith only[D,J,O,E,g,K,W,I,n,F,S,erz,A,B,C];linarith only[D,J,O,E,K,W,I,N,F,ezr,erz,hz.hw,A,B,f];linarith only[D,J,O,E,K,I,N,F,ezr,erz,az,hz.hw,A,B,C];linarith only[D,J,O,E,K,I,N,F,S,ezr,erz,hz.hw,A,B,C];linarith only[D,J,O,E,K,I,N,F,S,ezr,erz,hz.hw,A,B,C];linarith only[D,J,O,E,Q,I,N,F,ezr,erz,hz.hw,A,B,P];linarith only[D,J,O,E,K,I,R,F,o,ezr,erz,hz.hw,A,B];linarith only[D,J,j,E,K,Q,I,R,V,F,kz,kwz,A,P];linarith only[D,J,j,E,Q,I,R,V,F,kz,kwz,A,B,P];obtain C|C:=h.byR74 3;linarith only[g,ez,kwz,A,C];linarith only[D,J,E,x,s,K,Q,I,R,V,F,kz,A,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,f,t,g,m,C,n,x,ue,U,ya,d,R,rb⟩,o,D,N,_,j,E,S,J,_,_,Q,F,K,I,_,_,l,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨O,B⟩|⟨O,B,V⟩|⟨O,B,V⟩|⟨O,B⟩;rcases hf with A|A;linarith only[N,J,E,Q,K,S,D,I,F,g,C,n,d,R,hg,B,A];linarith only[N,J,E,j,l,K,S,D,I,F,C,U,R,hg,O,B,A];rcases hf with A|A;linarith only[N,J,E,Q,K,S,D,I,F,g,C,d,R,hg,B,V,A];linarith only[N,J,E,j,l,K,S,D,I,F,C,U,R,hg,B,V,A];rcases hf with A|A;linarith only[J,E,Q,K,S,D,I,F,g,C,d,R,hg,O,B,V,A];linarith only[E,K,S,D,I,F,f,C,U,R,hg,ef,her,O,B,V,A];rcases hf with A|A;linarith only[N,J,E,Q,K,S,D,I,F,g,C,d,R,hg,ef,B,A];rcases h.bucket hg with P|⟨P,W⟩|⟨P,W⟩|⟨P,W⟩;linarith only[o,N,J,E,Q,D,I,F,m,C,d,her,hw,O,B,P];linarith only[N,J,E,Q,K,D,I,F,f,C,U,ef,hw,B,A,P,W];linarith only[N,J,E,Q,K,D,I,F,f,C,U,ef,hw,B,A,P,W];linarith only[N,J,E,Q,K,D,I,F,f,C,U,ef,hw,B,A,P,W]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨o,s,t,U,x,O,m,ur,j,Q,ya,f,l,rb⟩,P,D,_,_,W,E,F,N,_,_,g,I,J,K,_,_,d,_,n,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,V,S⟩|⟨B,C,V,S⟩|⟨B,C,V⟩;rcases nu with A|A;linarith only[P,N,E,W,d,J,F,D,K,I,O,Q,hg,hk,hL,B,C,A];linarith only[P,N,E,g,J,F,D,K,I,U,O,f,hg,hk,hL,B,C,A];rcases nu with A|A;linarith only[P,N,E,W,d,J,F,D,K,I,O,Q,hg,hk,B,C,S,A];linarith only[P,N,E,g,J,F,D,K,I,U,O,f,hg,hk,B,C,S,A];rcases nu with A|A;linarith only[P,N,E,W,d,J,F,D,K,I,O,Q,hg,hk,B,C,S,A];linarith only[P,N,E,g,J,F,D,K,I,U,O,f,hg,hk,B,C,S,A];linarith only[P,E,n,J,F,D,K,I,m,j,Q,hk,rv,R,B,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[N,E,W,d,J,F,D,K,I,O,Q,l,hk,hL,lmu,R,y,A];linarith only[N,E,J,F,D,K,I,U,j,Q,l,hs,rv,lmu,R,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,m,uv,s,uk,ur,ue,N,ya,t,cm,rb⟩,S,E,J,_,V,U,R,I,_,H0,A0,g,K,P,_,_,l,L0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,n⟩|⟨C,n⟩|⟨C,n⟩
  ·specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,Q,j,D0⟩|⟨B,Q,j⟩|⟨B,Q,j⟩|⟨B,Q⟩|⟨B,Q,j,D0⟩|⟨B,Q,j⟩|⟨B,Q,j,_⟩|⟨B,Q⟩
   ·linarith only[V,A0,l,K,R,hg,hw,high.eq,B]
   ·linarith only[V,A0,l,K,R,hg,hw,high.eq,B]
   ·linarith only[S,I,V,K,R,E,P,g,m,s,N,hg,la,high.eq,B,Q,j]
   ·obtain D|D:=h.byR74 6;linarith only[I,V,A0,l,K,R,hg,high.eq,B,D];rcases h.uCases with A|⟨A,F,d,f,C0⟩;obtain O|O:=step53 k 8;linarith only[S,J,V,K,R,E,P,g,t,ie,high.eq,C,B,Q,D,A,O];linarith only[S,J,I,U,K,R,E,P,g,N,hg,la,high.eq,B,Q,A,O];linarith only[S,J,I,U,V,K,R,E,P,um,t,hg,high.eq,B,Q,F,d]
   ·obtain D|D:=h.byR74 5;linarith only[I,V,A0,l,K,R,hg,high.eq,B,D];rcases h.uCases with A|⟨A,F,d,f,C0⟩;obtain O|O:=step53 r 12;linarith only[V,l,K,R,hg,ie,high.eq,B,D,O];obtain W|W:=step53 w 19;linarith only[S,I,U,K,E,P,g,N,hg,la,high.eq,B,Q,D0,A,O,W];linarith only[S,I,V,K,R,E,P,g,N,C,B,Q,D0,A,O,W];linarith only[S,I,U,V,K,R,E,P,um,t,hg,high.eq,B,Q,D0,F,d]
   ·obtain D|D:=step53 r 10;linarith only[V,A0,l,K,R,hg,high.eq,B,D];rcases h.uCases with A|⟨A,F,d,f,C0⟩;obtain O|O:=step53 w 21;obtain W|W:=h.byR74 5;obtain o|o:=step53 i 0;linarith only[I,V,l,K,hg,la,high.eq,B,W,o];linarith only[S,J,I,A0,E,P,g,N,C,B,j,D,A,O,o];rcases h.vCases with o|⟨o,M0,P0,Q0,R0,S0⟩;linarith only[S,J,H0,U,E,P,g,N,C,B,j,A,O,W,o];linarith only[S,J,U,E,P,g,N,ie,high.eq,C,B,j,A,W,o,M0];rcases h.ueM high with ⟨W,E0⟩|W|⟨W,E0,F0,N0⟩|⟨W,E0,F0,N0⟩;linarith only[S,J,I,V,A0,K,R,E,P,t,high.eq,C,B,j,A,O,W];linarith only[V,A0,K,R,high.eq,C,B,O,W];obtain o|o:=h.byR74 5;linarith only[I,V,A0,hg,high.eq,E0,F0,o];linarith only[S,J,U,V,K,R,E,P,g,t,high.eq,C,B,j,A,O,o];linarith only[S,J,I,V,K,R,E,P,g,t,hg,high.eq,B,j,A,O,F0];linarith only[S,J,I,U,V,K,R,E,P,um,t,hg,high.eq,B,j,F,d]
   ·linarith only[S,I,U,E,P,m,s,N,t,lm,high.eq,high.w2,C,B,Q,j]
   ·rcases se C B with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with D|⟨D,x,J0,K0,G0,B0⟩;rcases h.ubv high with ⟨A,F⟩|⟨A,F,d,f⟩|⟨A,F,d,f⟩|⟨A,F,d,f,C0⟩|⟨A,F,d,f,C0⟩;linarith only[S,J,H0,U,E,s,N,lm,high.eq,high.w2,C,B,Q,D,A,F];obtain O|O:=step53 k 17;obtain W|W:=step53 r 10;linarith only[V,A0,l,hg,lm,high.eq,F,W];linarith only[S,J,E,m,N,high.eq,C,B,Q,D,A,F,d,f,O,W];linarith only[S,J,I,U,l,E,m,N,high.eq,C,Q,eq7,D,A,f,O];obtain O|O:=step53 k 17;linarith only[I,lm,high.eq,C,B,D,F,O];linarith only[S,J,I,U,l,E,m,N,high.eq,C,Q,eq7,D,A,f,O];linarith only[S,J,H0,E,m,t,ie,lm,high.eq,C,B,Q,D,A,F,f];linarith only[S,J,H0,E,m,t,ie,lm,high.eq,C,B,Q,D,A,F,f];rcases h.ubv high with ⟨A,F⟩|⟨A,F,d,f⟩|⟨A,F,d,f⟩|⟨A,F,d,f,C0⟩|⟨A,F,d,f,C0⟩;clear * - G0 A;omega;linarith only[S,J,I,U,E,g,N,high.eq,high.w2,C,B,Q,D,x,B0,f];linarith only[I,U,high.w2,D,x,d];linarith only[ie,high.w2,D,x,F];linarith only[ie,high.w2,D,x,F]
    ·linarith only[S,J,I,U,E,L0,m,s,N,t,lm,high.eq,high.w2,C,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with D|⟨D,x,J0,K0,G0,B0⟩;rcases hb2 C with A|⟨A,F⟩|A;linarith only[J,I,V,l,K,R,E,P,m,s,N,la,high.eq,C,n,y,A];linarith only[I,V,l,K,R,E,P,m,s,N,la,high.eq,C,n,y,A,F];linarith only[J,I,U,l,E,P,g,s,N,lm,high.eq,C,n,y,D,A];linarith only[J,I,U,K,R,E,P,g,N,high.eq,high.w2,C,n,y,D,x,B0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with D|⟨D,x,J0,K0,G0,B0⟩;rcases hb3 C with A|⟨A,F,d⟩|A;linarith only[J,I,V,l,K,R,E,P,m,s,N,la,high.eq,C,n,y,A];linarith only[U,K,R,E,P,g,m,s,N,lm,la,high.eq,C,n,y,D,F];linarith only[J,U,l,E,P,L0,m,s,N,lm,high.eq,C,n,y,D,A];rcases hb3 C with A|⟨A,F,d⟩|A;linarith only[J,I,U,K,R,E,P,g,N,high.eq,C,n,y,D,x,B0,A];linarith only[I,U,E,P,g,N,high.eq,high.w2,C,n,y,D,x,B0,A,F];linarith only[J,I,U,E,g,L0,N,high.eq,high.w2,C,n,y,D,x,B0,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,I,U,K,R,E,P,m,s,N,cm,lm,la,high.eq,high.w2,n,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof
end ProofsH16PassP367
end
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.AP73
open FQ
noncomputable section
def xF9:Int:=33688082
def xFA:Int:=164492572
def xFB:Int:=485537608
def xFC:Int:=328985144
def xFD:Int:=296463485
def xFE:Int:=299703960
def xFF:Int:=815356180
def xFG:Int:=8021402496
def xFH:Int:=3289851440
def xFI:Int:=12510887616
def xFJ:Int:=2528383823
def xFK:Int:=572793340
def xFL:Int:=149851980
def xFM:Int:=17410134
def xFN:Int:=1760870930
def xFO:Int:=2879221672
def xFP:Int:=3669227264
def xFQ:Int:=-898309496
def xFR:Int:=2072593252
def xFS:Int:=348202680
def xFU:Int:=28550091
def xFV:Int:=11333799
def xFW:Int:=997728894
def xFX:Int:=1079770446
def xFY:Int:=757778641
def xFZ:Int:=836116547
def xFa:Int:=63328448
def xFb:Int:=50871916
def xFc:Int:=2236157137
def xFd:Int:=1408504920
def xFe:Int:=6413098884
def xFf:Int:=2345046304
def xFg:Int:=4068532568
def xFh:Int:=2975879820
def xFi:Int:=2256032856
def xFj:Int:=2763830988
def xFl:Int:=114200364
def xFm:Int:=14269654920
def xFn:Int:=2815653228
def xFo:Int:=-2745524859
def xFp:Int:=9032336508
def xFq:Int:=22018057
def xFr:Int:=244779993
def xFs:Int:=915174953
def xFt:Int:=5112771992
def xFu:Int:=38294638788
def xFv:Int:=13224739398
def xFw:Int:=11287860272
def xFx:Int:=7337501324
def xFy:Int:=14338702684
def xFz:Int:=7542537908
def xG0:Int:=2745524859
def xG1:Int:=1721264094
def xG2:Int:=2843101528
def xG3:Int:=115153012
def xG4:Int:=218488312
def xG5:Int:=109824784
def xG6:Int:=66754084
def xG9:Int:=431823795
def xGB:Int:=8535270074
def xGC:Int:=35605842672
def xGD:Int:=11455315424
def xGE:Int:=20202549448
def xGF:Int:=5694068340
def xGG:Int:=15586206500
def xGH:Int:=13574381256
def xGI:Int:=374817038
def xGJ:Int:=2901811916
def xGS:Int:=99599229
def xGY:Int:=19488026814
def xGe:Int:=210261800
def xGq:Int:=3553669132
def xGr:Int:=-196720897
def xGs:Int:=7044146204
def xGu:Int:=735571952
def xGv:Int:=1471143904
def xGz:Int:=14529680
def xH0:Int:=7666987380
def xH1:Int:=-1028288481
def xH2:Int:=4284839528
def xH3:Int:=2555662460
def xH4:Int:=1022264984
def xH5:Int:=3087738840
def xH6:Int:=608706364
def xH7:Int:=440625702
def xH8:Int:=1999025070
def xH9:Int:=29738547
def xHA:Int:=2860442390
def xHB:Int:=504241986
def xHC:Int:=2862076534
def xHD:Int:=55022373
def xHE:Int:=25964111
def xHF:Int:=-434903507
def xHG:Int:=47940230
def xHH:Int:=1774892484
def xHI:Int:=-1088810780
def xHJ:Int:=1486568830
def xHK:Int:=105256056
def xHL:Int:=822083747
def xHM:Int:=3288334996
def xHN:Int:=284462675
def xHO:Int:=2466251247
def xHP:Int:=31817319636
def xHQ:Int:=24848351436
def xHR:Int:=15944872872
def xHS:Int:=3381985140
def xHT:Int:=185565816
def xHU:Int:=1837028466
def xHV:Int:=853068057
def xHW:Int:=4932502494
def xHX:Int:=24820126
def xHZ:Int:=1005586952
def xHc:Int:=7096786720
def xHi:Int:=368308060
def xHj:Int:=2696932339
def xHk:Int:=1892031636
def xHl:Int:=568305344
def xHr:Int:=262412466
def xHs:Int:=91835836
def xHt:Int:=55310800
def xHu:Int:=25880275344
def xHw:Int:=5198257728
def xHx:Int:=864542970
def xHy:Int:=663465708
def xHz:Int:=2809712448
def xI0:Int:=208591105
def xI1:Int:=107734140
def xI2:Int:=468255402
def xI3:Int:=1122179407
def xI4:Int:=2423296670
def xI5:Int:=-67614677
def xI6:Int:=2357814124
def xI7:Int:=2043180818
def xI8:Int:=11753422164
def xI9:Int:=7747024692
def xIA:Int:=4998121904
def xIB:Int:=737184120
def xIC:Int:=1133679771
def xID:Int:=406690770
def xIE:Int:=2885361672
def xIF:Int:=5587283212
def xIG:Int:=565514748
def xIH:Int:=5836343376
def xII:Int:=409735240
def xIJ:Int:=908039064
def xIK:Int:=1322754480
def xIL:Int:=210244656
def xIM:Int:=1071217776
def xIN:Int:=156961254
def xIQ:Int:=2270097660
def xIR:Int:=2697118296
def xIS:Int:=1653443100
def xIT:Int:=5561742080
def xIV:Int:=2712898776
def xIW:Int:=5945102445
def xIX:Int:=20346741570
def xIY:Int:=11342929407
def xIZ:Int:=1881277444
def xIa:Int:=4933547588
def xIb:Int:=1872915855
def xIc:Int:=3635261475
def xId:Int:=52074347295
def xIe:Int:=5492691915
def xIf:Int:=707706630
def xIg:Int:=73140240
def xIh:Int:=144972555
def xIi:Int:=513327195
def xIk:Int:=95104165
def xIl:Int:=1284522778
def xIm:Int:=1575038156
def xIn:Int:=2057922307
def xIo:Int:=997049840
def xIp:Int:=786562632
def xIq:Int:=471555576
def xIr:Int:=44570666
def xIs:Int:=455733280
def xIt:Int:=583390144
def xIv:Int:=8877397872
def xIw:Int:=5519842040
def xIx:Int:=6680799508
def xIy:Int:=25106149
def xIz:Int:=133711998
def xJ3:Int:=1294600106
def xJ4:Int:=14240252332
def xJ5:Int:=12218910024
def xJ6:Int:=12120911424
def xJ7:Int:=7497996198
def xJ8:Int:=1336481490
def xJ9:Int:=16050950072
def xJA:Int:=967372932
def xJB:Int:=4586900824
def xJC:Int:=11993863604
def xJD:Int:=31623299760
def xJE:Int:=24084917752
def xJF:Int:=5864659992
def xJG:Int:=117941823
def xJH:Int:=3412411608
def xJI:Int:=5613223320
def xJJ:Int:=482552492
def xJK:Int:=5692376168
def xJL:Int:=325296728
def xJM:Int:=3589800648
def xJN:Int:=12005491940
def xJO:Int:=574116690
def xJP:Int:=6995182328
def xJQ:Int:=52401764
def xJW:Int:=336764204
def xJX:Int:=8561178950
def xJY:Int:=3462075060
def xSh:Int:=4077621549
def xSi:Int:=4814661927
def xSj:Int:=6615286342
def xSk:Int:=5403301697
def xSl:Int:=1975202979
def xSm:Int:=8798829518
def xSn:Int:=1513206132
def xSo:Int:=2172881739
def xSp:Int:=168103365
def xSq:Int:=172583211
def xSr:Int:=676002852
def xSs:Int:=145970751
def xSt:Int:=1300369143
def xSu:Int:=3025736055
def xSv:Int:=3444337695
def xSw:Int:=294670796
def xSx:Int:=3476179220
def xSy:Int:=10428537660
def xSz:Int:=4712280300
def xT0:Int:=1116271040
def xT1:Int:=4913374630
def xT2:Int:=12417605380
def xT3:Int:=2921323410
def xT4:Int:=2090393710
def xT5:Int:=1243637140
def xT6:Int:=1180340896
def xT7:Int:=370452768
def xT8:Int:=-9855994049
def xT9:Int:=15384323744
def xTA:Int:=2465516020
def xTB:Int:=446508416
def xTC:Int:=22193689936
def xTD:Int:=1224574120
def xTE:Int:=2140904348
def xTF:Int:=210779932
def xTG:Int:=17236335688
def xTH:Int:=19072080764
def xTI:Int:=15408290348
def xTJ:Int:=666097136
def xTK:Int:=3119750628
def xTL:Int:=159121646
def xTM:Int:=3920515276
def xTN:Int:=7853695576
def xTO:Int:=38687904828
def xTP:Int:=2125424676
def xTQ:Int:=3699433428
def xTR:Int:=10135918170
def xTS:Int:=11868011886
def xTT:Int:=13425168558
def xTU:Int:=15871464690
def xTV:Int:=103667555
def xTW:Int:=1118374798
def xTX:Int:=1013591817
def xTY:Int:=249278910
def xTZ:Int:=166987380
def xTa:Int:=291941502
def xTb:Int:=1587146469
def xTc:Int:=-35284637484
def xTd:Int:=2283985924
def xTe:Int:=14007536680
def xTf:Int:=21277100804
def xTg:Int:=18830804672
def xTh:Int:=4266003532
def xTi:Int:=61128450136
def xTj:Int:=11075142596
def xTk:Int:=4178205084
def xTl:Int:=10051094176
def xTm:Int:=3118702172
def xTn:Int:=4883900152
def xTo:Int:=3691113124
def xTp:Int:=-333974760
def xTq:Int:=1047747391
def xTr:Int:=278524664
def xTs:Int:=4059674709
def xTt:Int:=4819977429
def xTu:Int:=6621101456
def xTv:Int:=5390569243
def xTw:Int:=1963755639
def xTx:Int:=1673941620
def xTy:Int:=8839572388
def xTz:Int:=8744099820
def xU0:Int:=715403748
def xU1:Int:=2675547108
def xU2:Int:=12126758784
def xU3:Int:=13800700404
def xU4:Int:=1150544816
def xU5:Int:=-2685858276
def xU6:Int:=10452817164
def xU7:Int:=4795486644
def xU8:Int:=2260929120
def xU9:Int:=1310261600
def xUA:Int:=1908895240
def xUB:Int:=212942480
def xUC:Int:=17425820720
def xUD:Int:=626175114
def xUE:Int:=585387655
def xUF:Int:=194747817
def xUG:Int:=-4924073506
def xUH:Int:=7744519382
def xUI:Int:=1243511016
def xUJ:Int:=11042955638
def xUK:Int:=720643880
def xUL:Int:=1049892382
def xUM:Int:=117118364
def xUN:Int:=8590370789
def xUO:Int:=9584201396
def xUP:Int:=7672263731
def xUQ:Int:=586398209
def xUR:Int:=1130464560
def xUS:Int:=655130800
def xUT:Int:=954447620
def xUU:Int:=106471240
def xUV:Int:=8712910360
def xUW:Int:=327565400
def xUX:Int:=982696200
def xUY:Int:=2529791640
def xUZ:Int:=2939531508
def xUa:Int:=625982085
def xUb:Int:=4900004677
def xUc:Int:=1497194786
def xUd:Int:=20595144390
def xUe:Int:=491348100
def xUf:Int:=715835715
def xUg:Int:=4004891130
def xUh:Int:=-17609437344
def xUi:Int:=1990581364
def xUj:Int:=4088835922
def xUk:Int:=8521234532
def xUl:Int:=50990298134
def xUm:Int:=1732580043
def xUn:Int:=10825799224
def xUo:Int:=16607831856
def xUp:Int:=6260858740
def xUq:Int:=15059603244
def xUr:Int:=4664122986
def xUs:Int:=9146794906
def xUt:Int:=3011715174
def xUu:Int:=14006677308
def xUv:Int:=2891430858
def xUw:Int:=2587280754
def xUx:Int:=406117638
def xUy:Int:=1777461578
def xUz:Int:=2055953898
def xV0:Int:=1473311474
def xV1:Int:=545363798
def xV2:Int:=5332384734
def xV3:Int:=2748980502
def xV4:Int:=556984640
def xV5:Int:=-5040355166
def xV6:Int:=8183505342
def xV7:Int:=1227206332
def xV8:Int:=10594125058
def xV9:Int:=524974318
def xVA:Int:=1032926048
def xVB:Int:=115481960
def xVC:Int:=8360478049
def xVD:Int:=9893660678
def xVE:Int:=7467409037
def xVF:Int:=564769379
def xVG:Int:=3800217295
def xVH:Int:=3394276835
def xVI:Int:=944429253
def xVJ:Int:=334849696
def xVK:Int:=1496351524
def xVL:Int:=2740521856
def xVM:Int:=5780737692
def xVN:Int:=5391653580
def xVO:Int:=5827998834
def xVP:Int:=6491468802
def xVQ:Int:=8099701890
def xVR:Int:=809970189
def xVS:Int:=1729251902
def xVT:Int:=3961040794
def xVU:Int:=-17342213076
def xVV:Int:=1329462976
def xVW:Int:=6788553670
def xVX:Int:=10553659406
def xVY:Int:=8945426318
def xVZ:Int:=2443486138
def xVa:Int:=30554168434
def xVb:Int:=4974050598
def xVc:Int:=167594232
def xVd:Int:=102962484
def xVe:Int:=135052143
def xVf:Int:=1370671242
def xVg:Int:=5812534244
def xVh:Int:=5277961000
def xVi:Int:=3586628644
def xVj:Int:=834714600
def xVk:Int:=1054193832
def xVl:Int:=10759885932
def xVm:Int:=5817307800
def xVn:Int:=1112952800
def xVo:Int:=1360723044
def xVp:Int:=279895657
def xVq:Int:=-10070910201
def xVr:Int:=16767220108
def xVs:Int:=445181120
def xVt:Int:=20777992752
def xVw:Int:=2154365346
def xVx:Int:=3328319622
def xVy:Int:=438885844
def xVz:Int:=1840746990
def xY4:Int:=1127768880
def xY5:Int:=547504150
def xY6:Int:=932798232
def xY7:Int:=437430503
def xY8:Int:=432605749
def xY9:Int:=74213778802
def xYA:Int:=91913341059
def xYB:Int:=27402924329
def xYC:Int:=259460991
def xYD:Int:=114188131289
def xYE:Int:=112500403209
def xYF:Int:=18890128740
def xYG:Int:=134252970035
def xYH:Int:=4171012746
def xYI:Int:=482274576
def xYJ:Int:=1021952152
def xYK:Int:=220303748
def xYL:Int:=1647434672
def xYM:Int:=102090920
def xYN:Int:=526564490
def xYO:Int:=220038089
def xYP:Int:=309333160
def xYQ:Int:=576787000
def xYR:Int:=116686119
def xYS:Int:=295542192
def xYT:Int:=6139575551
def xYU:Int:=15077956170
def xYV:Int:=3202304377
def xYW:Int:=179059896
def xYX:Int:=636724891
def xYY:Int:=9272026512
def xYZ:Int:=8582358756
def xYa:Int:=4927907760
def xYb:Int:=4942304016
def xYc:Int:=335791709
def xYd:Int:=2282998512
def xYe:Int:=920574768
def xYf:Int:=837858840
def xYg:Int:=691333046
def xYh:Int:=2219985580
def xYi:Int:=909172162
def xYj:Int:=219812216
def xYk:Int:=109906108
def xYl:Int:=419697583
def xYm:Int:=1861295379
def xYn:Int:=161936300
def xYo:Int:=486234234
def xYp:Int:=1463745508
def xYq:Int:=1727097820
def xYr:Int:=623758556
def xYs:Int:=247288743
def xYt:Int:=323872600
def xYu:Int:=1082235036
def xYv:Int:=656503620
def xYw:Int:=1412726358
def xYx:Int:=2247743334
def xYy:Int:=1704341222
def xYz:Int:=4963454344
def xZ0:Int:=547816096
def xZ1:Int:=3269924612
def xZ2:Int:=4532428152
def xZ3:Int:=4370002412
def xZ4:Int:=4258613056
def xZ5:Int:=2844670616
def xZ6:Int:=394816907
def xZ7:Int:=4997267400
def xZ8:Int:=2102357760
def xZ9:Int:=1025580680
def xZA:Int:=7495901100
def xZB:Int:=3153536640
def xZC:Int:=1538371020
def xZD:Int:=430241443
def xZE:Int:=1068283828
def xZF:Int:=4202404812
def xZG:Int:=6306032770
def xZH:Int:=2871888228
def xZI:Int:=6992352996
def xZJ:Int:=10449550776
def xZK:Int:=2669285908
def xZL:Int:=27023202820
def xZM:Int:=276764596
def xZN:Int:=1975864500
def xZO:Int:=1234859408
def xZP:Int:=1363651492
def xZQ:Int:=2492868132
def xZR:Int:=9216510684
def xZS:Int:=1129216640
def xZT:Int:=10345727324
def xZU:Int:=131057259
def xZV:Int:=840527860
def xZW:Int:=-11553813887
def xZX:Int:=2308286552
def xZY:Int:=451686656
def xZZ:Int:=9214698504
def xZa:Int:=27421549452
def xZb:Int:=18479518992
def xZc:Int:=1435520680
def xZd:Int:=1535782336
def xZe:Int:=19921466246
def xZf:Int:=15046927192
def xZg:Int:=18072304954
def xZh:Int:=197612912
def xZi:Int:=12464340660
def xZj:Int:=551450805
def xZk:Int:=4269735968
def xZl:Int:=4190011040
def xZm:Int:=3285873628
def xZn:Int:=2094248640
def xZo:Int:=3147663480
def xZp:Int:=12565497960
def xZq:Int:=20317199852
def xZr:Int:=6497089876
def xZs:Int:=2521583580
def xZt:Int:=1957528200
def xZu:Int:=25199344080
def xZv:Int:=875119411
def xZw:Int:=180062819
def xZx:Int:=810520614
def xZy:Int:=-323825598
def xZz:Int:=323825598
def xa0:Int:=2073109934
def xa1:Int:=360125638
def xa2:Int:=7507991948
def xa3:Int:=5034253184
def xa4:Int:=683951236
def xa5:Int:=109605596
def xaK:Int:=1165796760
def xaL:Int:=882258060
def xaN:Int:=2506092135
def xaO:Int:=1165099356
def xaP:Int:=591807690
def xaQ:Int:=4627226924
def xaR:Int:=2673913852
def xaS:Int:=1983858630
def xaT:Int:=441129030
def xaU:Int:=6137193450
def xaV:Int:=2826867225
def xaW:Int:=118361538
def xaX:Int:=565373445
def xah:Int:=17838506020
def xb0:Int:=830104642
def xb1:Int:=1377031637
def xb2:Int:=-102157126
def xb3:Int:=140852927
def xb5:Int:=-42411859
def xdd:Int:=806776627
def xde:Int:=8075501232
def xdf:Int:=3271102100
def xdg:Int:=1191916445
def xdh:Int:=13794783424
def xdi:Int:=7182361448
def xdj:Int:=1700600450
def xdk:Int:=534861092
def xdo:Int:=1087290180
def xdp:Int:=4045313840
def xdq:Int:=8111768480
def xdr:Int:=631929020
def xds:Int:=674218640
def xdt:Int:=8406281200
def xdx:Int:=5043768720
def xdy:Int:=4008998636
def xdz:Int:=1353842320
def xe0:Int:=497326674
def xe1:Int:=2561408039
def xe2:Int:=204075961
def xe3:Int:=768161747
def xe4:Int:=-985560866
def xe5:Int:=985560866
def xe6:Int:=1803753792
def xe7:Int:=2064081365
def xe8:Int:=1213594152
def xe9:Int:=171053634
def xeA:Int:=202265592
def xeB:Int:=3058734713
def xeC:Int:=1422432855
def xeD:Int:=325370496
def xeE:Int:=189578706
def xeF:Int:=326187054
def xeG:Int:=1536323494
def xfG:Int:=6975805744
def xfH:Int:=933272396
def xfI:Int:=1068024724
def xfJ:Int:=8893904550
def xfK:Int:=10915189470
def xfL:Int:=15170302938
def xfM:Int:=742431950
def xfN:Int:=1523871096
def xfO:Int:=3204074172
def xfP:Int:=10065121548
def xfQ:Int:=7424319500
def xfR:Int:=3430523688
def xfS:Int:=1456612824
def xfT:Int:=322936128
def xfU:Int:=443435064
def xfX:Int:=4150160048
def xfY:Int:=1142940488
def xfZ:Int:=726606288
def xfa:Int:=3999114492
def xfb:Int:=7513824792
def xfc:Int:=8547401636
def xfd:Int:=234750820
def xfi:Int:=2738518744
def xfj:Int:=1172283158
def xfk:Int:=4904121688
def xfl:Int:=475665638
def xfm:Int:=-3592866930
def xfn:Int:=7013702907
def xfo:Int:=25912995048
def xfp:Int:=6328500723
def xfq:Int:=5011470512
def xfr:Int:=901089858
def xfs:Int:=11326895040
def xft:Int:=6257574974
def xfu:Int:=16447291074
def xfv:Int:=3108889878
def xfw:Int:=2922254432
def xfx:Int:=1347464244
def xfy:Int:=1124078347
def xfz:Int:=3655453116
def xg0:Int:=5792665520
def xg1:Int:=3720437760
def xg2:Int:=2769502428
def xg3:Int:=5923994868
def xg4:Int:=1323405936
def xg5:Int:=5180761400
def xg6:Int:=777021410
def xg7:Int:=1102838280
def xg8:Int:=162105840
def xg9:Int:=883497260
def xgA:Int:=429984712
def xgB:Int:=777085410
def xgC:Int:=8365309610
def xgD:Int:=3351350778
def xgE:Int:=1723441011
def xgF:Int:=752694709
def xgG:Int:=6893764044
def xgH:Int:=62065460516
def xgI:Int:=8936819432
def xgJ:Int:=48498100012
def xgK:Int:=1778459564
def xgL:Int:=11790160940
def xgM:Int:=23359820224
def xgN:Int:=-35149981164
def xgO:Int:=5033332172
def xgP:Int:=3818000564
def xgQ:Int:=1433231893
def xgR:Int:=690918072
def xgS:Int:=1310929872
def xgT:Int:=9351723900
def xgU:Int:=658948704
def xgV:Int:=400524504
def xgX:Int:=1138813668
def xgY:Int:=436976624
def xgZ:Int:=-57576506
def xga:Int:=9840413664
def xgb:Int:=143941265
def xgc:Int:=1073861908
def xgd:Int:=37634359476
def xge:Int:=3394315242
def xgf:Int:=3569729931
def xgx:Int:=301080550
def xh1:Int:=6921488010
def xh2:Int:=5925495720
def xh3:Int:=6737956554
def xh6:Int:=911769487
def xh7:Int:=454387643
def xhO:Int:=1490819100
def xhP:Int:=349821700
def xhQ:Int:=545822000
def xhU:Int:=895643700
def xhX:Int:=742445113
def xiH:Int:=265060524
def xiI:Int:=8441945090
def xiP:Int:=4413431712
def xiQ:Int:=638976665
def xiR:Int:=-393441794
def xiW:Int:=4249636812
def xiX:Int:=414819604
def xiY:Int:=500863000
def xiZ:Int:=1209135802
def xia:Int:=604567901
def xib:Int:=82589734800
def xic:Int:=15256996708
def xid:Int:=18936302936
def xie:Int:=1039079380
def xif:Int:=171860313
def xig:Int:=871780800
def xih:Int:=38802143832
def xii:Int:=255566246
def xij:Int:=2752991160
def xik:Int:=108630066
def xil:Int:=387552968
def xim:Int:=429171883
def xin:Int:=1665989212
def xio:Int:=7152904780
def xip:Int:=1550211872
def xiq:Int:=10342553652
def xir:Int:=434520264
def xis:Int:=199658552
def xit:Int:=56924746184
def xiu:Int:=8528311028
def xiv:Int:=50574455668
def xiw:Int:=116259236
def xix:Int:=5362672340
def xiy:Int:=25664988616
def xiz:Int:=-31027660956
def xj0:Int:=7749181521
def xj1:Int:=3627407406
def xj2:Int:=1608801702
def xj3:Int:=9263216520
def xj4:Int:=17249999130
def xj5:Int:=131001745
def xjL:Int:=858411646
def xjM:Int:=1225888512
def xjN:Int:=786010470
def xjO:Int:=797870126
def xjP:Int:=729252668
def xjQ:Int:=306950489
def xjR:Int:=612029349
def xjS:Int:=334340670
def xjT:Int:=2107951572
def xjU:Int:=533603107
def xjV:Int:=700773442
def xjW:Int:=9350396208
def xjX:Int:=570847789
def xjY:Int:=1204544074
def xjZ:Int:=1834024430
def xja:Int:=870139408
def xjb:Int:=1034392388
def xjc:Int:=273863146
def xje:Int:=505895536
def xjf:Int:=452577794
def xjh:Int:=2522444668
def xji:Int:=2102320326
def xjj:Int:=170733083
def xjk:Int:=844229982
def xjl:Int:=-599707521
def xjm:Int:=1199659771
def xjn:Int:=515636331
def xjo:Int:=252120993
def xjp:Int:=1168799526
def xjq:Int:=5745612045
def xjr:Int:=3136350136
def xjs:Int:=8250467061
def xjt:Int:=1051160163
def xju:Int:=1551588582
def xjv:Int:=1112438124
def xjw:Int:=132817855
def xjx:Int:=115908411
def xjy:Int:=2176183692
def xjz:Int:=773372130
def xk0:Int:=4871391944
def xk1:Int:=2061577722
def xk2:Int:=232011639
def xk3:Int:=347725233
def xk4:Int:=-4783267551
def xk5:Int:=2098787362
def xk6:Int:=17632457304
def xk7:Int:=1568432865
def xk8:Int:=1573532484
def xk9:Int:=1981208763
def xkA:Int:=18534996624
def xkB:Int:=421076802
def xkC:Int:=1091118396
def xkD:Int:=2038032624
def xkE:Int:=1266070302
def xkF:Int:=2301172764
def xkG:Int:=287174255
def xkH:Int:=185908317
def xkI:Int:=323225781
def xkJ:Int:=175632187
def xkK:Int:=1019048312
def xkL:Int:=283826114
def xkM:Int:=2843560190
def xkN:Int:=131712778
def xkO:Int:=157598668
def xkP:Int:=5785495404
def xkQ:Int:=189213392
def xkR:Int:=21748257588
def xkS:Int:=26435154036
def xlD:Int:=156190878
def xlF:Int:=4086466174
def xlJ:Int:=-549253707
def xlK:Int:=131206233
def xlL:Int:=166320062
def xlN:Int:=688390848
def xlO:Int:=1158000420
def xlQ:Int:=7622392047
def xlR:Int:=200210104
def xlT:Int:=3566748324
def xlW:Int:=2540797349
def xlY:Int:=18074088704
def xlZ:Int:=13978479961
def xla:Int:=220834782
def xlb:Int:=10346496162
def xlc:Int:=2753295241
def xld:Int:=10763678372
def xle:Int:=9847631707
def xlf:Int:=1420239440
def xlg:Int:=15535576579
def xlh:Int:=5759344388
def xli:Int:=3057161208
def xlj:Int:=5135946780
def xlk:Int:=7706724244
def xll:Int:=4632901560
def xlm:Int:=12291566048
def xln:Int:=5759428640
def xlo:Int:=503045220
def xlp:Int:=19998290292
def xlq:Int:=10271893560
def xlr:Int:=16523229840
def xls:Int:=29989466976
def xlt:Int:=251264139
def xlu:Int:=711580139
def xlv:Int:=119199844
def xlw:Int:=123129823
def xlx:Int:=1059544501
def xly:Int:=313146446
def xlz:Int:=501775679
def xm0:Int:=586338411
def xm1:Int:=375767310
def xm2:Int:=370644787
def xm3:Int:=251250097
def xm4:Int:=327351167
def xm5:Int:=317370256
def xm6:Int:=996937679
def xm7:Int:=273191965
def xm8:Int:=666971888
def xm9:Int:=876790390
def xmA:Int:=415707749
def xmB:Int:=505274974
def xmC:Int:=120133247
def xmD:Int:=262589163
def xmE:Int:=4534719084
def xmF:Int:=1666129364
def xmG:Int:=415573464
def xmH:Int:=2935398316
def xmI:Int:=3487141298
def xmJ:Int:=1626763080
def xmK:Int:=8172723272
def xmL:Int:=746770184
def xmM:Int:=621156327
def xmN:Int:=1666524191
def xmO:Int:=6305290230
def xmP:Int:=1560951360
def xmQ:Int:=250511540
def xmR:Int:=480301650
def xmS:Int:=368592060
def xmT:Int:=260141890
def xmU:Int:=1891587069
def xmV:Int:=-2888515869
def xmW:Int:=1130043039
def xmX:Int:=202534548
def xmY:Int:=-911461637
def xmZ:Int:=604475367
def xma:Int:=1868648408
def xmb:Int:=7665023412
def xmc:Int:=12800192508
def xmd:Int:=8838535380
def xme:Int:=14369805048
def xmf:Int:=1308074450
def xmg:Int:=3743526656
def xmh:Int:=1744833456
def xmi:Int:=8229134784
def xmj:Int:=1102295400
def xmk:Int:=175203880
def xml:Int:=892681480
def xmn:Int:=39409722228
def xmo:Int:=18569812284
def xmp:Int:=2819444836
def xmq:Int:=2268397080
def xmr:Int:=14081995724
def xms:Int:=106584944204
def xmt:Int:=10442055952
def xmu:Int:=50018375912
def xmv:Int:=5036750944
def xmw:Int:=-35582790384
def xmx:Int:=1210718752
def xmy:Int:=2326444608
def xmz:Int:=525567672
def xn0:Int:=1763672640
def xn1:Int:=280326208
def xn2:Int:=1428290368
def xn8:Int:=328536216
def xnz:Int:=3018066512
def xo0:Int:=5120630116
def xo1:Int:=-234774251
def xo5:Int:=6454090731
def xo9:Int:=749166342
def xoA:Int:=2572087996
def xoB:Int:=339019901
def xoC:Int:=388699142
def xoD:Int:=2403786979
def xoE:Int:=-1729614960
def xoF:Int:=524119688
def xoG:Int:=100109004
def xoH:Int:=210443468
def xoI:Int:=101505644
def xoJ:Int:=2991149520
def xoK:Int:=267443998
def xoL:Int:=389831129
def xoM:Int:=102509146
def xoN:Int:=28204866916
def xoO:Int:=10164189828
def xoP:Int:=5632746832
def xoQ:Int:=11075656388
def xoR:Int:=30274001440
def xoS:Int:=2696173700
def xoT:Int:=19734373024
def xoU:Int:=2880750172
def xoV:Int:=3615285456
def xoW:Int:=2851922112
def xoX:Int:=10826853836
def xoY:Int:=3336947256
def xoZ:Int:=9215544688
def xoa:Int:=5732756524
def xob:Int:=278338200
def xoc:Int:=20042398524
def xod:Int:=10082493024
def xoe:Int:=16559526120
def xof:Int:=30267298608
def xog:Int:=304694826
def xoh:Int:=923500016
def xoi:Int:=3461905284
def xoj:Int:=5573475376
def xok:Int:=1927745976
def xol:Int:=2350448812
def xom:Int:=1556491536
def xon:Int:=1453525684
def xoo:Int:=278174098
def xop:Int:=1017844384
def xoq:Int:=923443856
def xor:Int:=4067162596
def xos:Int:=121668216
def xoz:Int:=133721999
def xp0:Int:=224044042
def xp1:Int:=640184365
def xp2:Int:=16891831544
def xp4:Int:=2178221048
def xp5:Int:=922050668
def xp7:Int:=14146667280
def xp8:Int:=1081567076
def xp9:Int:=8186649656
def xpA:Int:=3765832648
def xpB:Int:=12279974484
def xpC:Int:=3515624522
def xpD:Int:=2203443162
def xpE:Int:=2219349468
def xpF:Int:=3180751605
def xpG:Int:=1947675933
def xpH:Int:=2390568856
def xpI:Int:=6777873684
def xpJ:Int:=12346333584
def xpK:Int:=7852997208
def xpL:Int:=13923265224
def xpM:Int:=1314173700
def xpN:Int:=1218557132
def xpO:Int:=1051287760
def xpP:Int:=13637062192
def xpQ:Int:=6441925836
def xpR:Int:=8768615924
def xpS:Int:=526518680
def xpT:Int:=25546121860
def xpU:Int:=2683716156
def xpV:Int:=23669263140
def xpW:Int:=12698112160
def xpX:Int:=33104993232
def xpY:Int:=1875728307
def xpn:Int:=156769308
def xpo:Int:=505487400
def xpp:Int:=37629663564
def xpq:Int:=3434352534
def xpr:Int:=825046989
def xps:Int:=572473836
def xpu:Int:=-8996648613
def xvx:Int:=-11761545828
def xvy:Int:=150585758700
def xvz:Int:=218602495500
def xw0:Int:=121390346730
def xw1:Int:=130693655400
def xw2:Int:=268667218590
def xwB:Int:=-12884163075
def xwC:Int:=168208679224
def xwD:Int:=167555835460
def xwE:Int:=190121323064
def xwF:Int:=-10503467170
def xwJ:Int:=-12559714950
def xwM:Int:=-14820065286
def xwN:Int:=-11716660388
def xwT:Int:=-20565769620
def xwU:Int:=344999982600
def xwV:Int:=174421681300
def xwa:Int:=14580000019440
def xwb:Int:=906541875576
def xwc:Int:=14580000000000
def xwd:Int:=152951570124
def xwe:Int:=150288234124
def xwf:Int:=1128799890580
def xwg:Int:=439053288808
def xwh:Int:=1243599984008
def xwi:Int:=280731009952
def xwj:Int:=1456935627996
def xwk:Int:=-21270982500
def xwm:Int:=108071532472
def xwn:Int:=-30773879292
def xws:Int:=-10415495395
def xwx:Int:=144314181044
def xwy:Int:=407288031232
def xwz:Int:=475291199784
def xx0:Int:=-12157313190
def xx1:Int:=273871331280
def xx2:Int:=273850176540
def xx3:Int:=196324930200
def xx4:Int:=164156872200
def xx5:Int:=-12258651056
end
end ProximityPrize.SubmissionBinaryLower.AP73
end
