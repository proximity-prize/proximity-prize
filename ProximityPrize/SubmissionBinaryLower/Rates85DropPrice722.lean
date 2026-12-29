import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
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
