import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSe:Rules53 .g 64 ⟨394091392,394091392,-1108566400,235663364,318619836,-554283200,-158428028,0,16848554,559966848,0,0,-158492760,0,14818353,0,11024372⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,D,C⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩;linarith only[A,erz,ezr,h.q.hc,un,B,C];linarith only[un,h.q.hc,erz,ezr,h.q.hL,B,A];linarith only[un,h.q.hc,erz,ezr,h.q.hL,B,A];linarith only[un,h.q.hc,erz,ezr,h.q.hL,B,A];linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,B,uv,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,R,d,f,E,S,j,l,m,n,o,s,N,t⟩,O,_,D,_,_,F,J,P,_,_,Q,_,K,_,_,_,_,_,_,V⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,I⟩|⟨B,C,I⟩|⟨B,C⟩;rcases hf with A|A;linarith only[F,A,ie,V,J,O,K,Q,E,D,C,hg];linarith only[B,A,ie,J,O,K,Q,S,R,D,C,hg];rcases hf with A|A;linarith only[J,B,Q,F,O,K,ie,A,E,D,C,hg];linarith only[J,B,ie,Q,O,K,S,A,R,D,C,hg];rcases id hp with A|⟨A,U⟩|A;clear * - A B;omega;linarith only[J,ie,P,her,gr,K,N,F,E,U,I,B];linarith only[hw,ie,P,her,gr,N,F,E,D,I,A];linarith only[hw,ie,P,her,gr,N,E,F,D,I,B];linarith only[hw,ie,P,her,gr,E,N,F,D,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,O,t,x,P,Q,W,ur,ue,yn,ya,ay,R,rb⟩,N,_,_,_,_,U,C,_,_,n,E,_,D,_,o,_,_,_,s,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,I⟩|⟨B,I,J,K⟩|⟨B,I,J,K⟩|⟨B,I,J⟩
   ·rcases nu with A|A;linarith only[hk,E,C,A,N,D,ie,Q,O,B,I,lmu,hg];linarith only[C,hk,E,U,A,N,D,ie,P,B,I,lmu,hg]
   ·rcases nu with A|A;linarith only[hk,E,C,A,N,D,ie,Q,O,K,B,hg,I];linarith only[C,hk,E,U,A,N,D,ie,P,K,B,hg,I]
   ·rcases nu with A|A;linarith only[hk,E,C,B,N,D,ie,Q,O,hg,A,lmu,K];linarith only[C,hk,E,U,B,N,D,ie,P,hg,A,lmu,K]
   ·rcases nu with A|A
    ·linarith only[hk,E,C,rv,A,F,D,ie,Q,O,R,lmu,J]
    ·rcases h.vCases with S|⟨S,d,f,j,l,m⟩
     ·linarith only[hk,s,n,S,F,W,R,B,o,J]
     ·have vr:=hv S
      linarith only[C,hk,P,F,D,U,ie,S,R,B,rv,J]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,E,C,A,Q,D,ie,R,O,y,hL,lmu,F];linarith only[C,hk,E,A,ie,D,R,P,y,rv,lmu,V,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,x,uv,j,uk,ur,ue,yn,ya,ay,Q,rb⟩,t,_,U,_,O,V,o,d,_,C0,P,_,m,_,_,_,D0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,G0⟩|⟨E,G0⟩|⟨E,G0⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,R,S,Q0⟩|⟨A,R,S⟩|⟨A,R,S⟩|⟨A,R⟩|⟨A,R,S,Q0⟩|⟨A,R,S⟩|⟨A,R,S,_⟩|⟨A,R⟩
   ·linarith only[hw,high.eq,m,P,O,o,D0,A,hg]
   ·linarith only[O,D0,P,A,m,hw,o,high.eq,hg]
   ·linarith only[j,o,ie,un,t,m,P,hg,high.eq,R,S,A]
   ·linarith only[ie,high.eq,o,P,t,m,j,hg,un,U,R,A]
   ·linarith only[ie,high.eq,m,o,P,t,j,hg,un,R,Q0,A]
   ·obtain B|B:=h.byR74 22;rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;obtain C|C:=h.byR74 21;linarith only[P,O,o,C,D0,high.eq,m,hg,d,A];obtain I|I:=step53 r 44;linarith only[ie,high.eq,m,D0,o,O,hg,C,I,A];rcases h.uCases with F|⟨F,D1,S0,E1,F1⟩;obtain N|N:=step53 k 41;obtain J|J:=step53 i 0;linarith only[I,J,O,m,N,o,A];rcases h.ueM high with ⟨f,N0⟩|f|⟨f,N0,R0,T0⟩|⟨f,N0,R0,T0⟩;obtain l|l:=h.byT74 0;linarith only[l,F,f];obtain A0|A0:=step53 k 40;linarith only[o,P,I,O,A0,m,A];linarith only[J,I,E,P,ie,F,Q,U,S,A0,A];linarith only[high.eq,J,Q,I,E,P,ie,F,U,S,f,A];linarith only[m,high.eq,N0,hg,O,d,o,P,B,A];linarith only[B,hg,high.eq,o,O,R0,d,m,A];linarith only[I,high.eq,N,B,t,m,D,V,la,j,U,S,A];linarith only[d,high.eq,o,S0,O,m,hg,B,P,A];linarith only[B,K,high.eq,d,hg,s,A];rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;linarith only[B,high.eq,C0,Q,D,E,m,j,ie,U,S,o,A];linarith only[high.eq,ie,j,V,E,B,Q,uv,U,S,K,A]
   ·rcases h.vCases with B|⟨B,W,F0,L0,O0,G1⟩;rcases h.ubv high with ⟨D,K⟩|⟨D,K,n,s⟩|⟨D,K,n,s⟩|⟨D,K,n,s,B0⟩|⟨D,K,n,s,B0⟩;rcases h.cash67 with C|⟨C,U0⟩;clear * - D C;omega;obtain I|I:=h.byT74 0;obtain F|F:=step53 k 53;obtain N|N:=step53 e 0;linarith only[O,N,high.eq,E,ie,F,lm,A];obtain J|J:=h.byR74 21;linarith only[hg,J,P,j,O,lm,D,I,d];linarith only[Q,high.w5,J,E,N,um,R,S,B,A];linarith only[B,A,high.eq,t,D,V,j,F,I,R,S,C0,hg];obtain F|F:=h.byR74 21;obtain N|N:=step53 r 42;linarith only[ie,D0,hg,O,lm,P,N];rcases h.uCases with J|⟨J,V0,P0,W0,X0⟩;obtain f|f:=step53 k 53;obtain l|l:=step53 i 0;linarith only[high.eq,l,f,lm,E,F,N,A];obtain A0|A0:=step53 k 52;linarith only[A0,high.eq,ie,lm,E,P,O,A];linarith only[ie,l,A,Q,N,B,E,A0,J,R,S];linarith only[N,V,F,A,B,t,D0,high.eq,f,j,R,S];linarith only[hg,P,F,lm,O,P0,d];rcases h.uCases with N|⟨N,Y0,Z0,A1,B1⟩;obtain J|J:=step53 k 53;linarith only[Q,N,ie,high.eq,E,F,J,B,R,S,lm,A];linarith only[C0,V,A,E,B,J,N,R,S,F,Q];obtain J|J:=step53 k 53;obtain f|f:=ubS (ubj a) (by decide) 1;linarith only[ie,F,lm,high.eq,E,ay,f,J,O,A];obtain l|l:=step53 r 44;linarith only[ie,hg,lm,ya,l,F,f,O];linarith only[ie,Q,um,high.w5,E,J,l,R,S,B,A];linarith only[hg,V,A,high.eq,t,uv,J,j,N,R,S,C0];obtain C|C:=h.byR74 21;obtain I|I:=step53 r 42;linarith only[O,P,K,I,lm,hg,high.eq,D0];linarith only[high.eq,n,B,I,Q,E,D,x,R,S,C,A];linarith only[K,C0,B,C,E,Q,high.eq,D,x,R,S,V,A];obtain C|C:=step53 k 53;linarith only[lm,C,E,d,K,B,high.eq,A];linarith only[hg,n,d,V,t,C,B,D,x,R,S,high.eq,A];obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[lm,O,high.eq,ay,K,ie,C];obtain I|I:=step53 k 53;obtain F|F:=h.byR74 21;linarith only[lm,O,ya,P,hg,C,F,d];linarith only[ie,B,F,I,E,high.w5,D,x,R,S,Q,A];linarith only[B,I,K,V,t,C0,hg,D,x,R,S,A,high.eq];obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[K,ie,high.eq,O,lm,ay,C];obtain I|I:=step53 k 53;obtain F|F:=h.byR74 21;linarith only[hg,F,P,d,lm,C,ya,O];linarith only[Q,high.w5,I,E,ie,F,D,x,R,S,B,A];linarith only[high.eq,I,ie,B,A,t,K,D,x,R,S,V,hg];rcases h.ubv high with ⟨D,K⟩|⟨D,K,n,s⟩|⟨D,K,n,s⟩|⟨D,K,n,s,B0⟩|⟨D,K,n,s,B0⟩;clear * - D O0;omega;obtain C|C:=h.byR74 21;linarith only[B,P,C,high.eq,hg,high.w2,W,d];linarith only[high.eq,j,C,E,V,Q,ie,uv,R,S,W,A];linarith only[V,B,n,d,high.w2,W];linarith only[B,high.w2,ie,K,W];linarith only[K,ie,B,high.w2,W]
   ·rcases se E A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨B,W⟩|⟨B,W,F0,L0⟩|⟨B,W,F0,L0⟩|⟨B,W,F0,L0,O0⟩|⟨B,W,F0,L0,O0⟩;rcases h.cash67 with D|⟨D,K⟩;clear * - B D;omega;rcases h.vCases with C|⟨C,U0,H1,I1,C1,J1⟩;obtain I|I:=h.byT74 0;obtain F|F:=step53 k 69;obtain N|N:=step53 e 0;linarith only[O,N,high.eq,E,ie,F,lm,A];obtain J|J:=h.byR74 21;linarith only[hg,B,P,j,lm,O,J,I,d];linarith only[Q,um,high.w5,E,N,J,U,y7,C,A];linarith only[B,eq7,high.eq,t,uv,V,j,F,I,U,y7,C0,hg];obtain F|F:=h.byR74 21;obtain N|N:=step53 r 42;linarith only[ie,hg,D0,O,P,lm,N];rcases h.uCases with J|⟨J,V0,P0,W0,X0⟩;obtain f|f:=step53 k 69;obtain l|l:=step53 i 0;linarith only[high.eq,l,f,F,E,N,lm,A];obtain A0|A0:=step53 k 68;linarith only[A0,high.eq,ie,P,E,lm,O,A];linarith only[ie,E,eq7,Q,N,C,l,A0,J,U,y7];linarith only[N,V,F,eq7,C,t,D0,high.eq,f,j,U,y7];linarith only[hg,P,F,lm,O,P0,d];rcases h.uCases with N|⟨N,Y0,Z0,A1,B1⟩;obtain J|J:=step53 k 69;linarith only[Q,high.eq,ie,E,F,J,C,N,U,y7,lm,A];linarith only[C0,V,eq7,E,C,J,N,U,y7,F,Q];obtain J|J:=step53 k 69;obtain f|f:=ubS (ubj a) (by decide) 1;linarith only[ie,high.eq,F,ay,lm,E,f,J,O,A];obtain l|l:=step53 r 44;linarith only[ie,lm,hg,l,f,F,O,ya];linarith only[ie,Q,high.w5,J,E,l,C,um,U,y7,A];linarith only[hg,V,eq7,high.eq,t,uv,J,j,N,U,y7,C0];clear * - C1 B;omega;rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;obtain C|C:=h.byR74 21;obtain I|I:=step53 r 42;linarith only[lm,P,W,I,O,hg,high.eq,D0];linarith only[D,high.eq,I,F0,E,Q,B,x,U,y7,C,A];linarith only[W,D,V,C0,E,Q,high.eq,B,x,U,y7,C,A];obtain C|C:=h.byR74 21;linarith only[high.eq,P,K,D,hg,high.w2,C,d];linarith only[V,ie,j,E,Q,high.eq,C,uv,U,y7,K,A];rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;obtain C|C:=step53 k 69;linarith only[lm,D,E,d,W,C,high.eq,A];linarith only[high.eq,F0,d,hg,t,C,D,B,x,U,y7,V,eq7];linarith only[V,F0,high.w2,d,D,K];rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[O,high.eq,lm,W,ie,ay,C];obtain I|I:=step53 k 69;obtain F|F:=h.byR74 21;linarith only[O,hg,ya,lm,P,C,F,d];linarith only[F,Q,ie,high.w5,E,D,I,B,x,U,y7,A];linarith only[C0,hg,W,D,V,t,high.eq,I,B,x,U,y7,eq7];linarith only[D,high.w2,W,ie,K];rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[W,ay,high.eq,O,lm,ie,C];obtain I|I:=step53 k 69;obtain F|F:=h.byR74 21;linarith only[C,hg,P,lm,F,O,ya,d];linarith only[I,high.w5,D,F,E,Q,B,x,U,y7,ie,A];linarith only[I,high.eq,ie,W,eq7,t,D,B,x,U,y7,V,hg];linarith only[W,D,high.w2,ie,K]
    ·linarith only[ge8,d,V,ie,E,Q,high.w2,high.w5,U,R,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 E with B|⟨B,W⟩|B;linarith only[j,high.eq,P,G0,B,m,ie,o,un,U,y,E];linarith only[o,j,G0,high.eq,P,m,E,ie,un,W,y,B];linarith only[B,V,d,G0,ie,E,high.w2,high.w5,U,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 E with B|⟨B,W,F0⟩|B;linarith only[j,G0,P,B,high.eq,m,ie,o,un,U,y,E];rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;linarith only[E,lm,D,D0,high.eq,ie,o,B,Q,j,W,y,m];linarith only[E,V,uv,high.eq,high.w2,ie,Q,D,W,y,K,B];linarith only[B,E,V,d,ie,Q,high.w2,high.w5,U,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j,high.eq,P,high.w2,G0,m,ie,o,un,U,y,Q]
