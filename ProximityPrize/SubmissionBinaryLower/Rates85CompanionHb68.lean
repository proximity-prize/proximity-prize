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
theorem uBQ4:Rules53 .p 128 ⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,J,W,d,K,f,g,j,l,R,m,n,o,s⟩,D,_,E,_,_,F,O,P,I,U,_,_,Q,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,N⟩|⟨A,B,C,N,S⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩;linarith only[D,J,ezr,erz,A,B,C,N];linarith only[D,J,ezr,erz,A,B,C,S];linarith only[D,E,I,J,ezr,erz,A,B];linarith only[D,E,I,U,F,h.oddLimit,R,ez,ezr,erz,A,C];linarith only[D,E,I,U,F,h.oddLimit,R,ez,ezr,erz,A,B];linarith only[D,E,P,F,Q,O,K,ez,kwz,A,B,C];linarith only[D,E,I,P,F,Q,O,K,ez,kwz,A,C];linarith only[D,E,I,P,F,Q,O,K,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨d,Q,R,f,O,S,U,g,j,l,m,n,o,s⟩,D,_,P,_,_,E,N,_,F,I,V,_,J,_,_,_,W,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩;linarith only[D,P,F,I,E,J,N,O,U,hg,ie,gr,A];linarith only[D,P,F,I,E,V,J,N,R,hg,gr,A,C];rcases hf with K|K;linarith only[D,F,I,E,J,N,O,hg,ie,B,A,C,K];linarith only[D,F,I,E,W,J,N,S,ie,her,B,A,C,K];linarith only[D,P,F,I,E,J,Q,O,ef,gr,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨n,o,W,s,S,O,t,d,x,f,ya,ay,R,rb⟩,J,_,_,_,_,D,K,U,g,E,j,_,N,_,_,l,Q,_,V,m⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,P,I⟩|⟨B,C,P,I⟩|⟨B,C,P⟩;rcases nu with A|A;linarith only[J,E,D,Q,N,K,O,hg,ie,hs,hL,hX,B,C,A];linarith only[J,E,D,j,V,S,hg,hk,hL,hX,B,C,A];rcases nu with A|A;linarith only[J,E,D,Q,N,K,O,hg,ie,hs,xmu,B,C,I,A];linarith only[J,E,D,N,K,S,hg,ie,hs,xmu,B,C,I,A];rcases nu with A|A;linarith only[J,E,D,Q,N,K,O,hg,ie,hs,lmu,xmu,B,I,A];linarith only[J,U,D,m,W,hg,ie,hs,lmu,xmu,B,I,A];linarith only[E,D,N,K,d,R,ie,hs,rv,F,B,C,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[g,U,D,Q,V,O,R,ie,hs,hL,xmu,F,y,A];linarith only[E,D,N,K,l,h.oddLimit,O,f,R,ie,hs,lmu,xmu,F,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,ut,t,P,uk,ur,ue,yn,ya,ay,N,rb⟩,f,_,J,_,g,O,S,l,K,Q,C0,_,U,_,_,C1,W,_,D1,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,m⟩|⟨D,m⟩|⟨D,m⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,A,R,n⟩|⟨B,A,R⟩|⟨B,A,R⟩|⟨B,A⟩|⟨B,A,R,n⟩|⟨B,A,R⟩|⟨B,A,R,_⟩|⟨B,A⟩
   ·linarith only[l,g,W,D1,hg,ie,hw,high.eq,B]
   ·linarith only[f,J,Q,W,U,S,P,hg,ie,hw,high.eq,B,A,R]
   ·linarith only[f,K,g,W,U,S,P,hg,ie,hw,high.eq,B,A,R]
   ·obtain E|E:=h.byR74 57;linarith only[f,J,K,g,C0,W,U,S,P,hg,high.eq,B,A,E];linarith only[J,K,Q,O,U,S,P,N,ie,high.eq,D,B,A,E]
   ·obtain E|E:=step53 r 102;obtain F|F:=h.byR74 50;linarith only[l,g,W,U,S,hg,ie,high.eq,B,F];linarith only[g,W,U,S,hg,ie,high.eq,B,E,F];rcases h.uCases with F|⟨F,o,x,E0,D0⟩;obtain I|I:=h.byR74 51;rcases h.vCases with C|⟨C,H0,K0,L0,R0,S0⟩;linarith only[U,S,N,D,B,A,R,n,E,F,I,C];linarith only[l,hg,high.eq,B,I,H0,L0];obtain C|C:=step53 k 77;linarith only[g,U,S,N,ie,D,B,A,R,n,F,I,C];rcases h.vCases with V|⟨V,M0,T0,N0,U0,X0⟩;linarith only[O,N,ie,D,B,A,R,n,F,I,C,V];linarith only[l,O,t,N,ie,high.eq,D,A,R,n,I,M0,N0];obtain I|I:=step53 k 77;obtain C|C:=step53 e 0;linarith only[g,U,S,hg,ie,high.eq,B,x,I,C];linarith only[f,C0,U,S,P,hg,high.eq,B,A,R,n,x,I,C];rcases h.fix with C|⟨C,H0,K0⟩;clear * - o C;omega;obtain V|V:=step53 r 104;linarith only[f,Q,O,P,hg,high.eq,B,A,R,n,F,I,V];linarith only[O,t,N,ie,D,B,A,R,n,F,I,V]
   ·obtain E|E:=step53 r 89;linarith only[f,J,g,W,U,S,P,hg,ie,high.eq,B,A,R,E];rcases h.uCases with F|⟨F,o,x,E0,D0⟩;obtain I|I:=step53 k 83;obtain C|C:=step53 e 0;linarith only[g,U,S,ie,B,E,I,C];linarith only[J,C0,U,S,P,N,la,high.eq,B,A,R,E,I,C];rcases h.vCases with C|⟨C,H0,K0,L0,R0,S0⟩;linarith only[f,J,O,un,P,N,ie,high.eq,B,A,R,I,C];linarith only[f,J,O,U,S,un,P,hg,ie,high.eq,B,A,R,C];obtain I|I:=step53 r 91;linarith only[f,J,g,U,S,P,hg,ie,high.eq,B,A,R,F,I];linarith only[J,Q,O,U,S,t,N,ie,D,B,A,R,I]
   ·linarith only[K,l,O,W,P,N,ie,lm,high.eq,D,B,A,R]
   ·rcases se D B with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨E,d⟩|⟨E,d,A0,I0⟩|⟨E,d,A0,I0⟩|⟨E,d,A0,I0,V0⟩|⟨E,d,A0,I0,V0⟩;rcases h.vCases with F|⟨F,o,x,E0,D0,J0⟩;obtain I|I:=h.byT74 0;obtain C|C:=h.byR74 43;linarith only[f,J,K,l,t,P,ie,high.eq,high.w5,B,A,E,I,C];obtain V|V:=step53 k 138;linarith only[J,K,Q,um,N,ie,lm,high.eq,D,B,A,C,V];linarith only[J,K,Q,O,t,N,D,A,eq7,F,C,V];obtain C|C:=h.byR74 42;linarith only[f,J,K,Q,g,C0,W,P,lm,high.w2,B,A,C];rcases h.uCases with V|⟨V,M0,T0,N0,U0⟩;obtain s|s:=step53 T 96;obtain j|j:=step53 k 138;linarith only[J,K,Q,N,ie,lm,high.eq,D,B,A,C,V,j];linarith only[J,K,O,N,ie,D,A,eq7,F,C,V,j];obtain j|j:=step53 k 138;linarith only[J,K,Q,N,ie,lm,high.eq,D,B,A,C,V,j];linarith only[J,K,O,N,ie,D,A,eq7,F,C,V,j];obtain s|s:=h.byR74 43;linarith only[f,J,K,l,t,P,ie,high.eq,high.w5,B,A,V,s];obtain j|j:=h.byT74 23;obtain B0|B0:=step53 k 138;linarith only[l,g,ie,high.w5,D,B,s,B0];linarith only[J,K,Q,O,t,N,D,A,eq7,F,s,B0];obtain B0|B0:=step53 k 138;linarith only[J,K,Q,um,N,ie,lm,high.eq,D,B,A,s,B0];linarith only[J,K,Q,O,t,N,D,A,eq7,F,s,B0];clear * - E D0;omega;obtain F|F:=h.byR74 42;linarith only[f,J,K,l,C0,W,P,hg,lm,high.eq,B,A,F];rcases h.vCases with I|⟨I,W0,Y0,Z0,A1,B1⟩;linarith only[J,K,O,ut,N,ie,high.eq,D,B,A,E,d,F,I];linarith only[J,K,O,P,N,ie,high.eq,high.w2,D,B,A,I,W0];rcases h.vCases with F|⟨F,o,x,E0,D0,J0⟩;linarith only[J,K,O,P,N,lm,high.eq,high.w2,D,B,A,d,F];linarith only[J,K,O,P,N,high.eq,high.w2,D,B,A,A0,F,o];rcases h.vCases with F|⟨F,o,x,E0,D0,J0⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[g,ay,ie,lm,high.eq,d,I];obtain C|C:=step53 k 138;linarith only[J,K,l,ut,ya,N,ie,lm,high.eq,D,B,A,E,I,C];linarith only[f,J,K,Q,O,ut,hg,high.eq,A,eq7,E,d,F,C];linarith only[Q,ie,A0,F];rcases h.vCases with F|⟨F,o,x,E0,D0,J0⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[J,K,Q,ut,ay,N,ie,lm,high.eq,D,B,A,E,d,I];obtain C|C:=step53 k 138;linarith only[J,K,Q,um,ya,N,ie,lm,high.w5,D,B,A,I,C];linarith only[f,J,K,Q,O,ut,hg,high.eq,A,eq7,E,d,F,C];linarith only[ie,high.w2,d,F,o]
    ·linarith only[J,K,Q,O,C0,C1,P,N,high.w2,high.w5,D,A,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 D with E|⟨E,d⟩|E;linarith only[J,K,Q,O,W,U,S,P,ie,high.eq,D,m,y,E];linarith only[K,Q,O,W,U,S,P,ie,high.eq,D,m,y,E,d];linarith only[J,K,Q,O,C0,W,um,high.eq,high.w5,D,m,y,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 D with E|⟨E,d,A0⟩|E;linarith only[J,K,Q,O,W,U,S,P,ie,high.eq,D,m,y,E];linarith only[Q,O,W,U,S,P,N,ie,high.eq,high.w2,y,E,d,A0];linarith only[J,K,Q,O,C0,W,um,high.eq,high.w5,D,m,y,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,K,Q,O,W,U,S,P,N,ie,high.eq,high.w2,m,y]
