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
theorem uBSf:Rules53 .p 16 ⟨17138279413758080,17138279413758080,-34966907842649888,8836134430600312,9516582896591376,-18352717327191688,-6563618171424280,0,1917646124325648,19567155240625296,0,0,-4374920401854298,0,222610341632581,488367496711020,336562757531819⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨R,J,W,d,S,f,V,g,j,l,m,n,o,s⟩,E,_,I,_,K,F,P,_,N,_,_,_,Q,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,O⟩|⟨A,B,C,O,U⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩;linarith only[F,A,R,erz,ezr,E,J,B,C,O];linarith only[F,A,R,erz,ezr,E,J,B,C,U];linarith only[K,erz,ezr,E,F,J,I,N,B,A];linarith only[K,erz,ezr,E,F,J,I,N,C,A];linarith only[F,K,erz,E,ezr,J,I,N,B,A];obtain D|D:=h.byR74 1;linarith only[K,ez,kwz,D,A];linarith only[P,kz,D,ez,E,Q,F,I,B,C,S,A];linarith only[P,kz,kwz,ez,E,Q,F,V,I,N,C,A];obtain D|D:=h.byR74 3;linarith only[D,K,kwz,ez,A];linarith only[P,kz,D,ez,E,Q,F,I,N,B,S,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,R,t,x,S,P,uk,ur,ue,yn,ya,ay,U,rb⟩,V,_,J,_,_,F,N,d,D,n,O,_,I,_,_,_,o,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨E,B⟩|⟨E,B,K⟩|⟨E,B,K⟩|⟨E,B⟩;linarith only[d,I,E,ie,her,gr,F,N,S,J,D,B,U];rcases hf with A|A;linarith only[N,B,ie,F,O,V,I,A,S,J,D,K,hg];linarith only[N,B,ie,O,V,I,P,A,R,J,D,K,hg];rcases hf with A|A;linarith only[N,A,ie,F,V,I,hg,O,S,B,D,K,E];obtain C|C:=step53 r 17;rcases h.vCases with W|⟨W,f,j,g,l,m⟩;linarith only[A,her,o,F,N,I,E,U,n,P,B,D,K,W];linarith only[g,A,f,E,hg,C];linarith only[U,ie,F,C,N,I,P,d,A,R,B,D,K,E];rcases hf with A|A;linarith only[N,A,ie,F,V,I,hg,O,S,J,D,B,ef];rcases h.bucket hg with C|⟨C,Q⟩|⟨C,Q⟩|⟨C,Q⟩;linarith only[E,d,ie,U,F,hw,her,C,S,J,D,B];linarith only[ef,O,Q,A,hw,I,ie,C,F,R,J,D,B,P];linarith only[C,Q,O,hw,ef,I,ie,A,F,R,J,D,B,P];linarith only[A,hw,O,F,Q,ef,I,P,ie,R,J,D,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,O,W,d,P,Q,f,U,g,j,l,m,S,n⟩,K,_,_,_,_,N,D,_,_,_,F,_,E,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step hg
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,R,J⟩|⟨B,C,R,J⟩|⟨B,C,R⟩;rcases nu with A|A;linarith only[hk,F,D,A,K,E,ie,Q,O,B,hX,C,lmu,hg];linarith only[D,hk,F,N,A,K,E,ie,P,B,hX,C,lmu,hg];rcases nu with A|A;linarith only[hk,F,D,J,K,E,ie,Q,O,hg,B,A,xmu,C];linarith only[D,hk,F,N,J,K,E,ie,P,hg,B,A,xmu,C];rcases nu with A|A;linarith only[hk,F,D,B,K,E,ie,Q,O,hg,A,xmu,lmu,J];linarith only[D,hk,F,N,B,K,E,ie,P,hg,A,xmu,lmu,J];linarith only[U,hk,E,rv,ie,I,N,D,C,S,B,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,F,D,A,Q,E,ie,S,O,y,hX,xmu,lmu,I];linarith only[D,hk,N,A,ie,E,S,P,y,rv,xmu,lmu,U,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,s,uv,l,uk,ur,ue,yn,ya,ay,N,rb⟩,x,_,W,_,Q,S,V,j,O,n,f,_,U,_,_,_,t,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,I0⟩|⟨I,I0⟩|⟨I,I0⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,C,P,C0⟩|⟨A,C,P⟩|⟨A,C,P⟩|⟨A,C⟩|⟨A,C,P,C0⟩|⟨A,C,P⟩|⟨A,C,P,_⟩|⟨A,C⟩
   ·linarith only[hw,high.eq,f,t,U,Q,V,A,hg]
   ·linarith only[Q,high.eq,f,hw,t,A,U,V,hg]
   ·rcases h.vCases with B|⟨B,D0,L0,P0,V0,W0⟩;obtain F|F:=step53 r 15;linarith only[V,high.eq,U,t,Q,hg,F,f,A];linarith only[U,V,l,N,F,I,ie,f,hw,C,O,P,high.eq,A];linarith only[P0,high.eq,D0,hg,hw,A]
   ·obtain B|B:=h.byR74 7;rcases h.vCases with F|⟨F,R,m,o,B0,M0⟩;obtain E|E:=h.byR74 6;linarith only[E,high.eq,V,Q,t,f,hg,A,U,j];obtain D|D:=step53 k 8;rcases h.uCases with J|⟨J,Q0,E0,R0,S0⟩;linarith only[D,Q,E,V,I,U,N,ie,J,W,O,C,A];linarith only[Q,high.eq,hg,E0,B,j,A,V,f,U];obtain J|J:=step53 r 14;linarith only[high.eq,D,t,J,hg,A];rcases h.uCases with K|⟨K,F0,G0,N0,X0⟩;linarith only[S,B,K,J,I,U,F,V,N,W,O,C,A];linarith only[B,A,D,G0,hg,high.eq,j];linarith only[B,high.eq,R,j,A,hg,o];linarith only[ie,I,j,S,V,U,B,N,uv,W,O,C,A]
   ·obtain B|B:=h.byR74 6;rcases h.vCases with F|⟨F,R,m,o,B0,M0⟩;obtain E|E:=h.byR74 5;linarith only[high.eq,E,Q,t,V,j,f,hg,U,A];obtain D|D:=step53 r 12;linarith only[E,high.eq,Q,t,hg,D,U,V,ie,A];rcases h.uCases with J|⟨J,Q0,E0,R0,S0⟩;obtain K|K:=step53 k 9;obtain d|d:=step53 i 0;linarith only[d,Q,V,K,D,U,A];rcases h.ueM high with ⟨g,T0⟩|g|⟨g,T0,Y0,B1⟩|⟨g,T0,Y0,B1⟩;obtain H0|H0:=h.byT74 0;linarith only[H0,J,g];obtain U0|U0:=step53 k 8;linarith only[V,f,D,Q,U0,U,A];linarith only[d,D,I,f,ie,J,N,C,P,C0,U0,A];linarith only[f,d,J,N,D,I,ie,high.eq,C,P,C0,g,A];linarith only[U,j,Q,T0,hg,A,high.eq,f,B,V];linarith only[B,j,A,V,Y0,U,high.eq,hg,Q];linarith only[B,la,l,D,U,x,F,K,S,high.eq,C,P,C0,A];linarith only[j,V,A,E0,U,Q,hg,B,high.eq,f];linarith only[high.eq,B,R,j,o,hg,A];rcases h.vCases with F|⟨F,R,m,o,B0,M0⟩;rcases h.uCases with E|⟨E,Z0,C1,D1,E1⟩;linarith only[N,n,B,I,S,F,U,E,C,P,C0,V,A];linarith only[V,B,high.eq,C1,x,U,hg,ie,um,C,P,C0,F,A];linarith only[l,ie,high.eq,N,S,I,A,F,C,P,C0,R,B]
   ·obtain B|B:=step53 r 12;rcases h.vCases with F|⟨F,R,m,o,B0,M0⟩;obtain E|E:=step53 r 10;linarith only[E,f,t,high.eq,V,U,hg,Q,A];obtain D|D:=h.byR74 5;rcases h.uCases with J|⟨J,Q0,E0,R0,S0⟩;obtain K|K:=step53 k 9;linarith only[f,E,Q,U,V,K,A];obtain d|d:=step53 i 0;linarith only[D,high.eq,la,j,U,Q,t,d,hg,A];linarith only[high.eq,ie,E,l,I,f,K,d,N,W,C,P,A];linarith only[j,high.eq,f,V,U,Q,E0,hg,D,A];rcases h.uCases with J|⟨J,Q0,E0,R0,S0⟩;rcases h.ueM high with ⟨K,F0⟩|K|⟨K,F0,G0,N0⟩|⟨K,F0,G0,N0⟩;obtain d|d:=h.byT74 0;linarith only[d,J,K];obtain g|g:=step53 k 10;linarith only[U,D,ie,Q,g,V,B,A];linarith only[F,N,n,D,I,J,g,S,W,C,P,A];linarith only[D,high.eq,J,n,S,I,F,N,W,C,P,K,A];linarith only[Q,high.eq,V,F0,D,B,U,ie,hg,A];linarith only[V,high.eq,A,D,U,G0,Q,hg,B];linarith only[B,high.eq,V,E0,Q,U,D,hg,ie,A];linarith only[B,R,high.eq,hg,o,A];rcases h.vCases with F|⟨F,R,m,o,B0,M0⟩;linarith only[ie,B,S,I,U,l,F,N,high.eq,W,C,P,V,A];linarith only[ie,B,S,uv,I,F,N,high.eq,W,C,P,R,A]
   ·rcases h.vCases with B|⟨B,D0,L0,P0,V0,W0⟩;rcases h.ubv high with ⟨F,R⟩|⟨F,R,m,o⟩|⟨F,R,m,o⟩|⟨F,R,m,o,B0⟩|⟨F,R,m,o,B0⟩;rcases h.cash67 with E|⟨E,Z0⟩;clear * - F E;omega;obtain D|D:=h.byT74 0;obtain J|J:=step53 k 13;obtain K|K:=step53 e 0;linarith only[Q,J,ie,high.eq,I,K,lm,A];linarith only[high.eq,F,N,lm,l,I,uv,D,K,C,O,P,J,A];linarith only[high.eq,l,n,x,A,F,S,D,J,C,O,P,N,B];obtain J|J:=h.byR74 5;obtain K|K:=step53 r 10;linarith only[ie,K,hg,Q,lm,t,f];linarith only[high.eq,N,K,lm,I,B,S,l,J,C,O,P,A];rcases h.uCases with K|⟨K,F0,G0,N0,X0⟩;obtain d|d:=step53 k 13;linarith only[d,high.w5,K,high.eq,I,ie,J,N,C,O,P,lm,A];linarith only[N,J,S,I,K,B,n,C,O,P,d,A];obtain d|d:=step53 T 18;obtain g|g:=step53 k 13;linarith only[J,high.eq,ie,g,lm,I,uv,K,C,O,P,N,A];linarith only[high.eq,l,n,g,x,uv,A,S,C,O,P,K,N];obtain g|g:=step53 k 13;linarith only[K,uv,J,lm,I,ie,N,high.eq,C,O,P,g,A];linarith only[N,B,n,l,x,K,A,high.eq,C,O,P,g,S];obtain E|E:=h.byR74 5;obtain D|D:=step53 r 10;linarith only[Q,R,f,D,t,high.eq,hg,lm];linarith only[high.eq,E,B,D,I,N,m,S,F,s,C,O,P,A];linarith only[high.eq,R,B,E,I,N,n,S,F,s,C,O,P,A];obtain E|E:=step53 k 13;linarith only[E,j,B,lm,I,high.eq,R,A];linarith only[E,N,high.eq,t,x,B,m,F,s,C,O,P,S,A];obtain E|E:=ubS (ubj a) (by decide) 0;linarith only[Q,lm,ay,ie,high.eq,R,E];obtain D|D:=step53 k 13;linarith only[E,lm,N,B,ie,high.eq,I,ya,F,s,C,O,P,D,A];linarith only[D,hg,B,A,S,x,n,R,F,s,C,O,P,high.eq];obtain E|E:=ubS (ubj a) (by decide) 0;linarith only[Q,high.eq,ay,lm,ie,R,E];obtain D|D:=step53 k 13;linarith only[high.eq,N,B,ie,lm,I,E,D,F,s,C,O,P,ya,A];linarith only[D,hg,ie,R,high.eq,x,B,F,s,C,O,P,S,A];linarith only[B,S,high.eq,I,ie,N,high.w2,uv,C,O,P,D0,A]
   ·rcases se I A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with B|⟨B,D0,L0,P0,V0,W0⟩;rcases h.ubv high with ⟨F,R⟩|⟨F,R,m,o⟩|⟨F,R,m,o⟩|⟨F,R,m,o,B0⟩|⟨F,R,m,o,B0⟩;rcases h.cash67 with E|⟨E,Z0⟩;clear * - E F;omega;obtain D|D:=h.byT74 0;obtain J|J:=step53 k 17;obtain K|K:=step53 e 0;linarith only[Q,J,high.eq,I,ie,K,lm,A];linarith only[high.eq,N,J,lm,I,K,l,F,D,W,O,C,uv,A];linarith only[B,eq7,high.eq,x,F,S,l,D,J,W,O,C,n,N];obtain J|J:=h.byR74 5;obtain K|K:=step53 r 10;linarith only[ie,Q,t,hg,f,lm,K];linarith only[high.eq,B,K,J,lm,I,S,l,N,W,O,C,A];rcases h.uCases with K|⟨K,F0,G0,N0,X0⟩;obtain d|d:=step53 k 17;linarith only[K,d,ie,high.eq,I,J,B,N,W,O,C,lm,A];linarith only[d,eq7,J,I,n,S,K,W,O,C,B,N];obtain d|d:=step53 k 17;obtain g|g:=ubS (ubj a) (by decide) 1;linarith only[ie,d,ay,J,high.eq,I,Q,lm,g,A];obtain H0|H0:=step53 r 12;linarith only[J,ya,ie,lm,Q,hg,g,H0];linarith only[ie,H0,d,high.w5,N,I,B,um,W,O,C,A];linarith only[d,n,eq7,high.eq,x,uv,S,K,W,O,C,l,N];obtain E|E:=h.byR74 5;obtain D|D:=step53 r 10;linarith only[Q,f,D,lm,R,hg,high.eq,t];linarith only[B,m,high.eq,D,N,I,S,F,s,W,O,C,E,A];linarith only[B,n,high.eq,E,I,N,S,F,s,W,O,C,R,A];obtain E|E:=step53 k 17;linarith only[E,B,I,j,R,lm,high.eq,A];linarith only[E,hg,m,j,S,x,B,F,s,W,O,C,high.eq,eq7];obtain E|E:=ubS (ubj a) (by decide) 0;linarith only[Q,R,high.eq,ay,ie,lm,E];obtain D|D:=step53 k 17;obtain J|J:=h.byR74 5;linarith only[Q,E,hg,j,lm,ya,J,f];linarith only[lm,ie,J,high.eq,D,I,high.w5,F,s,W,O,C,N,A];linarith only[D,n,eq7,S,x,B,hg,F,s,W,O,C,high.eq,R];obtain E|E:=ubS (ubj a) (by decide) 0;linarith only[Q,ie,R,ay,high.eq,lm,E];obtain D|D:=step53 k 17;obtain J|J:=h.byR74 5;linarith only[ya,j,f,Q,lm,E,J,hg];linarith only[high.eq,high.w5,lm,D,I,N,J,F,s,W,O,C,ie,A];linarith only[D,eq7,hg,high.eq,x,B,R,F,s,W,O,C,ie,S];linarith only[B,S,high.eq,I,ie,N,high.w2,uv,W,O,C,D0,A]
    ·linarith only[ge8,S,j,ie,I,N,high.w2,uv,W,O,C,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[l,high.eq,n,I0,high.w2,U,ie,V,un,W,O,y,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with B|⟨B,D0,L0⟩|B;linarith only[l,I0,f,B,high.eq,U,ie,V,un,W,O,y,I];linarith only[ie,l,n,high.eq,high.w2,U,N,V,un,D0,L0,y,I];linarith only[I,S,j,ie,high.w5,B,N,high.w2,W,O,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[l,high.eq,n,high.w2,I0,U,ie,V,un,W,O,y,N]
