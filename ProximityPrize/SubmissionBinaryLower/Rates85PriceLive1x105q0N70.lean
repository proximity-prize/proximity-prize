import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsEarlyPsi72
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uB7z:MixRules62 .psi 16 ⟨4158180365,3708783597,-3483441227,910822056,1967393006,-1552339566,-753687323,0,205291602,721773751,52364543,415283167,-993347641,10,119172177,0,57406570⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,g,um,U,uv,m,s,j,ue,yn,ya,ay,cm,rb⟩,E,F,I,J,S,V,x,_,_,K,n,W,_,f,Q,d,A0,o,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,A,D0,t⟩|⟨B,A⟩|⟨B,A⟩|⟨B,A⟩|⟨B,A⟩;linarith only[E,K,V,J,F,f,W,s,j,ezr,erz,kwz,A,t];rcases h.zero67 with C|C|C|⟨C,l⟩|C|C|C;rcases h.fix with D|⟨D,N,P⟩;clear * - C D;omega;linarith only[E,I,K,V,S,Q,A0,J,F,f,j,erz,B,A,P];linarith only[E,I,V,n,J,F,d,W,o,g,ez,ezr,B,A,C];rcases h.uCases with D|⟨D,N,P,O,E0⟩;linarith only[E,I,K,V,J,F,d,W,ezr,erz,hz.hw,B,A,C,D];linarith only[E,I,K,V,S,J,F,f,ezr,erz,B,A,D,N];linarith only[E,I,K,Q,J,F,d,W,j,ezr,erz,hz.hw,B,A,l];rcases h.ucJ with ⟨D,N⟩|⟨D,N⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩;linarith only[E,I,K,J,F,f,g,ezr,erz,az,hz.hw,B,A,C,N];linarith only[E,I,K,V,J,F,d,W,g,uv,ezr,B,A,C,N];linarith only[E,I,K,V,S,Q,J,F,U,erz,B,A,C,D,O];linarith only[E,I,K,V,S,Q,J,F,U,erz,B,A,C,D,O];linarith only[E,I,K,S,Q,A0,J,F,U,erz,B,A,D,P,O];linarith only[E,I,K,V,S,Q,J,F,U,erz,B,A,C,D,O];linarith only[E,I,K,V,S,Q,J,F,U,erz,B,A,C,D,O];linarith only[E,I,K,S,Q,J,F,d,W,j,ezr,erz,B,A,C];linarith only[E,I,K,Q,J,F,d,W,j,ezr,erz,hz.hw,B,A,C];rcases h.noGPay with C|⟨C,l⟩|C;rcases h.ucJ with ⟨D,N⟩|⟨D,N⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩;linarith only[E,I,K,Q,J,F,f,m,ezr,erz,hz.hw,B,A,C,N];linarith only[E,I,K,S,x,F,d,f,U,ez,B,A,C,D,N];linarith only[E,I,K,S,Q,J,F,d,U,erz,B,A,C,D,O];linarith only[E,I,K,Q,J,F,d,W,U,ezr,erz,B,A,C,O];linarith only[E,I,K,S,Q,J,F,U,erz,B,A,C,D,P,O];linarith only[E,I,n,J,F,d,W,g,ez,ezr,erz,B,A,C,O];linarith only[E,I,K,n,J,F,d,W,g,ezr,erz,B,A,C,O];linarith only[E,I,K,S,Q,J,F,f,o,m,ezr,erz,B,A,l];linarith only[E,I,K,J,F,W,U,m,ez,ezr,erz,hz.hw,B,A,C];linarith only[E,I,K,S,J,F,o,U,rb,ez,ezr,erz,az,B,A];linarith only[E,I,V,J,x,F,f,U,s,ez,kz,kwz,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,n,t,O,P,V,o,x,ue,yn,ya,ay,D,rb⟩,_,E,I,d,j,F,Q,J,_,_,K,f,U,N,_,_,l,m,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,S⟩|⟨A,C,S⟩|⟨A,C⟩;rcases hf with B|B;linarith only[I,J,F,K,d,Q,E,N,f,n,o,D,hg,C,B];linarith only[I,J,F,j,l,U,Q,E,N,f,V,D,hg,A,C,B];rcases h.far1 hg more A with B|B;rcases hf with W|W;linarith only[I,J,F,K,U,Q,E,N,O,P,D,hg,A,C,W];linarith only[I,J,F,j,l,U,Q,E,N,f,V,D,hg,A,C,W];linarith only[I,J,F,K,U,Q,E,N,O,P,D,gr,A,C,B];rcases id hp with B|⟨B,g⟩|B;clear * - A B;omega;linarith only[F,K,U,Q,E,N,O,P,D,ie,gr,her,A,S,g];linarith only[I,J,F,K,d,E,N,O,P,D,gr,her,hw,S,B];linarith only[I,J,F,K,d,E,m,O,P,V,D,gr,her,hw,A,S];linarith only[I,J,F,K,d,E,m,O,P,V,D,gr,her,hw,A,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,U,um,g,W,V,s,ur,j,yn,ya,ay,l,rb⟩,O,C,_,B0,f,D,E,K,_,x,_,I,N,F,_,_,d,_,C0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn2 P
   simp only[ubq,psiSpec] at eqn2
   specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Q,J⟩|⟨Q,J,m,S⟩|⟨Q,J,m,S⟩|⟨Q,J,m⟩;obtain B|B:=nu2;rcases nu with A|A;linarith only[O,K,D,f,d,N,E,C,F,I,V,hg,hs,lmu2,Q,J,B,A];linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,hL,Q,J,A];rcases nu with A|A;linarith only[O,K,D,f,d,N,E,C,F,I,V,hg,hs,lmu2,Q,J,B,A];linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,hL,Q,J,A];rcases nu with B|B;linarith only[O,K,D,f,d,N,E,C,F,I,V,hg,hs,Q,J,S,B];linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,Q,J,S,B];obtain B|B:=nu2;linarith only[O,D,d,C0,B0,E,C,F,I,re,V,hs,rv,lmu2,P,S,B];rcases eqn2 with ⟨A,n⟩|⟨A,n,o,t⟩|⟨A,n,o,t⟩|⟨A,n,o⟩;linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,J,S,B,A];linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,J,S,B,A];linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,J,S,B,A];linarith only[O,x,D,E,C,F,I,g,s,j,hs,rv,P,S,A];linarith only[O,x,D,E,C,F,I,g,s,j,hs,rv,P,Q,m]
  ·have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain B|B:=nu2;rcases nu with A|A;linarith only[K,D,f,d,N,E,C,F,I,V,l,hs,hL,lmu,P,y,A];linarith only[K,D,N,E,C,F,I,U,V,j,l,hs,rv,lmu2,P,y,B,A];rcases nu with A|A;linarith only[K,D,f,d,N,E,C,F,g,V,l,hs,lmu2,lmu,P,y,B,A];linarith only[K,D,N,E,C,F,I,g,j,l,hs,rv,lmu,P,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,W,uv,t,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,E,K,U,o,I,j,Q,_,E0,H0,m,f,V,_,_,s,L0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,x⟩|⟨C,x⟩|⟨C,x⟩
  ·have extra:=mainY C
   simp only[Main,ubq,psiSpec] at extra
   specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,O,g,M0⟩|⟨D,O,g⟩|⟨D,O,g⟩|⟨D,O⟩|⟨D,O,g,M0⟩|⟨D,O,g⟩|⟨D,O,g,_⟩|⟨D,O⟩
   ·linarith only[o,H0,s,f,j,hg,hw,high.eq,D]
   ·linarith only[o,H0,s,f,j,hg,hw,high.eq,D]
   ·linarith only[J,o,f,j,E,V,m,W,t,hg,la,hw,high.eq,D,O,g]
   ·obtain B|B:=step53 r 14;linarith only[J,K,o,s,f,j,E,V,m,t,hg,la,high.eq,D,O,B];rcases h.uCases with A|⟨A,F,S,N,B0⟩;rcases h.vCases with P|⟨P,I0,N0,R0,S0,W0⟩;linarith only[J,K,Q,I,f,j,E,V,m,C,D,O,B,A,P];linarith only[J,K,Q,I,f,j,E,V,m,hg,high.eq,D,O,A,P,I0];linarith only[J,K,Q,I,o,f,j,E,V,um,hg,high.eq,D,O,F,S]
   ·linarith only[J,I,o,f,j,E,V,m,W,t,hg,la,high.eq,D,O,M0]
   ·obtain B|B:=h.byR74 5;obtain A|A:=step53 i 0;linarith only[Q,o,s,f,hg,la,high.eq,D,B,A];obtain P|P:=step53 r 10;linarith only[o,H0,s,f,j,hg,high.eq,D,P];rcases h.uCases with l|⟨l,J0,K0,O0,X0⟩;obtain n|n:=step53 k 9;linarith only[o,H0,f,j,D,P,n];linarith only[J,K,Q,H0,U,E,V,m,C,D,g,A,P,l,n];linarith only[Q,o,H0,f,j,hg,high.eq,D,B,K0];rcases h.vCases with A|⟨A,F,S,N,B0,T0⟩;rcases h.uCases with P|⟨P,I0,N0,R0,S0⟩;rcases h.ueM high with ⟨l,J0⟩|l|⟨l,J0,K0,O0⟩|⟨l,J0,K0,O0⟩;linarith only[J,K,E0,I,f,j,E,V,C,D,g,B,A,P,l];linarith only[J,K,E0,I,U,E,V,m,high.eq,C,D,g,B,A,P,l];obtain n|n:=ubS (ubj a) (by decide) 0;linarith only[ay,J0,n];obtain F0|F0:=step53 r 12;linarith only[o,f,j,hg,ie,high.eq,D,B,J0,F0];linarith only[J,K,Q,I,f,j,E,V,m,C,D,g,A,P,F0];linarith only[J,K,I,f,j,E,V,m,high.eq,C,D,g,B,A,P,K0];linarith only[J,K,Q,I,o,f,j,E,V,um,hg,high.eq,D,g,I0,N0];linarith only[J,K,I,U,E,V,m,ie,high.eq,C,D,g,B,A,F,T0]
   ·rcases h.vCases with B|⟨B,d,D0,A0,G0,C0⟩;rcases h.ubv high with ⟨A,F⟩|⟨A,F,S,N⟩|⟨A,F,S,N⟩|⟨A,F,S,N,B0⟩|⟨A,F,S,N,B0⟩;rcases h.cash67 with P|⟨P,I0⟩;clear * - A P;omega;linarith only[J,E0,I,U,E,t,lm,high.eq,high.w2,C,D,O,g,B,A,I0];obtain P|P:=h.byR74 4;linarith only[Q,o,H0,s,hg,lm,P];obtain l|l:=step53 r 10;linarith only[s,hg,high.eq,F,P,l];obtain n|n:=step53 k 13;linarith only[J,U,E,V,W,high.eq,C,D,O,g,B,A,F,S,l,n];obtain F0|F0:=step53 p 34;linarith only[J,Q,U,E,W,high.eq,C,D,O,g,B,A,S,N,n,F0];linarith only[J,Q,I,U,E,W,C,D,O,g,B,A,l,n,F0];obtain P|P:=step53 k 13;linarith only[Q,lm,high.eq,C,D,B,F,P];obtain l|l:=step53 p 34;obtain n|n:=step53 a 0;linarith only[Q,high.eq,C,D,B,S,N,P,l,n];linarith only[J,Q,I,U,E,W,high.eq,C,D,O,g,B,A,N,P,n];linarith only[J,Q,I,s,U,E,W,hg,high.eq,D,O,g,B,A,P,l];linarith only[J,E0,U,E,W,ie,lm,high.eq,C,D,O,g,B,A,F,N];linarith only[J,E0,U,E,W,ie,lm,high.eq,C,D,O,g,B,A,F,N];rcases h.ubv high with ⟨A,F⟩|⟨A,F,S,N⟩|⟨A,F,S,N⟩|⟨A,F,S,N,B0⟩|⟨A,F,S,N,B0⟩;clear * - G0 A;omega;linarith only[J,Q,I,U,E,m,high.eq,high.w2,C,D,O,g,B,d,C0,N];linarith only[Q,I,high.w2,B,d,S];linarith only[ie,high.w2,B,d,F];linarith only[ie,high.w2,B,d,F]
   ·rcases se C D with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with B|⟨B,d,D0,A0,G0,C0⟩;rcases h.ubv high with ⟨A,F⟩|⟨A,F,S,N⟩|⟨A,F,S,N⟩|⟨A,F,S,N,B0⟩|⟨A,F,S,N,B0⟩;linarith only[J,K,U,E,V,L0,t,ie,lm,high.eq,high.w2,C,D,y7,B,F];linarith only[J,K,s,U,E,W,lm,high.eq,high.w2,C,D,y7,B,A,S,N];linarith only[J,K,Q,I,s,U,E,W,lm,high.eq,C,D,y7,B,A,N];linarith only[J,K,E0,U,E,W,ie,lm,high.eq,C,D,y7,B,A,F,N];linarith only[J,K,E0,U,E,W,ie,lm,high.eq,C,D,y7,B,A,F,N];rcases h.ubv high with ⟨A,F⟩|⟨A,F,S,N⟩|⟨A,F,S,N⟩|⟨A,F,S,N,B0⟩|⟨A,F,S,N,B0⟩;clear * - G0 A;omega;linarith only[J,K,Q,I,U,E,m,high.eq,high.w2,C,D,y7,B,d,C0,N];linarith only[Q,I,high.w2,B,d,S];linarith only[ie,high.w2,B,d,F];linarith only[ie,high.w2,B,d,F]
    ·rcases h.ubv high with ⟨B,d⟩|⟨B,d,D0,A0⟩|⟨B,d,D0,A0⟩|⟨B,d,D0,A0,G0⟩|⟨B,d,D0,A0,G0⟩;linarith only[J,K,Q,U,E,L0,uv,t,ie,lm,high.eq,high.w2,C,O,ge8,d];linarith only[J,K,I,U,E,W,t,lm,high.eq,high.w2,C,O,ge8,B,D0,A0];linarith only[J,K,Q,I,U,E,m,W,uv,high.eq,high.w2,high.w5,C,O,ge8,A0];linarith only[J,K,E0,I,U,E,W,ie,lm,high.eq,C,O,ge8,B,d,A0];linarith only[J,K,E0,I,U,E,W,ie,lm,high.eq,C,O,ge8,B,d,A0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with B|⟨B,d,D0,A0,G0,C0⟩;rcases hb2 C with A|⟨A,F⟩|A;linarith only[K,I,o,s,f,j,E,V,W,t,la,high.eq,C,x,y,A];linarith only[I,o,s,f,j,E,V,W,t,la,high.eq,C,x,y,A,F];linarith only[K,Q,I,s,U,E,V,W,t,lm,high.eq,C,x,y,B,A];linarith only[K,Q,I,f,j,E,V,m,high.eq,high.w2,C,x,y,B,d,C0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with B|⟨B,d,D0,A0,G0,C0⟩;rcases hb3 C with A|⟨A,F,S⟩|A;linarith only[K,I,o,s,f,j,E,V,W,t,la,high.eq,C,x,y,A];linarith only[I,s,f,E,V,W,t,lm,la,high.eq,high.w2,C,x,y,B,F];linarith only[K,I,s,U,E,V,L0,W,t,lm,high.eq,C,x,y,B,A];rcases hb3 C with A|⟨A,F,S⟩|A;linarith only[K,Q,I,f,j,E,V,m,high.eq,C,x,y,B,d,C0,A];linarith only[Q,I,U,E,V,m,high.eq,high.w2,C,x,y,B,d,C0,A,F];linarith only[K,Q,I,U,E,m,L0,high.eq,high.w2,C,x,y,B,d,C0,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[K,Q,I,f,E,V,m,W,t,cm,lm,la,high.eq,high.w2,x,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsEarlyPsi72
