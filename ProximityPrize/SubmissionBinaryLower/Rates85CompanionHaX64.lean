import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsJoinPayP64x72
section

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCRf:Rules53 .p 64 ⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨o,S,um,F,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,I,W,E,U,f,O,A0,g,F0,l,P,_,_,m,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,J⟩|⟨A,B,C,J,s⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·rcases h.ucJ with ⟨N,K⟩|⟨N,K⟩|⟨N,K,Q,d⟩|⟨N,K,Q,d⟩|⟨N,K,Q,d⟩|⟨N,K,Q,d⟩|⟨N,K,Q,d⟩
   ·linarith only[D,E,O,I,o,S,ez,ezr,erz,A,B,C,J,N]
   ·obtain V|V:=step53 r 0
    ·obtain R|R:=step53 k (-1);linarith only[D,F0,U,m,O,I,P,F,ez,A,B,C,J,R];linarith only[D,f,E,I,P,o,S,ezr,A,B,C,J,V,R]
    ·rcases h.vCases with R|⟨R,t,C0,D0,E0,x⟩
     ·obtain n|n:=ubS (ubj a) (by decide) 0;linarith only[D,E,I,P,F,ay,ez,erz,A,B,C,J,K,V,R,n];obtain j|j:=step53 e 0;linarith only[D,l,E,O,I,P,F,A,B,C,J,V,R,j];linarith only[D,U,E,I,P,F,ez,erz,A,B,C,J,V,j]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv R
      linarith only[D,f,E,I,P,A,B,C,J,K,R,t,x,ve,vr]
   ·linarith only[D,E,O,I,P,F,ez,ezr,erz,A,B,C,J,K,Q]
   ·linarith only[D,E,O,I,P,F,ez,ezr,erz,A,B,C,J,K,Q]
   ·linarith only[D,E,O,I,P,F,ez,ezr,erz,A,B,C,J,K,Q]
   ·linarith only[D,E,O,I,P,F,ez,ezr,erz,A,B,C,J,K,Q]
   ·linarith only[D,E,O,I,P,F,ez,ezr,erz,A,B,C,J,K,Q]
  ·linarith only[D,U,E,O,S,F,ez,ezr,erz,A,B,C,J,s]
  ·linarith only[D,W,g,U,l,m,E,I,S,F,ez,erz,A,B]
  ·linarith only[D,W,g,U,l,m,E,S,F,ez,erz,A,B,C]
  ·linarith only[D,W,g,U,l,m,E,I,S,F,ez,erz,A,B]
  ·linarith only[D,W,A0,f,E,O,I,S,F,ez,kwz,A,B,C]
  ·linarith only[D,W,g,A0,f,E,O,S,F,ez,kwz,A,B,C]
  ·obtain N|N:=h.byR74 15;linarith only[U,ez,kwz,A,N];linarith only[D,W,g,f,E,O,I,S,F,ez,kz,A,B,N]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,D,g,E,P,U,j,l,m,n,o,s,F,t⟩,_,I,Q,J,V,R,O,_,K,_,S,_,_,_,_,_,W,_,_,d⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,N⟩|⟨B,A,N⟩|⟨B,A⟩;rcases hf with C|C;linarith only[Q,K,S,d,J,O,I,D,E,P,F,hg,ie,A,C];linarith only[Q,K,V,S,W,J,O,I,D,E,F,hg,ie,B,A,C];linarith only[Q,K,R,J,O,I,D,E,P,F,ie,gr,her,A,N];rcases hf with C|C;linarith only[K,S,J,O,I,D,E,P,F,hg,ie,B,A,N,C];linarith only[K,R,J,O,I,D,E,U,F,hg,ie,ef,B,A,N,C];linarith only[Q,K,R,J,I,D,E,P,F,ie,gr,her,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,D,f,E,g,j,l,m,n,o,s,t,U,x⟩,N,F,_,I,R,_,J,_,_,W,O,_,_,_,d,_,S,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,K,Q⟩|⟨B,C,K,Q⟩|⟨B,C,K⟩;rcases nu with A|A;linarith only[N,R,O,S,I,J,F,D,E,hg,ie,hk,hL,hX,B,C,A];linarith only[N,O,I,J,F,D,E,hg,ie,hk,hs,hL,hX,B,C,A];rcases nu with A|A;linarith only[N,R,O,S,I,J,F,D,E,hg,ie,hk,B,C,K,Q,A];linarith only[N,O,I,J,F,D,E,hg,ie,hk,hs,B,C,K,Q,A];rcases nu with A|A;linarith only[N,R,O,S,I,J,F,D,E,hg,ie,hk,B,C,K,Q,A];linarith only[N,O,I,J,F,D,E,hg,ie,hk,hs,B,C,K,Q,A];linarith only[N,W,R,I,J,F,D,E,ie,hs,rv,P,B,C,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[R,O,S,I,J,F,D,E,U,ie,hk,hL,hX,xmu,P,y,A];linarith only[d,I,J,F,V,D,E,U,ie,hs,rv,lmu,xmu,P,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,U,um,F,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,O,D,P,E,N,x,d,B0,Q,g,j,t,K0,_,_,_,C0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,l⟩|⟨B,l⟩|⟨B,l⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,C,V,F0⟩|⟨A,C,V⟩|⟨A,C,V⟩|⟨A,C⟩|⟨A,C,V,F0⟩|⟨A,C,V⟩|⟨A,C,V,_⟩|⟨A,C⟩
   ·linarith only[N,j,C0,K0,d,hg,hw,high.eq,A]
   ·linarith only[N,j,C0,K0,d,hg,hw,high.eq,A]
   ·linarith only[O,Q,B0,N,d,D,U,F,hg,ie,la,hw,high.eq,A,C,V]
   ·linarith only[O,P,Q,g,N,E,d,D,U,F,hg,ie,la,high.eq,A,C]
   ·obtain I|I:=h.byR74 25;linarith only[O,B0,N,E,D,U,F,hg,ie,la,high.eq,A,C,V,F0,I];linarith only[O,g,x,E,d,D,U,F,ie,B,A,C,V,F0,I]
   ·obtain I|I:=h.byR74 22;linarith only[O,P,N,E,d,D,U,F,hg,ie,la,high.eq,A,C,V,I];linarith only[O,P,g,x,E,d,D,U,F,ie,B,A,C,V,I]
   ·linarith only[O,Q,j,E,D,U,F,uv,ie,high.w2,high.w5,B,A,C,V]
   ·rcases se B A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨I,J⟩|⟨I,J,m,G0⟩|⟨I,J,m,G0⟩|⟨I,J,m,G0,M0⟩|⟨I,J,m,G0,M0⟩;linarith only[O,P,Q,j,K0,E,D,uv,ie,high.w2,high.w5,B,A,C,I];rcases h.vCases with K|⟨K,n,H0,I0,J0,A0⟩;obtain R|R:=h.byR74 20;linarith only[B0,N,j,C0,hg,lm,R];obtain W|W:=step53 r 42;linarith only[C0,hg,high.eq,J,R,W];obtain S|S:=h.byR74 21;linarith only[O,P,Q,E,D,t,F,high.eq,B,A,C,J,m,K,W,S];linarith only[O,P,Q,g,x,E,D,t,F,high.eq,B,A,C,J,K,S];linarith only[O,P,Q,j,E,D,t,ie,high.eq,high.w2,B,A,C,K,n,A0];rcases h.vCases with K|⟨K,n,H0,I0,J0,A0⟩;obtain R|R:=step53 b 0;linarith only[O,P,Q,x,C0,D,t,F,lm,high.eq,B,A,C,J,K,R];linarith only[B0,E,J,K,R];linarith only[B0,x,high.w2,m,K,n];rcases h.vCases with K|⟨K,n,H0,I0,J0,A0⟩;obtain R|R:=ubS (ubj a) (by decide) 0;linarith only[N,ay,ie,lm,high.eq,J,R];obtain W|W:=step53 k 68;linarith only[N,j,ie,lm,high.eq,B,A,W];obtain S|S:=h.byR74 21;linarith only[hg,high.eq,eq7,J,W,S];obtain f|f:=step53 k 69;obtain o|o:=ubS (ubj a) (by decide) 1;linarith only[N,ay,ie,lm,high.eq,B,A,S,f,o];obtain s|s:=step53 r 44;linarith only[N,ya,hg,ie,lm,S,o,s];linarith only[O,P,Q,E,D,t,F,ie,high.w5,B,A,C,K,f,s];linarith only[O,P,Q,g,x,E,D,t,F,hg,high.eq,C,eq7,J,K,f];linarith only[ie,high.w2,J,K,n];rcases h.vCases with K|⟨K,n,H0,I0,J0,A0⟩;obtain R|R:=ubS (ubj a) (by decide) 0;linarith only[N,ay,ie,lm,high.eq,J,R];obtain W|W:=step53 k 68;linarith only[N,j,ie,lm,high.eq,B,A,W];obtain S|S:=h.byR74 21;linarith only[hg,high.eq,eq7,J,W,S];obtain f|f:=step53 k 69;obtain o|o:=ubS (ubj a) (by decide) 1;linarith only[N,ay,ie,lm,high.eq,B,A,S,f,o];obtain s|s:=step53 r 44;linarith only[N,ya,hg,ie,lm,S,o,s];linarith only[O,P,Q,E,D,t,F,ie,high.w5,B,A,C,K,f,s];linarith only[O,P,Q,g,x,E,D,t,F,hg,high.eq,C,eq7,J,K,f];linarith only[ie,high.w2,J,K,n]
    ·linarith only[O,P,Q,j,E,D,U,F,uv,ie,high.w2,high.w5,B,C,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,Q,g,N,E,d,D,U,F,ie,la,high.eq,high.w2,B,l,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with I|⟨I,J,m⟩|I;linarith only[P,Q,g,N,E,d,D,U,F,ie,la,high.eq,B,l,y,I];linarith only[g,N,E,d,D,U,F,ie,la,high.eq,B,l,y,I,J,m];linarith only[P,Q,j,E,D,U,F,uv,ie,high.w2,high.w5,B,l,y,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,Q,g,N,E,d,D,U,F,cm,ie,la,high.eq,high.w2,l,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end ProofsJoinPayP64x72



section ProofsJoinPayE64x72
section

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCRd:EvenRules53 64 ⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with A|A|A;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,A];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,A];linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,un,ut,ez,kwz,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,C,um,L,P,av,g,ur,j,yn,ya,ay,cm,rb⟩,E,_,_,I,Q,K,N,F,_,_,S,R,_,_,_,_,_,_,C0,D0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain O|O:=step53 k 2;rcases h.vCases with M|⟨M,l,U,V,m,n⟩;obtain J|J:=step53 k 0;obtain B|B:=ubV hb0 (by decide) (-1);linarith only[E,F,K,D0,I,N,C,L,hg,M,B];obtain A|A:=step53 b 0;linarith only[E,Q,C0,N,C,L,j,hg,J,B,A];obtain D|D:=ubV hb0 (by decide) 0;linarith only[E,F,I,N,f,C,L,hg,M,A,D];linarith only[Q,S,hw,J,D];obtain B|B:=h.byR74 0;obtain A|A:=ubV hb0 (by decide) 0;linarith only[E,F,K,I,C,L,hg,M,J,B,A];linarith only[Q,S,hw,O,A];obtain A|A:=step53 k 1;linarith only[E,F,K,Q,I,N,C,L,hg,B,A];obtain D|D:=h.byR74 1;linarith only[E,F,K,I,C,L,hg,hw,M,A,D];linarith only[E,F,K,Q,I,N,C,L,hg,O,D];obtain J|J:=ubV hb0 (by decide) 0;obtain B|B:=step53 w (-1);obtain A|A:=step53 k 1;obtain D|D:=ubV hb0 (by decide) (-1);linarith only[E,F,K,I,N,R,C,g,hg,M,D];linarith only[U,V,A,D];linarith only[E,F,K,I,R,C,hg,M,U,B,A];obtain A|A:=h.byR74 0;linarith only[F,V,J,B,A];linarith only[E,F,K,I,N,R,C,hg,O,M,A];linarith only[S,hw,O,M,J];obtain M|M:=h.byR74 0;obtain J|J:=ubV hb0 (by decide) 0;linarith only[E,F,K,I,C,L,P,hg,O,M,J];linarith only[E,F,K,I,C,L,P,hg,hw,M,J];obtain J|J:=step53 k 3;rcases h.vCases with B|⟨B,o,s,W,t,x⟩;linarith only[E,F,K,I,N,C,L,hg,hw,O,B];obtain A|A:=ubV hb0 (by decide) 0;linarith only[E,F,K,I,R,C,hg,O,B,W,A];linarith only[S,hw,J,B,A];obtain B|B:=h.byR74 1;obtain A|A:=ubV hb0 (by decide) 0;linarith only[E,F,K,I,C,L,P,hg,J,B,A];linarith only[E,F,K,I,C,L,P,hg,hw,B,A];obtain A|A:=step53 k 4;rcases h.vCases with D|⟨D,y,z,d,A0,B0⟩;linarith only[E,F,K,I,N,C,L,hg,hw,J,D];linarith only[E,F,K,I,R,C,hg,B,A,D,d];obtain D|D:=h.byR74 2;linarith only[E,F,K,I,C,L,P,hg,hw,A,D];linarith only[E,F,K,I,N,C,L,P,hg,hw,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,D,um,m,uv,av,uk,ur,ue,yn,n,j,z,rb⟩,R,_,_,K,Q,S,g,F,_,K0,W,M,L0,_,_,_,E0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with B|⟨B,s,M0,N0,O0,P0⟩
  ·obtain L|L:=ubV hb0 (by decide) 2
   ·obtain A|A:=h.byR74 25;linarith only[F,Q,E0,K,D,m,z,hg,la,high.eq,L,A];linarith only[F,S,K,g,D,m,z,hg,B,L,A]
   ·rcases h.bucket hg with A|⟨A,d⟩|⟨A,d⟩|⟨A,d⟩
    ·rcases h.ubv high.toHigh53 with ⟨f,U⟩|⟨f,U,o,t⟩|⟨f,U,o,t⟩|⟨f,U,o,t,H0⟩|⟨f,U,o,t,H0⟩
     ·linarith only[R,F,S,K,D,lm,high.eq,high.w5,B,L,A,f]
     ·obtain O|O:=h.byR74 20;linarith only[F,Q,W,E0,hg,lm,O];linarith only[R,E0,K,M,D,lm,high.eq,B,L,A,o,O]
     ·rcases h.ueM high.toHigh53 with ⟨O,A0⟩|O|⟨O,A0,F0,B0⟩|⟨O,A0,F0,B0⟩;clear * - f O;omega;obtain E|E:=step53 k 53;linarith only[F,lm,high.eq,B,L,A,U,E];linarith only[R,F,S,K,M,D,lm,high.eq,B,A,O,E];linarith only[R,S,K,M,D,high.eq,B,L,A,U,A0,F0];obtain E|E:=h.byR74 21;linarith only[F,hg,lm,B,U,A0,E];obtain N|N:=step53 p 152;obtain V|V:=ubS (ubj a) (by decide) 1;linarith only[j,high.eq,high.w5,B,L,A,U,B0,E,N,V];obtain P|P:=step53 k 53;linarith only[F,high.w5,B,L,A,U,E,P];obtain I|I:=h.byR74 22;linarith only[R,F,K,M,D,high.eq,high.w5,B,A,B0,N,P,I];obtain J|J:=ubS (ubj a) (by decide) 3;linarith only[R,S,K,M,D,j,high.eq,B,L,A,U,I,J];obtain C|C:=step53 b 0;obtain x|x:=step53 k 54;linarith only[R,M,D,n,high.eq,high.w5,B,L,A,U,J,C,x];linarith only[R,F,S,M,D,high.w5,B,L,A,C,x];linarith only[F,K,B,U,C];obtain V|V:=ubS (ubj a) (by decide) 1;linarith only[R,S,K,M,D,j,high.eq,B,L,A,U,E,V];obtain P|P:=step53 k 53;linarith only[F,high.w5,B,L,A,U,E,P];obtain I|I:=h.byR74 22;obtain J|J:=step53 p 156;obtain C|C:=step53 a 4;linarith only[F,high.eq,B,A,U,B0,E,P,J,C];linarith only[F,hg,high.eq,high.w5,B,U,I,C];obtain C|C:=step53 w 87;linarith only[R,F,S,K,M,D,hg,B,E,P,C];linarith only[F,high.w5,B,A,U,I,C];obtain J|J:=ubS (ubj a) (by decide) 3;linarith only[R,S,K,M,D,j,high.eq,B,L,A,U,I,J];obtain C|C:=step53 b 0;obtain x|x:=step53 k 54;linarith only[R,M,D,n,high.eq,high.w5,B,L,A,U,J,C,x];linarith only[R,F,S,M,D,high.w5,B,L,A,C,x];linarith only[F,K,B,U,C]
     ·obtain O|O:=ubS (ubj a) (by decide) 1;obtain E|E:=h.byR74 21;linarith only[Q,W,hg,ie,lm,high.eq,U,E];obtain N|N:=step53 k 53;linarith only[Q,j,ie,lm,high.eq,L,A,O,E,N];linarith only[R,S,K,M,D,j,lm,high.eq,B,A,O,E,N];obtain E|E:=h.byR74 21;linarith only[F,Q,W,n,hg,lm,O,E];obtain N|N:=step53 k 52;linarith only[Q,W,ie,high.w5,L,A,E,N];obtain V|V:=step53 a 4;obtain P|P:=step53 r 44;linarith only[Q,n,hg,ie,lm,O,E,P];linarith only[R,S,K,M,D,high.eq,B,L,A,U,V,P];obtain P|P:=step53 p 377;obtain I|I:=step53 b 0;linarith only[R,Q,M,D,ie,high.eq,high.w5,L,A,t,V,P,I];obtain J|J:=h.byR74 22;obtain C|C:=ubS (ubj a) (by decide) 2;linarith only[Q,K,j,ie,high.eq,A,t,E,N,P,I,C];linarith only[F,Q,W,n,hg,high.eq,high.w5,J,C];obtain C|C:=step53 k 53;linarith only[Q,W,ie,high.w5,L,A,J,C];linarith only[R,F,K,M,D,high.w5,B,L,A,I,C];obtain I|I:=step53 b 0;obtain J|J:=h.byR74 22;linarith only[R,M,D,hg,high.eq,high.w5,B,o,N,V,I,J];obtain C|C:=step53 w 88;linarith only[R,K0,S,M,D,hg,B,L,I,J,C];linarith only[R,S,M,D,high.w5,B,L,A,o,I,C];obtain J|J:=h.byR74 22;obtain C|C:=ubS (ubj a) (by decide) 2;linarith only[R,K,M,D,j,ie,high.eq,B,A,E,N,I,C];linarith only[F,Q,W,n,hg,high.eq,high.w5,J,C];obtain C|C:=step53 k 53;linarith only[Q,W,ie,high.w5,L,A,J,C];linarith only[R,F,K,M,D,high.w5,B,L,A,I,C]
     ·obtain O|O:=ubS (ubj a) (by decide) 1;obtain E|E:=h.byR74 21;linarith only[Q,W,hg,ie,lm,high.eq,U,E];obtain N|N:=step53 k 53;linarith only[Q,j,ie,lm,high.eq,L,A,O,E,N];linarith only[R,S,K,M,D,j,lm,high.eq,B,A,O,E,N];obtain E|E:=h.byR74 21;linarith only[F,Q,W,n,hg,lm,O,E];obtain N|N:=step53 k 52;linarith only[Q,W,ie,high.w5,L,A,E,N];obtain V|V:=step53 a 4;obtain P|P:=step53 r 44;linarith only[Q,n,hg,ie,lm,O,E,P];linarith only[R,S,K,M,D,high.eq,B,L,A,U,V,P];obtain P|P:=step53 p 377;obtain I|I:=step53 b 0;linarith only[R,Q,M,D,ie,high.eq,high.w5,L,A,t,V,P,I];obtain J|J:=h.byR74 22;obtain C|C:=ubS (ubj a) (by decide) 2;linarith only[Q,K,j,ie,high.eq,A,t,E,N,P,I,C];linarith only[F,Q,W,n,hg,high.eq,high.w5,J,C];obtain C|C:=step53 k 53;linarith only[Q,W,ie,high.w5,L,A,J,C];linarith only[R,F,K,M,D,high.w5,B,L,A,I,C];obtain I|I:=step53 b 0;obtain J|J:=h.byR74 22;linarith only[R,M,D,hg,high.eq,high.w5,B,o,N,V,I,J];obtain C|C:=step53 w 88;linarith only[R,K0,S,M,D,hg,B,L,I,J,C];linarith only[R,S,M,D,high.w5,B,L,A,o,I,C];obtain J|J:=h.byR74 22;obtain C|C:=ubS (ubj a) (by decide) 2;linarith only[R,K,M,D,j,ie,high.eq,B,A,E,N,I,C];linarith only[F,Q,W,n,hg,high.eq,high.w5,J,C];obtain C|C:=step53 k 53;linarith only[Q,W,ie,high.w5,L,A,J,C];linarith only[R,F,K,M,D,high.w5,B,L,A,I,C]
    ·linarith only[F,S,K,g,D,m,lm,la,high.eq,B,A,d]
    ·obtain f|f:=step53 w 256;obtain O|O:=h.byR74 63;linarith only[F,Q,W,E0,lm,A,O];obtain E|E:=ubV hb0 (by decide) 7;linarith only[F,S,Q,K,g,D,m,la,high.eq,A,d,E];linarith only[S,K,g,D,m,B,A,d,f,O,E];obtain O|O:=step53 k 128;rcases h.ueM high.toHigh53 with ⟨E,l⟩|E|⟨E,l,G0,I0⟩|⟨E,l,G0,I0⟩;linarith only[F,K,g,D,lm,high.eq,B,A,d,f,O,E];linarith only[Q,W,ie,lm,high.eq,A,f,E];linarith only[F,K,g,M,D,high.eq,B,A,d,f,l,G0];rcases h.ubv high.toHigh53 with ⟨N,y⟩|⟨N,y,C0,D0⟩|⟨N,y,C0,D0⟩|⟨N,y,C0,D0,J0⟩|⟨N,y,C0,D0,J0⟩;clear * - E N;omega;linarith only[F,K,g,M,D,high.eq,B,A,d,f,l,C0];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[j,l,V];obtain P|P:=step53 b 0;linarith only[F,Q,g,M,D,lm,A,d,f,O,l,P];linarith only[F,K,B,y,P];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[j,l,V];obtain P|P:=step53 r 128;linarith only[Q,W,ie,lm,A,l,P];obtain I|I:=step53 w 257;linarith only[Q,L0,g,ie,high.eq,A,O,y,P,I];obtain J|J:=step53 r 129;linarith only[Q,W,ie,lm,high.eq,A,I,J];linarith only[F,Q,W,g,M,D,A,d,O,I,J];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[j,l,V];obtain P|P:=step53 r 128;linarith only[Q,W,ie,lm,A,l,P];obtain I|I:=step53 w 257;linarith only[Q,L0,g,ie,high.eq,A,O,y,P,I];obtain J|J:=step53 r 129;linarith only[Q,W,ie,lm,high.eq,A,I,J];linarith only[F,Q,W,g,M,D,A,d,O,I,J];obtain E|E:=step53 r 130;obtain N|N:=h.byR74 64;linarith only[F,K,D,m,lm,high.eq,B,A,d,f,O,N];linarith only[S,K,D,m,high.w5,B,A,d,O,E,N];obtain N|N:=step53 w 258;linarith only[F,S,K,D,m,B,A,d,O,E,N];linarith only[F,S,K,g,D,m,high.w5,B,A,d,N]
    ·linarith only[F,S,K,g,D,m,z,lm,la,high.eq,B,d]
  ·obtain L|L:=ubV hb0 (by decide) 2;obtain A|A:=step53 w 76;linarith only[F,S,K,g,M,D,z,hg,high.eq,B,s,A];linarith only[F,S,K,g,M,D,z,high.eq,B,s,L,A];rcases h.bucket hg with A|⟨A,d⟩|⟨A,d⟩|⟨A,d⟩;linarith only[R,F,S,K,M,D,high.eq,high.w2,B,s,L,A];linarith only[F,S,K,g,M,D,high.eq,high.w2,B,s,A,d];obtain f|f:=h.byR74 64;linarith only[F,W,high.eq,high.w2,B,s,A,f];linarith only[S,K,g,M,D,ie,high.eq,B,s,A,d,f];linarith only[F,S,K,g,M,D,z,high.eq,high.w2,B,s,d]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end ProofsJoinPayE64x72

section ProofsJoinPayF64x72
section

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCRe:Rules53 .f 64 ⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨t,d,um,D,uv,av,x,ur,ue,yn,ya,ay,cm,rb⟩,A,B,O,C,o,l,R,V,_,E0,W,E,_,_,L0,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.ucJ with ⟨F,K⟩|⟨F,K⟩|⟨F,K,S,g⟩|⟨F,K,S,g⟩|⟨F,K,S,g⟩|⟨F,K,S,g⟩|⟨F,K,S,g⟩
   ·linarith only[A,C,R,B,t,d,ez,ezr,erz,t0,l0,y0,F]
   ·obtain P|P:=step53 r 0
    ·obtain I|I:=step53 k (-1);linarith only[A,E0,o,L0,R,B,E,D,ez,t0,l0,y0,I];linarith only[A,l,C,B,E,t,d,ezr,t0,l0,y0,P,I]
    ·rcases h.vCases with I|⟨I,m,F0,G0,H0,B0⟩
     ·obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[A,C,B,E,D,ay,ez,erz,t0,l0,y0,K,P,I,J];obtain Q|Q:=step53 e 0;linarith only[A,W,C,R,B,E,D,t0,l0,y0,P,I,Q];linarith only[A,C,B,E,D,ez,erz,t0,l0,y0,P,I,Q]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[A,l,C,B,E,t0,l0,y0,K,I,m,B0,ve,vr]
   ·linarith only[A,W,C,B,E,D,ez,ezr,erz,t0,l0,y0,K,S]
   ·linarith only[A,W,C,B,E,D,ez,ezr,erz,t0,l0,y0,K,S]
   ·linarith only[A,W,C,B,E,D,ez,ezr,erz,t0,l0,y0,K,S]
   ·linarith only[A,W,C,B,E,D,ez,ezr,erz,t0,l0,y0,K,S]
   ·linarith only[A,W,C,B,E,D,ez,ezr,erz,t0,l0,y0,K,S]
  ·linarith only[A,O,E0,o,W,C,B,d,D,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   obtain F|F:=h.byR74 7
   ·linarith only[o,ez,kwz,tf,F]
   ·obtain P|P:=ubV hb0 (by decide) (-2)
    ·linarith only[A,O,V,C,B,d,D,x,ez,kz,kwz,y0,P]
    ·rcases h.neg hz with I|⟨I,m⟩
     ·rcases h.vCases with J|⟨J,I0,J0,C0,K0,D0⟩
      ·rcases h.ucJ with ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,U,j⟩|⟨Q,N,U,j⟩|⟨Q,N,U,j⟩|⟨Q,N,U,j⟩|⟨Q,N,U,j⟩;linarith only[A,O,V,C,R,B,x,ez,y0,F,P,J,Q];obtain s|s:=ubS (ubj a) (by decide) 0;linarith only[A,O,C,R,B,E,D,ay,ez,y0,F,P,J,N,s];obtain n|n:=step53 w 0;linarith only[A,O,l,C,R,B,E,D,y0,F,P,J,n];linarith only[A,O,V,o,C,R,B,E,D,ez,tf,y0,n];linarith only[A,O,V,C,R,B,E,D,ez,tf,y0,J,N,U];linarith only[A,O,V,C,R,B,E,D,ez,tf,y0,J,N,U];linarith only[A,O,V,C,R,B,E,D,ez,tf,y0,J,N,U];linarith only[A,O,V,C,R,B,E,D,ez,tf,y0,J,N,U];linarith only[A,O,V,C,R,B,E,D,ez,tf,y0,J,N,U]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
       linarith only[A,O,l,C,B,E,tf,y0,I,J,C0,D0,ve]
     ·linarith only[A,O,l,C,B,d,D,ez,tf,y0,F,I,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,D,d,E,P,R,g,j,l,m,n,o,F,s⟩,_,I,J,K,S,U,N,_,_,_,O,_,_,_,_,_,V,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,B⟩|⟨C,B⟩;rcases hf with Q|Q;rcases more (by omega) with A|A;linarith only[J,S,O,K,N,I,D,E,R,F,hg,ie,B,Q,A];linarith only[J,O,K,N,I,D,E,P,F,hg,ie,C,B,A];rcases more (by omega) with A|A;linarith only[J,O,V,K,N,I,D,E,R,F,hg,ie,C,B,A];linarith only[J,O,K,N,I,D,E,P,F,hg,ie,C,B,A];linarith only[J,U,K,N,I,D,E,P,F,ie,gr,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨o,B,t,C,V,W,x,ur,ue,yn,ya,ay,j,rb⟩,P,D,_,E,U,s,F,m,_,n,Q,_,_,_,_,_,g,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,J⟩|⟨I,J,d,R⟩|⟨I,J,d,R⟩|⟨I,J,d⟩;rcases nu with A|A;linarith only[P,Q,g,E,F,D,B,C,W,hg,ie,hk,hL,I,J,A];linarith only[P,Q,E,F,D,B,C,V,hg,ie,hk,hL,I,J,A];rcases nu with A|A;linarith only[P,Q,g,E,F,D,B,C,W,hg,ie,hk,I,J,R,A];linarith only[P,Q,E,F,D,B,C,V,hg,ie,hk,I,J,R,A];rcases nu with A|A;linarith only[P,Q,g,E,F,D,B,C,W,hg,ie,hk,I,J,R,A];obtain K|K:=h.byR74 15;obtain N|N:=step53 w 21;linarith only[P,m,Q,E,D,B,C,hg,hk,I,J,R,A,K,N];linarith only[m,U,Q,hs,K,N];linarith only[P,s,E,F,D,B,C,V,ie,hk,O,J,R,K];linarith only[P,n,U,E,F,D,B,C,ie,hk,rv,O,I,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[m,g,E,F,D,o,B,C,W,j,ie,hk,lmu,O,y,A];rcases uca nuq with K|⟨K,l⟩;linarith only[Q,E,F,D,B,C,V,j,ie,hk,lmu,O,y,A,K];rcases h.bucket hg with N|⟨N,S⟩|⟨N,S⟩|⟨N,S⟩;clear * - O N;omega;linarith only[n,U,E,F,D,B,C,ie,hk,rv,O,y,K,l,S];linarith only[n,U,E,F,D,B,C,ie,hk,rv,y,K,l,N,S];linarith only[U,E,F,D,o,B,C,j,ie,hk,rv,y,A,K,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,S,um,I,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,D,d,F,R,x,W,B0,_,o,Q,j,G0,_,_,_,l,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,m⟩|⟨B,m⟩|⟨B,m⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,C,E,A0⟩|⟨A,C,E⟩|⟨A,C,E⟩|⟨A,C⟩|⟨A,C,E,A0⟩|⟨A,C,E⟩|⟨A,C,E,_⟩|⟨A,C⟩
   ·linarith only[R,Q,l,G0,W,hg,hw,high.eq,A]
   ·linarith only[R,Q,l,G0,W,hg,hw,high.eq,A]
   ·linarith only[J,R,Q,W,D,S,I,hg,ie,la,hw,high.eq,A,C,E]
   ·linarith only[J,d,Q,F,W,D,S,I,s,hg,ie,la,high.eq,A,C]
   ·linarith only[J,Q,F,W,D,S,I,s,hg,ie,la,high.eq,A,C,A0]
   ·obtain K|K:=h.byR74 22;obtain U|U:=step53 k 41;linarith only[J,d,R,F,W,D,S,I,hg,ie,la,high.eq,A,E,U];linarith only[J,d,B0,F,D,S,I,s,hg,la,high.eq,A,E,K,U];linarith only[J,d,x,Q,F,W,D,S,I,ie,B,A,E,K]
   ·rcases h.vCases with K|⟨K,D0,H0,I0,J0,E0⟩;rcases h.ubv high with ⟨U,N⟩|⟨U,N,n,t⟩|⟨U,N,n,t⟩|⟨U,N,n,t,F0⟩|⟨U,N,n,t,F0⟩;linarith only[J,Q,F,D,s,ie,lm,high.eq,high.w2,B,A,C,E,K,U];obtain O|O:=h.byR74 20;linarith only[B0,R,Q,l,hg,lm,O];obtain P|P:=step53 r 42;linarith only[l,hg,high.eq,N,O,P];obtain V|V:=step53 p 185;obtain g|g:=h.byR74 21;linarith only[J,F,D,j,I,high.eq,B,A,C,E,K,N,n,P,g];linarith only[J,o,x,F,D,j,I,high.eq,B,A,C,E,K,N,g];obtain g|g:=h.byR74 21;linarith only[J,F,D,j,I,high.eq,B,A,C,E,K,N,n,P,g];linarith only[J,o,x,F,D,j,I,high.eq,B,A,C,E,K,N,g];obtain O|O:=step53 b 0;linarith only[J,x,l,D,j,I,lm,high.eq,B,A,C,E,K,N,O];linarith only[B0,F,K,N,O];obtain O|O:=ubS (ubj a) (by decide) 0;linarith only[R,ay,ie,lm,high.eq,N,O];obtain P|P:=step53 k 52;linarith only[R,Q,ie,lm,high.eq,B,A,P];obtain V|V:=h.byR74 21;linarith only[hg,high.eq,A,N,P,V];linarith only[J,o,F,D,j,I,ie,lm,high.eq,B,A,C,E,K,V];obtain O|O:=ubS (ubj a) (by decide) 0;linarith only[R,ay,ie,lm,high.eq,N,O];obtain P|P:=step53 k 52;linarith only[R,Q,ie,lm,high.eq,B,A,P];obtain V|V:=h.byR74 21;linarith only[hg,high.eq,A,N,P,V];linarith only[J,o,F,D,j,I,ie,lm,high.eq,B,A,C,E,K,V];linarith only[J,Q,F,D,j,ie,high.eq,high.w2,B,A,C,E,K,D0,E0]
   ·rcases se B A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[J,d,Q,F,D,S,I,ie,lm,high.eq,high.w2,high.w5,B,A,y7]
    ·linarith only[J,d,Q,F,D,S,I,ie,lm,high.eq,high.w2,high.w5,B,C,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[d,R,l,F,W,D,S,I,ie,la,high.eq,high.w2,B,m,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[d,R,l,F,W,D,S,I,ie,la,high.eq,high.w2,B,m,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[d,o,R,F,W,D,S,I,ie,la,high.eq,high.w2,B,m,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end ProofsJoinPayF64x72
