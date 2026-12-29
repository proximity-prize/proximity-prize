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
theorem uBQ6:Rules53 .p 128 ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,l,um,W,m,n,x,ur,ue,yn,ya,ay,cm,rb⟩,C,_,D,_,C0,F,P,K,E,O0,j,_,Q,_,_,P0,Q0,_,_,D0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,A,N,o⟩|⟨B,A,N,o,A0⟩|⟨B,A⟩|⟨B,A,N⟩|⟨B,A⟩|⟨B,A,N⟩|⟨B,A,N⟩|⟨B,A⟩
  ·linarith only[C,F,l,ezr,erz,B,A,N,o]
  ·linarith only[C,F,l,ezr,erz,B,A,N,A0]
  ·linarith only[C,D,E,F,l,ezr,erz,B,A]
  ·linarith only[C,D,E,F,j,re,ezr,erz,B,N]
  ·linarith only[C,D,E,O0,F,h.oddLimit,yn,ez,ezr,erz,B,A]
  ·linarith only[C,D,K,F,Q,P,m,ez,kwz,B,A,N]
  ·linarith only[C,D,E,K,F,j,Q,P,P0,n,kwz,B,N]
  ·obtain R|R:=h.byR74 31
   ·linarith only[C,D,E,K,D0,x,ez,kwz,B,A,R]
   ·rcases h.vCases with U|⟨U,s,I0,B0,J0,K0⟩
    ·rcases h.uCases with O|⟨O,t,L0,M0,N0⟩;obtain d|d:=ubV hb0 (by decide) (-3);linarith only[C,D,E,K,F,Q,P,m,ez,kwz,A,d];rcases h.ucJ with ⟨I,J⟩|⟨I,J⟩|⟨I,J,S,g⟩|⟨I,J,S,g⟩|⟨I,J,S,g⟩|⟨I,J,S,g⟩|⟨I,J,S,g⟩;obtain f|f:=h.byT74 0;linarith only[O,I,f];obtain V|V:=step53 k 0;linarith only[C,D,E,C0,Q,P,ez,A,R,O,d,V];linarith only[C,D,E,K,F,B,A,R,U,O,V];obtain f|f:=ubS (ubj a) (by decide) 0;linarith only[C,D,E,F,Q,P,W,ay,A,R,U,d,I,J,f];obtain V|V:=step53 k 0;linarith only[C,D,E,C0,Q,P,W,ez,A,R,d,I,V];linarith only[C,D,E,K,F,W,B,A,R,U,I,V];linarith only[C,D,E,K,F,D0,um,B,A,U,J,S];linarith only[C,D,E,K,Q0,ez,az,B,A,U,O,J];linarith only[C,D,E,K,F,Q,P,W,ez,B,A,I,J,S];linarith only[C,D,E,K,F,Q,P,W,ez,B,A,I,J,S];linarith only[C,D,E,K,F,Q,P,W,ez,B,A,I,J,S];linarith only[C,D,E,K,F,m,x,B,A,R,O]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
     rcases h.neg hz with O|⟨O,t⟩;linarith only[C,D,E,j,Q,P,n,B,A,s,B0,ve,O];linarith only[C,D,E,F,j,n,kz,B,A,s,ve,t]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,ut,g,f,uk,ur,ue,yn,s,ay,U,rb⟩,j,_,m,_,B0,O,R,D,E,_,S,_,P,_,_,_,d,_,_,L0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,A⟩|⟨C,A,F⟩|⟨C,A,F⟩|⟨C,A⟩;rcases hf with B|B;linarith only[j,m,E,D,O,S,L0,P,R,g,hg,A,B];linarith only[j,m,E,D,O,S,d,P,R,f,hg,C,A,B];rcases hf with B|B;linarith only[j,m,E,D,O,S,P,R,g,hg,A,F,B];linarith only[j,m,E,D,O,S,d,P,R,f,hg,A,F,B];rcases hf with B|B;linarith only[j,E,D,O,S,P,R,g,hg,C,A,F,B];obtain Q|Q:=step53 r 129;rcases h.vCases with J|⟨J,V,D0,t,E0,F0⟩;rcases h.bucket hg with K|⟨K,l⟩|⟨K,l⟩|⟨K,l⟩;rcases h.uCases with N|⟨N,x,o,G0,H0⟩;obtain I|I:=step53 k 64;obtain n|n:=ubS (ubj a) (by decide) 0;obtain W|W:=step53 i 0;linarith only[E,B0,P,R,f,U,her,C,A,F,B,K,I,W];linarith only[E,D,U,ie,her,hw,C,A,F,K,N,W];obtain W|W:=step53 i 0;linarith only[j,E,B0,P,s,hg,ef,C,A,F,B,N,I,n,W];linarith only[E,D,S,s,U,hw,C,A,F,B,Q,N,n,W];linarith only[E,D,O,U,her,C,A,F,J,K,N,I];linarith only[hg,hw,B,Q,o];linarith only[d,hw,B,Q,K];linarith only[d,hw,B,Q,K];linarith only[d,hw,B,Q,K];linarith only[hg,C,B,Q,V,t];rcases h.bucket hg with J|⟨J,V⟩|⟨J,V⟩|⟨J,V⟩;rcases h.vCases with K|⟨K,l,I0,A0,J0,K0⟩;rcases h.fix with N|⟨N,x,o⟩;obtain I|I:=h.byR74 64;linarith only[D,Q,I];linarith only[E,D,O,P,R,ut,U,C,A,F,J,K,N,I];obtain I|I:=h.byR74 64;linarith only[D,Q,I];linarith only[E,D,O,P,R,g,U,ef,A,F,J,K,I];obtain N|N:=h.byR74 64;linarith only[D,Q,N];obtain I|I:=step53 k 66;linarith only[E,O,f,U,ie,C,A,F,J,l,A0,N,I];linarith only[E,D,O,S,g,U,C,A,F,J,N,I];linarith only[E,D,O,S,d,P,R,f,C,A,F,B,J,V];linarith only[E,D,O,S,d,P,R,f,C,A,F,B,J,V];linarith only[E,D,O,S,d,P,R,f,C,A,F,B,J,V];linarith only[m,E,D,O,S,P,g,U,ef,gr,hw,C,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,un,l,ut,m,U,uk,ur,ue,yn,ya,ay,J,rb⟩,Q,_,_,_,A0,E,R,B,_,_,O,_,S,_,_,B0,f,_,o,s⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,D⟩|⟨C,D,I,V⟩|⟨C,D,I,V⟩|⟨C,D,I⟩
   ·rcases nu with A|A;linarith only[Q,B,E,O,f,S,R,U,hg,hs,lmu,xmu,C,D,A];linarith only[Q,B,E,O,S,R,m,hg,hs,hX,lmu,C,D,A]
   ·rcases nu with A|A;linarith only[Q,B,E,O,f,S,R,U,hg,hs,xmu,C,D,V,A];linarith only[Q,B,E,O,S,R,m,hg,hs,xmu,C,D,V,A]
   ·rcases nu with A|A;linarith only[Q,B,E,O,f,S,R,U,hg,hs,lmu,xmu,C,V,A];linarith only[Q,B,E,s,B0,U,hg,ie,hs,lmu,xmu,C,V,A]
   ·rcases nu with A|A
    ·linarith only[Q,B,E,f,s,W,l,J,ie,hs,lmu,xmu,I,A]
    ·rcases h.vCases with d|⟨d,n,E0,t,F0,G0⟩
     ·rcases uca nuq with P|⟨P,x⟩;linarith only[B,E,s,l,J,ie,hs,F,C,D,I,A,P];obtain K|K:=step53 k 0;rcases h.uCases with N|⟨N,H0,I0,J0,K0⟩;obtain g|g:=step53 i 0;linarith only[A0,S,R,W,J,hk,F,C,D,I,K,N,g];obtain j|j:=step53 k (-1);linarith only[B,A0,o,W,ie,hk,j];linarith only[B,W,J,ie,hk,F,D,I,P,N,g,j];linarith only[B,W,uk,J,hk,F,C,D,I,d,K,N];linarith only[B,E,ue,J,hk,F,C,D,I,d,K]
     ·have vr:=hv d
      rcases uca nuq with P|⟨P,x⟩;linarith only[B,E,O,S,R,U,J,hs,F,C,D,I,A,n,P];obtain K|K:=h.byR74 0;linarith only[B,vr,K];obtain N|N:=step53 k 2;linarith only[Q,E,U,ie,hk,F,D,I,n,t,P,K,N];linarith only[B,E,O,m,J,hk,F,C,D,I,K,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[B,E,O,f,o,S,R,l,J,hs,hL,hX,F,y,A];linarith only[B,E,O,o,B0,U,J,hs,rv,lmu,xmu,F,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,ut,uv,R,uk,ur,ue,yn,x,ay,m,rb⟩,H0,_,j,_,n,F,O,C,g,C1,S,_,I,_,_,_,t,_,D1,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,P⟩|⟨B,P⟩|⟨B,P⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,Q,l,D0⟩|⟨E,Q,l⟩|⟨E,Q,l⟩|⟨E,Q⟩|⟨E,Q,l,D0⟩|⟨E,Q,l⟩|⟨E,Q,l,_⟩|⟨E,Q⟩
   ·linarith only[H0,C,S,t,D1,R,hg,hw,high.eq,E,Q,l,D0]
   ·linarith only[H0,j,C,S,I,O,R,hg,la,hw,high.eq,E,Q,l]
   ·rcases h.vCases with A|⟨A,J,K,E0,O0,Y0⟩;obtain D|D:=step53 r 127;linarith only[n,S,t,I,O,hg,high.eq,E,D];rcases h.uCases with U|⟨U,Z0,R0,A1,B1⟩;obtain d|d:=h.byR74 63;linarith only[C,D,d];linarith only[H0,g,n,S,t,I,O,R,hw,high.eq,E,Q,l,d];linarith only[n,S,I,O,hg,hw,high.eq,E,R0];linarith only[hg,hw,high.eq,E,J,E0]
   ·obtain A|A:=step53 r 116;linarith only[H0,j,g,C,S,I,O,R,hg,la,high.eq,E,Q,A];linarith only[j,g,C,F,S,I,O,R,m,high.eq,B,E,Q,A]
   ·obtain A|A:=h.byR74 51;rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;obtain U|U:=h.byR74 50;linarith only[C,n,S,t,I,hg,la,high.eq,E,U];rcases h.uCases with d|⟨d,S0,M0,T0,U0⟩;linarith only[C,I,O,m,la,high.eq,B,E,Q,l,D0,D,U,d];linarith only[H0,C,F,S,I,O,R,hg,high.eq,E,Q,l,D0,d];linarith only[C,hg,high.eq,E,A,o,B0];linarith only[C,F,S,I,O,uv,m,B,E,Q,l,D0,A]
   ·linarith only[H0,j,C,F,S,I,O,un,R,hg,high.eq,E,Q,l]
   ·linarith only[g,C,F,S,uv,m,high.w2,high.w5,B,E,Q,l]
   ·rcases se B E with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨A,J⟩|⟨A,J,K,E0⟩|⟨A,J,K,E0⟩|⟨A,J,K,E0,O0⟩|⟨A,J,K,E0,O0⟩;rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;linarith only[j,g,C,F,t,R,m,lm,high.eq,B,E,Q,D];clear * - A C0;omega;rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;linarith only[j,g,S,t,R,m,high.eq,high.w2,B,E,Q,K,D];linarith only[j,g,C,F,uv,m,high.eq,high.w2,B,E,Q,D,o];rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;linarith only[j,g,C,F,t,R,m,lm,high.eq,B,E,Q,D];linarith only[C,F,high.w2,K,D,o];linarith only[j,g,C,ut,m,ie,lm,high.eq,high.w2,B,E,Q,A,K];linarith only[j,g,C,ut,m,ie,lm,high.eq,high.w2,B,E,Q,A,K]
    ·linarith only[j,g,C,F,S,R,m,lm,high.w2,high.w5,B,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 B with A|⟨A,J⟩|A;linarith only[j,g,C,F,S,I,O,R,la,high.eq,B,P,y,A];linarith only[g,C,F,S,I,O,R,la,high.eq,B,P,y,A,J];rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;linarith only[j,g,C,F,t,R,lm,high.w5,B,P,y,A,D];linarith only[j,g,C,F,R,high.eq,high.w2,high.w5,B,P,y,A,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with A|⟨A,J,K⟩|A;linarith only[j,g,C,F,S,I,O,R,la,high.eq,B,P,y,A];rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;obtain U|U:=h.byR74 127;linarith only[C,S,t,R,lm,high.w5,B,P,y,A,J,K,U];rcases h.uCases with d|⟨d,S0,M0,T0,U0⟩;rcases h.ueM high with ⟨f,K0⟩|f|⟨f,K0,P0,V0⟩|⟨f,K0,P0,V0⟩;obtain V|V:=h.byT74 0;linarith only[d,f,V];obtain N|N:=ubS (ubj a) (by decide) 0;obtain W|W:=step53 r 256;linarith only[F,I,O,R,lm,high.eq,B,P,y,J,K,D,U,W];linarith only[F,ay,high.eq,B,P,y,A,J,K,D,U,d,N,W];obtain W|W:=step53 i 0;obtain A0|A0:=step53 k 256;linarith only[n,I,O,x,lm,B,P,y,A,J,K,d,N,W,A0];linarith only[C,F,I,O,x,m,high.eq,y,A,J,K,D,d,N,A0];obtain A0|A0:=step53 k 255;linarith only[C,n,I,O,x,ie,lm,high.eq,A,N,A0];linarith only[C,S,x,high.eq,B,P,y,A,J,K,d,N,W,A0];rcases h.ubv high with ⟨V,s⟩|⟨V,s,L0,N0⟩|⟨V,s,L0,N0⟩|⟨V,s,L0,N0,W0⟩|⟨V,s,L0,N0,W0⟩;obtain N|N:=h.byT74 0;linarith only[n,R,f,V,N];obtain W|W:=step53 r 256;linarith only[F,R,lm,high.eq,B,P,y,A,J,K,D,U,W];linarith only[F,high.eq,B,P,y,A,J,K,D,U,d,f,W];obtain N|N:=step53 r 256;linarith only[F,R,high.eq,B,P,y,A,J,K,D,U,s,N];linarith only[C,F,high.eq,B,P,y,A,J,K,D,d,L0,N];obtain N|N:=step53 k 256;linarith only[n,I,O,high.eq,B,A,U,f,s,N];linarith only[C,F,high.eq,B,P,y,J,K,D,U,d,f,N];linarith only[C,n,I,O,ie,lm,B,A,f,s];linarith only[n,ie,lm,high.eq,f,s];linarith only[S,I,O,ut,high.eq,B,P,y,A,J,K,D,f,K0,P0];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[ay,K0,V];obtain N|N:=step53 i 0;obtain W|W:=step53 k 256;linarith only[C1,n,I,O,x,lm,B,A,V,N,W];linarith only[C,F,ut,x,high.eq,B,P,y,A,J,K,D,f,V,W];obtain W|W:=step53 k 255;linarith only[C,n,I,O,x,ie,lm,high.eq,A,V,W];linarith only[C,S,ut,x,high.eq,B,P,y,A,J,K,f,V,N,W];obtain f|f:=step53 k 255;linarith only[C,n,I,O,ie,lm,high.w5,A,M0,f];obtain V|V:=step53 r 257;linarith only[high.eq,B,A,M0,f,V];obtain N|N:=h.byR74 128;linarith only[C,V,N];linarith only[C,F,I,O,uv,B,P,y,A,J,K,D,N];obtain U|U:=h.byR74 128;linarith only[C,S,high.eq,high.w2,B,D,o,U];linarith only[C,F,R,ie,high.eq,B,P,y,A,J,K,o,U];linarith only[j,g,C,F,I,O,uv,high.w2,high.w5,B,P,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j,g,C,F,S,I,O,R,m,la,high.eq,high.w2,P,y]
