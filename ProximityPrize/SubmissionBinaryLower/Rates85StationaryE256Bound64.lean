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
