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
theorem uBQ5:Rules53 .p 128 ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨d,n,um,K,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,_,o,E,g,j,I,s,t,B0,l,W,_,_,_,M0,_,_,m,N0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,R⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·rcases h.ucJ with ⟨S,F⟩|⟨S,F⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩
   ·obtain J|J:=h.byT74 0
    ·linarith only[D,s,m,E,I,ez,ezr,A,B,C,Q,S,J]
    ·obtain P|P:=step53 k (-1)
     ·linarith only[D,B0,g,I,d,ez,A,B,C,Q,J,P]
     ·rcases h.vCases with O|⟨O,E0,F0,G0,x,H0⟩
      ·obtain U|U:=step53 r 0;linarith only[D,E,I,d,n,ezr,A,B,C,Q,J,P,U];linarith only[D,E,I,ez,erz,A,B,C,Q,J,O,U]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
       linarith only[n,J,x]
   ·obtain J|J:=step53 k (-1)
    ·linarith only[D,g,l,m,I,W,d,ezr,A,B,C,Q,J]
    ·rcases h.vCases with P|⟨P,A0,I0,J0,K0,L0⟩
     ·obtain O|O:=step53 r 0;linarith only[D,E,W,n,ezr,erz,A,B,C,Q,J,O];obtain U|U:=ubS (ubj a) (by decide) 0;linarith only[D,E,K,ay,ez,erz,A,B,C,Q,F,P,O,U];obtain f|f:=step53 e 0;linarith only[D,E,I,K,A,B,C,Q,J,P,O,f];linarith only[D,g,E,K,ez,erz,A,B,C,Q,O,f]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv P
      linarith only[D,j,l,E,W,ezr,A,B,C,Q,F,A0,ve,vr]
   ·linarith only[D,E,I,W,K,av,ez,erz,A,B,C,Q,F,N]
   ·linarith only[D,B0,E,I,K,ez,erz,A,B,C,Q,F,N]
   ·linarith only[D,j,E,I,K,ez,erz,A,B,C,Q,F,N]
   ·linarith only[D,j,E,I,K,ez,erz,A,B,C,Q,F,N]
   ·linarith only[D,E,I,W,K,ez,ezr,erz,A,B,C,Q,F,N]
  ·rcases h.ucJ with ⟨S,F⟩|⟨S,F⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩
   ·obtain J|J:=h.byT74 0
    ·linarith only[D,s,m,E,I,ez,ezr,A,B,C,R,S,J]
    ·obtain P|P:=step53 k (-1)
     ·linarith only[D,B0,g,I,d,ez,A,B,C,R,J,P]
     ·rcases h.vCases with O|⟨O,E0,F0,G0,x,H0⟩
      ·obtain U|U:=step53 r 0;linarith only[D,E,I,d,n,ezr,A,B,C,R,J,P,U];linarith only[D,E,I,ez,erz,A,B,C,R,J,O,U]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
       linarith only[n,J,x]
   ·obtain J|J:=step53 k (-1)
    ·linarith only[D,g,l,m,I,W,d,ezr,A,B,C,R,J]
    ·rcases h.vCases with P|⟨P,A0,I0,J0,K0,L0⟩
     ·obtain O|O:=step53 r 0;linarith only[D,E,W,n,ezr,erz,A,B,C,R,J,O];obtain U|U:=ubS (ubj a) (by decide) 0;linarith only[D,E,K,ay,ez,erz,A,B,C,R,F,P,O,U];obtain f|f:=step53 e 0;linarith only[D,E,I,K,A,B,C,R,J,P,O,f];linarith only[D,g,E,K,ez,erz,A,B,C,R,O,f]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv P
      linarith only[D,j,l,E,W,ezr,A,B,C,R,F,A0,ve,vr]
   ·linarith only[D,E,I,W,K,av,ez,erz,A,B,C,R,F,N]
   ·linarith only[D,B0,E,I,K,ez,erz,A,B,C,R,F,N]
   ·linarith only[D,j,E,I,K,ez,erz,A,B,C,R,F,N]
   ·linarith only[D,j,E,I,K,ez,erz,A,B,C,R,F,N]
   ·linarith only[D,j,E,I,K,ez,erz,A,B,C,R,F,N]
  ·linarith only[D,o,t,g,l,E,W,d,ezr,erz,A,B]
  ·linarith only[D,o,t,l,m,E,d,K,ez,erz,A,C]
  ·linarith only[D,o,t,l,E,M0,d,K,ez,erz,az,A,B]
  ·linarith only[D,o,s,m,E,I,K,ez,kwz,A,B,C]
  ·linarith only[D,o,t,s,m,E,I,K,ez,kwz,A,C]
  ·linarith only[D,o,t,s,N0,E,I,K,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,R,uv,P,uk,ur,ue,yn,s,ay,d,rb⟩,l,_,m,I,_,o,K,D,E,G0,O,Q,_,_,_,_,n,_,W,H0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩;rcases hf with C|C;linarith only[l,m,E,D,O,H0,I,K,Q,R,uv,hg,A,C];linarith only[l,m,E,D,O,n,W,I,K,Q,P,hg,B,A,C];linarith only[m,E,D,o,I,K,R,d,ie,gr,her,A,F];rcases hf with C|C;linarith only[l,E,D,O,W,I,K,R,hg,B,A,F,C];rcases h.vCases with f|⟨f,g,B0,t,C0,D0⟩;rcases h.bucket hg with J|⟨J,j⟩|⟨J,j⟩|⟨J,j⟩;rcases h.uCases with N|⟨N,S,x,E0,F0⟩;obtain U|U:=ubS (ubj a) (by decide) 0;obtain V|V:=step53 b 0;linarith only[E,G0,K,R,d,her,B,A,F,f,J,V];linarith only[E,D,I,R,d,her,hw,B,A,F,f,J,V];obtain V|V:=step53 b 0;linarith only[l,E,D,R,s,hg,ie,ef,B,A,F,C,f,U,V];linarith only[E,D,I,R,s,d,hw,B,A,F,C,f,J,U,V];linarith only[l,E,D,I,P,d,ef,hw,B,A,F,C,f,S,x];linarith only[E,D,O,n,W,I,K,Q,P,B,A,F,C,J,j];linarith only[E,D,O,n,W,I,K,Q,P,B,A,F,C,J,j];linarith only[E,D,O,n,W,I,K,Q,P,B,A,F,C,J,j];obtain J|J:=step53 r 129;linarith only[hg,B,C,g,t,J];rcases h.bucket hg with N|⟨N,S⟩|⟨N,S⟩|⟨N,S⟩;obtain U|U:=h.byR74 64;linarith only[D,J,U];linarith only[E,D,o,I,K,Q,P,d,ie,B,A,F,g,N,U];linarith only[E,D,O,W,I,K,Q,P,B,A,F,C,g,N,S];linarith only[E,D,O,W,I,K,Q,P,B,A,F,C,g,N,S];linarith only[E,D,O,W,I,K,Q,P,B,A,F,C,g,N,S];linarith only[m,E,D,o,O,I,K,R,d,gr,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,un,um,S,uv,N,x,ur,ue,yn,ya,ay,O,rb⟩,P,_,_,C,m,s,F,D,_,_,K,Q,_,_,t,J0,j,_,R,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step hg
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,E⟩|⟨B,E,J,W⟩|⟨B,E,J,W⟩|⟨B,E,J⟩
   ·rcases nu with A|A;linarith only[P,D,K,j,R,C,F,Q,N,hg,hs,lmu,xmu,B,E,A];linarith only[P,D,K,R,C,F,S,hg,hs,lmu,xmu,B,E,A]
   ·rcases nu with A|A;linarith only[P,D,K,j,R,C,F,Q,N,hg,hs,xmu,B,E,W,A];linarith only[P,D,K,R,C,F,S,hg,hs,xmu,B,E,W,A]
   ·rcases nu with A|A;linarith only[P,D,K,j,R,C,F,Q,N,hg,hs,lmu,xmu,B,W,A];linarith only[P,D,K,R,C,F,S,hg,hs,lmu,xmu,B,W,A]
   ·rcases nu with A|A
    ·linarith only[P,s,K,t,j,C,F,Q,f,N,O,hs,lmu,xmu,J,A]
    ·rcases h.vCases with d|⟨d,n,B0,C0,D0,E0⟩
     ·rcases h.uCases with U|⟨U,o,F0,G0,H0⟩;rcases uca nuq with V|⟨V,I0⟩;linarith only[D,m,C,F,S,O,ie,hs,I,B,E,J,A,V];obtain g|g:=step53 k (-1);linarith only[D,m,R,f,ie,hk,g];obtain l|l:=step53 b 0;linarith only[C,F,f,S,O,hk,I,B,E,J,d,g,l];linarith only[D,C,f,S,O,hk,I,B,E,J,d,g,l];linarith only[D,C,f,S,x,O,ie,hk,I,B,E,J,d,U]
     ·have vr:=hv d
      rcases uca nuq with U|⟨U,o⟩;linarith only[D,K,R,C,F,Q,N,O,hs,I,B,E,J,A,n,U];obtain V|V:=h.byR74 0;linarith only[D,vr,V];linarith only[D,s,C,F,Q,N,O,ie,hs,I,E,J,n,U,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[P,D,m,K,t,j,C,F,Q,N,hs,hL,hX,I,y,A];linarith only[D,m,K,C,F,J0,Q,h.oddLimit,N,yn,O,hs,lmu,xmu,I,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,f,uv,n,uk,ur,ue,yn,ya,ay,S,rb⟩,s,_,j,E,V,D0,J,C,l,R0,O,m,O0,_,_,I1,t,_,W0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,g⟩|⟨B,g⟩|⟨B,g⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,K,U,o⟩|⟨D,K,U⟩|⟨D,K,U⟩|⟨D,K⟩|⟨D,K,U,o⟩|⟨D,K,U⟩|⟨D,K,U,_⟩|⟨D,K⟩
   ·linarith only[V,O,t,W0,hg,hw,high.eq,D]
   ·linarith only[s,j,C,V,O,t,E,J,m,um,hg,high.eq,D,K,U]
   ·obtain A|A:=h.byR74 63;linarith only[C,V,O,t,O0,hg,la,high.eq,D,A];linarith only[l,C,V,J,f,S,ie,hw,B,D,K,U,A]
   ·linarith only[s,j,l,C,V,O,E,J,m,n,hg,la,high.eq,D,K]
   ·obtain A|A:=step53 r 102;obtain Q|Q:=h.byR74 50;linarith only[C,V,O,t,O0,hg,la,high.eq,D,Q];linarith only[V,t,O0,J,hg,ie,high.eq,D,A,Q];rcases h.vCases with Q|⟨Q,x,G0,H0,I0,P0⟩;rcases h.uCases with W|⟨W,d,B0,J0,Q0⟩;rcases h.ueM high with ⟨F,C0⟩|F|⟨F,C0,L0,M0⟩|⟨F,C0,L0,M0⟩;obtain I|I:=h.byT74 0;linarith only[W,F,I];obtain N|N:=ubS (ubj a) (by decide) 0;linarith only[C,E,J,ay,S,high.eq,B,D,K,U,o,A,Q,I,N];obtain A0|A0:=step53 k 76;linarith only[s,C,V,J,ya,ie,high.eq,D,K,U,o,A,I,N,A0];linarith only[s,C,E,J,ya,S,high.eq,D,K,U,o,Q,I,N,A0];linarith only[C,E,J,f,S,high.eq,B,D,K,U,o,A,Q,F];obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[ay,C0,I];obtain N|N:=step53 k 76;linarith only[s,C,V,J,f,hg,ie,high.eq,D,K,U,o,C0,N];linarith only[s,C,O,E,J,f,ya,high.eq,D,K,U,o,Q,I,N];linarith only[s,C,D0,O,E,J,m,um,lm,D,K,U,o,A,L0];obtain F|F:=h.byR74 51;linarith only[s,C,V,O,J,n,hg,high.eq,D,K,U,o,W,d,F];linarith only[C,E,J,uv,n,S,ie,high.eq,D,K,U,o,W,d,F];obtain W|W:=h.byR74 51;linarith only[C,hg,high.eq,D,x,H0,W];linarith only[C,D0,E,m,n,S,ie,high.eq,B,D,K,U,o,x,W]
   ·obtain A|A:=h.byR74 44;linarith only[s,j,C,V,J,f,hg,ie,la,high.eq,D,K,U,A];linarith only[s,j,C,E,J,f,hg,ie,la,high.eq,D,K,U,A]
   ·linarith only[l,C,O,E,J,f,S,high.w2,high.w5,B,D,K,U]
   ·rcases se B D with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨A,P⟩|⟨A,P,R,N0⟩|⟨A,P,R,N0⟩|⟨A,P,R,N0,T0⟩|⟨A,P,R,N0,T0⟩;rcases h.vCases with Q|⟨Q,x,G0,H0,I0,P0⟩;linarith only[j,l,C,t,E,n,S,ie,lm,high.eq,B,D,K,A,Q];clear * - A I0;omega;linarith only[j,l,C,O,E,f,S,high.eq,high.w2,B,D,K,P,R];rcases h.vCases with Q|⟨Q,x,G0,H0,I0,P0⟩;linarith only[j,l,C,t,E,f,S,lm,high.eq,B,D,K,P,Q];linarith only[j,l,C,E,m,n,S,high.eq,high.w2,B,D,K,R,Q,x];linarith only[j,l,C,E,f,S,ie,lm,high.eq,B,D,K,P,R];linarith only[j,l,C,E,f,S,ie,lm,high.eq,B,D,K,P,R]
    ·linarith only[j,l,R0,D0,O,E,I1,m,n,S,high.w2,high.w5,B,K,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 B with A|⟨A,P⟩|A;linarith only[j,l,C,O,W0,E,J,m,n,la,high.eq,B,g,y,A];linarith only[l,C,V,O,E,J,m,n,la,high.eq,B,g,y,A,P];linarith only[j,l,C,O,E,J,f,high.w2,high.w5,B,g,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with A|⟨A,P,R⟩|A;linarith only[j,l,C,V,O,E,J,m,n,la,high.eq,B,g,y,A];rcases h.uCases with Q|⟨Q,x,G0,H0,I0⟩;rcases h.ubv high with ⟨W,d⟩|⟨W,d,B0,J0⟩|⟨W,d,B0,J0⟩|⟨W,d,B0,J0,Q0⟩|⟨W,d,B0,J0,Q0⟩;obtain F|F:=h.byT74 0;linarith only[Q,W,F];obtain I|I:=h.byR74 127;linarith only[C,V,O,t,lm,B,I];rcases h.vCases with N|⟨N,Y0,Z0,A1,U0,B1⟩;linarith only[C,E,J,S,ie,lm,high.eq,B,y,P,R,F,I,N];linarith only[un,F,U0];obtain F|F:=h.byR74 127;linarith only[C,V,O,t,lm,B,F];rcases h.vCases with I|⟨I,C1,D1,V0,E1,F1⟩;obtain N|N:=step53 r 256;linarith only[E,J,f,S,ie,B,y,A,P,R,F,I,N];linarith only[E,f,S,high.eq,B,y,A,P,R,d,B0,F,I,N];obtain N|N:=h.byR74 128;linarith only[C,O,E,m,um,S,high.w2,B,y,A,P,R,I,N];linarith only[C,D0,E,m,um,ie,B,g,y,A,P,R,V0,N];rcases h.vCases with F|⟨F,C0,L0,M0,G1,H1⟩;obtain I|I:=step53 w 512;obtain N|N:=h.byR74 127;linarith only[C,t,lm,high.eq,high.w2,B,d,N];linarith only[E,J,m,S,B,y,A,P,R,Q,d,F,I,N];obtain N|N:=ubS (ubj a) (by decide) 0;linarith only[C,V,O0,J,ay,high.eq,B,A,d,I,N];obtain A0|A0:=step53 b 0;linarith only[C,J,f,S,B,y,A,P,R,d,F,I,A0];linarith only[C,O,E,d,A0];linarith only[C,D0,O,high.eq,B,A,B0,C0,M0];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[V,ay,ie,lm,high.eq,d,F];obtain I|I:=step53 k 255;linarith only[V,O,J,m,ya,ie,lm,B,g,y,P,R,Q,d,F,I];linarith only[O,E,J,m,ie,high.eq,B,g,y,A,P,R,Q,d,I];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[V,ay,ie,lm,high.eq,d,F];obtain I|I:=step53 k 255;linarith only[R0,V,O,J,f,ya,lm,high.w5,g,y,A,P,R,F,I];linarith only[C,E,J,f,ie,high.eq,B,g,y,A,P,R,d,I];obtain W|W:=step53 r 257;linarith only[V,O,J,n,lm,high.eq,B,g,y,A,P,R,x,G0,W];linarith only[C,O,E,J,uv,lm,high.eq,B,g,y,P,R,Q,x,W];linarith only[j,l,R0,D0,O,E,m,n,lm,high.w2,high.w5,B,g,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j,l,C,O,E,J,m,n,S,la,high.eq,high.w2,high.w5,g,y]
