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
theorem uCRI:Rules53 .p 256 ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨x,d,um,K,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,V,m,I,J,t,O,_,n,g,N,U,_,_,l,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,E⟩|⟨A,B,C,E,W⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·rcases h.ucJ with ⟨P,F⟩|⟨P,F⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩
   ·obtain R|R:=h.byT74 0;linarith only[D,g,J,N,I,O,V,ezr,A,B,C,E,P,R];obtain S|S:=step53 k (-1);linarith only[D,g,J,l,O,V,d,ez,A,B,C,E,R,S];linarith only[D,g,N,I,O,V,d,ezr,A,B,C,E,R,S]
   ·obtain R|R:=step53 k (-1)
    ·linarith only[D,J,N,l,O,V,U,K,ez,A,B,C,E,R]
    ·rcases h.vCases with S|⟨S,o,A0,B0,C0,s⟩
     ·obtain j|j:=step53 r 0;linarith only[D,t,I,V,U,x,K,A,B,C,E,R,S,j];linarith only[D,I,V,U,K,ez,erz,A,B,C,E,R,S,j]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv S
      linarith only[D,t,I,V,U,A,B,C,E,F,S,o,s,ve,vr]
   ·linarith only[D,J,N,I,O,V,U,K,ez,A,B,C,E,F,Q]
   ·linarith only[D,J,N,I,O,V,U,K,ez,A,B,C,E,F,Q]
   ·linarith only[D,J,N,I,O,V,U,K,ez,A,B,C,E,F,Q]
   ·linarith only[D,J,N,I,O,V,U,K,ez,A,B,C,E,F,Q]
   ·linarith only[D,J,N,I,O,V,U,K,ez,A,B,C,E,F,Q]
  ·rcases h.ucJ with ⟨P,F⟩|⟨P,F⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩
   ·obtain R|R:=h.byT74 0;linarith only[D,g,J,N,I,O,ezr,A,B,C,E,W,P,R];obtain S|S:=step53 k (-1);linarith only[D,g,J,l,O,d,ez,A,B,C,E,W,R,S];linarith only[D,g,N,I,O,d,ezr,A,B,C,E,W,R,S]
   ·obtain R|R:=step53 k (-1)
    ·linarith only[D,J,N,l,O,U,K,ez,A,B,C,E,W,R]
    ·rcases h.vCases with S|⟨S,o,A0,B0,C0,s⟩
     ·obtain j|j:=step53 r 0;linarith only[D,t,I,U,x,K,A,B,C,E,W,R,S,j];linarith only[D,I,U,K,ez,erz,A,B,C,E,W,R,S,j]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv S
      linarith only[D,t,I,U,A,B,C,E,W,F,S,o,s,ve,vr]
   ·linarith only[D,J,N,I,O,U,K,ez,A,B,C,E,W,F,Q]
   ·linarith only[D,J,N,I,O,U,K,ez,A,B,C,E,W,F,Q]
   ·linarith only[D,J,N,I,O,U,K,ez,A,B,C,E,W,F,Q]
   ·linarith only[D,J,N,I,O,U,K,ez,A,B,C,E,W,F,Q]
   ·linarith only[D,J,N,I,O,U,K,ez,A,B,C,E,W,F,Q]
  ·linarith only[D,m,n,g,J,N,l,I,V,d,K,erz,A,B]
  ·linarith only[D,m,n,g,J,N,l,I,d,K,erz,A,B,C]
  ·linarith only[D,m,n,g,J,N,l,I,V,d,K,erz,A,B]
  ·linarith only[D,m,J,N,I,O,V,d,K,ez,kwz,A,B,C]
  ·linarith only[D,m,n,J,N,I,O,d,K,ez,kwz,A,B,C]
  ·obtain P|P:=h.byR74 63;linarith only[J,ez,kwz,A,P];linarith only[D,m,n,g,J,N,I,O,V,d,K,kwz,B,P]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨t,F,x,I,d,av,uk,ur,ue,yn,ya,ay,U,rb⟩,m,C,V,D,S,_,P,Q,E,_,O,n,_,_,_,_,o,_,_,s⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩;rcases hf with K|K;linarith only[V,E,Q,S,O,s,D,P,C,F,I,U,hg,A,K];linarith only[V,E,Q,S,O,o,D,P,C,F,I,U,hg,B,A,K];linarith only[V,E,S,O,D,P,C,F,I,U,ie,gr,her,A,J];rcases h.vCases with K|⟨K,f,g,j,l,W⟩;rcases h.bucket hg with N|⟨N,R⟩|⟨N,R⟩|⟨N,R⟩;linarith only[m,E,Q,D,C,F,I,ef,her,hw,B,A,J,K,N];linarith only[E,Q,S,O,D,P,C,F,I,gr,B,A,J,N,R];linarith only[E,Q,S,O,D,P,C,F,I,gr,B,A,J,N,R];linarith only[E,Q,S,O,D,P,C,F,I,gr,B,A,J,N,R];linarith only[E,O,D,P,C,n,U,ie,gr,her,B,A,J,K,W];linarith only[V,E,Q,O,D,C,F,I,d,U,ef,gr,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨d,I,t,J,x,av,uk,ur,ue,yn,ya,ay,f,rb⟩,O,D,_,E,N,_,F,P,_,_,Q,o,_,_,_,_,W,_,s,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,K,S⟩|⟨B,C,K,S⟩|⟨B,C,K⟩
   ·rcases nu with A|A;linarith only[O,P,N,Q,W,E,F,D,I,J,hg,hk,hL,hX,B,C,A];linarith only[O,P,N,Q,E,F,D,I,J,hg,hk,hL,hX,B,C,A]
   ·rcases nu with A|A;linarith only[O,P,N,Q,W,E,F,D,I,J,hg,hk,B,C,K,S,A];linarith only[O,P,N,Q,E,F,D,I,J,hg,hk,B,C,K,S,A]
   ·rcases nu with A|A;linarith only[O,P,N,Q,W,E,F,D,I,J,hg,hk,B,C,K,S,A];linarith only[O,P,N,Q,E,F,D,I,J,hg,hk,B,C,K,S,A]
   ·obtain A|A:=step53 w 1
    ·rcases h.vCases with U|⟨U,j,l,m,n,g⟩
     ·obtain V|V:=step53 k (-1);linarith only[N,s,d,ie,hk,A,V];linarith only[O,E,F,D,d,I,J,hk,R,B,C,K,A,U,V]
     ·have vr:=hv U
      linarith only[O,P,Q,E,F,D,o,hs,R,B,C,K,U,g,vr]
    ·linarith only[O,P,N,E,F,D,I,J,ie,hk,R,B,C,K,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[P,N,Q,W,E,F,D,I,J,f,hk,hL,lmu,xmu,R,y,A];linarith only[N,Q,E,F,D,d,I,J,f,ie,hk,lmu,xmu,R,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,P,um,J,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,m,F,d,I,B,G0,K,R,U,_,C,t,x,_,_,_,n,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,N⟩|⟨A,N⟩|⟨A,N⟩
  ·specialize one A
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,O,V,A0⟩|⟨E,O,V⟩|⟨E,O,V⟩|⟨E,O⟩|⟨E,O,V,A0⟩|⟨E,O,V⟩|⟨E,O,V,_⟩|⟨E,O⟩
   ·linarith only[B,C,n,x,K,hg,hw,high.eq,E]
   ·linarith only[B,C,n,x,K,hg,hw,high.eq,E]
   ·obtain D|D:=h.byR74 127;linarith only[R,B,C,n,x,K,hg,high.eq,E,D];linarith only[B,C,x,K,ie,hw,E,D]
   ·linarith only[m,d,U,B,C,I,K,F,P,J,hg,ie,la,high.eq,E,O]
   ·linarith only[m,B,C,I,K,F,P,J,hg,ie,la,high.eq,E,O,V,A0]
   ·linarith only[m,d,B,C,I,K,F,P,J,hg,ie,la,high.eq,E,O,V]
   ·linarith only[m,U,R,B,C,I,F,P,J,lm,high.eq,high.w2,A,E,O,V]
   ·rcases se A E with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[m,d,U,R,B,C,I,F,P,J,lm,high.eq,high.w2,A,E,O]
    ·linarith only[m,d,U,R,B,C,I,F,P,J,lm,high.eq,high.w2,A,O,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 A with D|⟨D,W⟩|D;linarith only[d,U,B,C,I,K,F,P,J,ie,la,high.eq,A,N,y,D];linarith only[U,B,C,I,K,F,P,J,ie,la,high.eq,A,N,y,D,W];linarith only[d,U,R,B,C,I,F,P,J,lm,high.eq,high.w2,A,N,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 A with D|⟨D,W,g⟩|D;linarith only[d,U,B,C,I,K,F,P,J,ie,la,high.eq,A,N,y,D];rcases h.ubv high with ⟨j,S⟩|⟨j,S,l,o⟩|⟨j,S,l,o⟩|⟨j,S,l,o,D0⟩|⟨j,S,l,o,D0⟩;rcases h.uCases with Q|⟨Q,B0,C0,E0,F0⟩;obtain f|f:=h.byT74 0;linarith only[j,Q,f];obtain s|s:=h.byR74 255;linarith only[R,B,C,n,lm,A,s];linarith only[B,C,I,K,F,P,ie,A,N,y,D,W,g,f,s];linarith only[R,B,C,I,K,F,um,high.eq,A,N,y,D,W,g,j,C0];obtain Q|Q:=h.byR74 255;linarith only[R,B,C,n,lm,A,Q];linarith only[I,K,F,t,J,ie,high.eq,A,N,y,D,W,g,S,l,Q];rcases h.vCases with Q|⟨Q,B0,C0,E0,F0,J0⟩;obtain f|f:=step53 b 0;linarith only[G0,F,t,J,lm,la,high.eq,A,N,y,D,W,g,S,Q,f];linarith only[R,I,S,Q,f];linarith only[R,G0,high.w2,l,Q,B0];linarith only[B,C,I,K,F,t,J,ie,high.eq,A,N,y,D,W,g,S];linarith only[B,C,I,K,F,t,J,ie,high.eq,A,N,y,D,W,g,S];linarith only[d,U,R,B,C,I,F,P,J,lm,high.eq,high.w2,A,N,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[d,U,B,C,I,K,F,P,J,cm,ie,lm,la,high.eq,N,y]
