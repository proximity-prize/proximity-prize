import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsH16PassF367
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChV:Rules53 .f 16 ⟨8665986809,7729226918,-7259613170,2234746599,3763566188,-5998296786,-1233505709,0,988963578,3848003699,109129969,865469566,-2368878315,100,180152921,0,54942421⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,U,um,Q,uv,av,o,ur,l,yn,ya,s,cm,rb⟩,B,C,E,F,P,S,m,j,_,B0,_,O,M0,N,n,V,N0,O0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[B,S,F,m,C,N,O,U,l,ezr,erz,t0,l0,y0]
  ·rcases h.ucJ with ⟨D,R⟩|⟨D,R⟩|⟨D,R,W,I⟩|⟨D,R,W,I⟩|⟨D,R,W,I⟩|⟨D,R,W,I⟩|⟨D,R,W,I⟩;linarith only[B,E,S,P,F,C,N,U,av,ezr,erz,hz.hw,t0,y0,R];linarith only[B,E,S,F,C,V,O,O0,Q,rb,ez,ezr,t0,y0,R];linarith only[B,E,B0,S,P,n,F,C,V,Q,erz,t0,y0,D,I];linarith only[B,E,j,S,P,F,C,V,O,U,ezr,erz,t0,y0,I];linarith only[B,E,P,N0,F,C,O,Q,l,ezr,erz,t0,y0,W,I];rcases h.noGPay with A|⟨A,t⟩|A;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[B,E,B0,n,F,C,O,U,l,s,ezr,erz,t0,y0,I,J];obtain K|K:=step53 k 4;linarith only[B,E,P,F,C,N,h.oddLimit,Q,ez,erz,t0,y0,D,J,K];obtain d|d:=step53 a 2;linarith only[B,E,P,F,C,N,O,h.oddLimit,U,ezr,y0,I,A,J,K,d];obtain g|g:=step53 w 0;linarith only[B,E,F,C,V,N,O,U,ez,ezr,y0,A,K,d,g];linarith only[B,E,P,F,C,N,Q,ez,erz,y0,D,I,A,K,g];clear * - D A;omega;linarith only[B,E,P,F,C,V,N,O,U,ezr,erz,t0,y0,I,A];rcases h.noGPay with A|⟨A,t⟩|A;obtain J|J:=step53 k 4;obtain K|K:=ubS (ubj a) (by decide) 0;linarith only[B,E,n,F,C,O,re,Q,s,ezr,erz,t0,y0,I,A,K];linarith only[B,E,P,F,C,N,h.oddLimit,Q,ez,erz,t0,y0,D,J,K];linarith only[B,E,F,C,V,N,O,Q,ez,ezr,erz,y0,I,A,J];clear * - D A;omega;linarith only[B,E,P,F,C,V,N,O,U,ezr,erz,t0,y0,I,A]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   obtain D|D:=h.byR74 1
   ·linarith only[P,ez,kwz,tf,D]
   ·obtain A|A:=ubV hb0 (by decide) (-2)
    ·linarith only[B,E,j,S,F,m,C,N,Q,o,ez,kwz,y0,A]
    ·rcases h.vCases with J|⟨J,F0,G0,H0,I0,x⟩
     ·rcases h.uCases with K|⟨K,A0,J0,K0,L0⟩;linarith only[B,E,j,S,M0,m,C,N,O,y0,D,A,J,K];linarith only[B,E,j,S,F,C,N,o,y0,D,A,J,K,A0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[B,E,S,F,C,N,O,kz,y0,D,A,J,x,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,j,l,P,Q,U,m,n,o,s,t,x,C,rb⟩,_,E,F,_,V,I,J,O,_,_,S,W,K,N,_,_,d,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨D,B⟩|⟨D,B⟩;rcases hf with R|R;rcases more (by omega) with A|A;linarith only[F,O,I,V,d,K,J,E,N,W,U,C,hg,B,R,A];linarith only[F,O,I,S,K,J,E,N,P,Q,C,hg,D,B,A];rcases more (by omega) with A|A;linarith only[F,O,I,V,d,K,J,E,N,W,U,C,hg,D,B,A];linarith only[F,O,I,S,K,J,E,N,P,Q,C,hg,D,B,A];linarith only[F,I,S,K,J,E,N,P,Q,C,ie,ef,gr,her,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,t,um,W,d,g,uk,ur,j,yn,ya,ay,x,rb⟩,S,B,_,J0,n,D,E,J,_,K0,A0,K,F,C,_,_,o,_,L0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨N,O⟩|⟨N,O,l,U⟩|⟨N,O,l,U⟩|⟨N,O,l⟩;rcases nu with A|A;linarith only[S,J,D,n,o,F,E,B,C,K,g,hg,hs,hL,N,O,A];linarith only[S,J,D,F,E,B,C,K,t,d,hg,hs,hL,N,O,A];rcases nu with A|A;linarith only[S,J,D,n,o,F,E,B,C,K,g,hg,hs,N,O,U,A];linarith only[S,J,D,F,E,B,C,K,t,d,hg,hs,N,O,U,A];rcases nu with A|A;linarith only[S,J,D,n,o,F,E,B,C,K,g,hg,hs,N,O,U,A];obtain I|I:=h.byR74 3;linarith only[S,J,A0,F,E,B,C,W,d,hg,hs,N,O,U,A,I];linarith only[S,D,A0,F,E,B,C,W,d,ie,hs,Q,O,U,I];linarith only[S,K0,D,F,E,B,C,K,W,j,hs,rv,Q,N,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[J,D,n,o,F,E,B,C,K,g,j,x,hs,lmu,Q,y,A]
   ·rcases h.bucket hg with I|⟨I,P⟩|⟨I,P⟩|⟨I,P⟩
    ·clear * - Q I;omega
    ·linarith only[J,D,F,E,B,C,K,W,j,hs,rv,lmu,Q,y,A,P]
    ·rcases h.vCases with V|⟨V,F0,G0,H0,I0,s⟩
     ·rcases uca nuq with R|⟨R,m⟩;linarith only[J,D,F,E,B,C,um,W,hs,lmu,y,A,I,P,V,R];linarith only[D,L0,J0,B,C,K,re,uk,ur,hs,y,I,P,V,R,m]
     ·have vr:=hv V
      rcases uca nuq with R|⟨R,m⟩;linarith only[J,D,F,E,B,C,K,hk,lmu,y,A,I,P,V,s,R];linarith only[J,D,F,E,B,C,K,hs,y,I,P,V,s,vr,R,m]
    ·linarith only[J,D,F,E,B,C,K,W,j,x,hs,rv,lmu,y,A,P]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,d,uv,o,uk,ur,ue,yn,ya,ay,cm,rb⟩,N,F,g,j,m,U,n,K,_,E0,t,l,V,R,_,_,x,O0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,A0⟩|⟨E,A0⟩|⟨E,A0⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,I,O,F0⟩|⟨A,I,O⟩|⟨A,I,O⟩|⟨A,I⟩|⟨A,I,O,F0⟩|⟨A,I,O⟩|⟨A,I,O,_⟩|⟨A,I⟩
   ·linarith only[m,t,x,V,n,hg,hw,high.eq,A]
   ·linarith only[m,t,x,V,n,hg,hw,high.eq,A]
   ·linarith only[N,K,m,V,n,F,R,d,o,hg,la,hw,high.eq,A,I,O]
   ·obtain C|C:=step53 r 14;linarith only[N,g,m,V,F,R,l,un,o,hg,ie,la,high.eq,A,I,C];rcases h.uCases with B|⟨B,J,W,Q,B0⟩;rcases h.vCases with D|⟨D,D0,G0,I0,J0,R0⟩;linarith only[N,g,K,U,V,n,F,R,l,E,A,I,C,B,D];linarith only[N,g,K,U,V,n,F,R,l,hg,high.eq,A,I,B,D,D0];linarith only[N,g,K,U,m,V,n,F,R,um,hg,high.eq,A,I,J,W]
   ·linarith only[N,K,U,m,V,F,R,l,d,o,hg,la,high.eq,A,I,F0]
   ·obtain C|C:=step53 r 11;obtain B|B:=h.byR74 5;obtain D|D:=step53 i 0;linarith only[m,x,V,hg,la,high.eq,A,C,B,D];obtain P|P:=step53 r 10;linarith only[m,t,x,V,n,hg,high.eq,A,P];rcases h.uCases with S|⟨S,S0,K0,T0,U0⟩;obtain s|s:=step53 k 9;linarith only[m,t,V,n,A,P,s];linarith only[N,g,K,t,j,F,R,l,E,A,O,D,P,S,s];linarith only[m,t,hg,lm,C,B,K0];linarith only[E0,C,B];rcases h.vCases with B|⟨B,J,W,Q,B0,L0⟩;rcases h.uCases with D|⟨D,D0,G0,I0,J0⟩;obtain P|P:=h.byR74 5;linarith only[K,C,P];obtain S|S:=step53 k 10;linarith only[N,g,m,V,n,F,R,l,ie,E,A,O,D,P,S];linarith only[N,g,U,j,F,R,l,E,A,O,C,B,D,P,S];linarith only[N,g,K,U,m,V,n,F,R,um,hg,high.eq,A,O,D0,G0];obtain D|D:=step53 r 12;linarith only[hg,high.eq,A,J,Q,D];linarith only[N,g,K,U,j,F,R,l,high.eq,E,A,O,B,J,L0,D]
   ·rcases h.vCases with C|⟨C,C0,V0,W0,M0,N0⟩;rcases h.ubv high with ⟨B,J⟩|⟨B,J,W,Q⟩|⟨B,J,W,Q⟩|⟨B,J,W,Q,B0⟩|⟨B,J,W,Q,B0⟩;linarith only[N,E0,U,j,F,R,o,lm,high.eq,high.w2,E,A,I,O,C,J];obtain D|D:=h.byR74 4;linarith only[K,m,t,x,hg,lm,D];obtain P|P:=step53 r 10;linarith only[x,hg,high.eq,J,D,P];obtain S|S:=step53 k 13;linarith only[N,j,F,R,d,high.eq,E,A,I,O,C,B,J,W,P,S];obtain s|s:=step53 p 34;linarith only[N,K,j,F,d,high.eq,E,A,I,O,C,B,W,Q,S,s];linarith only[N,K,U,j,F,d,E,A,I,O,C,B,P,S,s];obtain D|D:=step53 k 13;linarith only[K,lm,high.eq,E,A,C,J,D];obtain P|P:=step53 p 34;obtain S|S:=step53 a 0;linarith only[K,high.eq,E,A,C,W,Q,D,P,S];linarith only[N,K,U,j,F,d,high.eq,E,A,I,O,C,B,Q,D,S];linarith only[N,K,U,x,j,F,d,hg,high.eq,A,I,O,C,B,D,P];linarith only[N,E0,j,F,d,ie,lm,high.eq,E,A,I,O,C,B,J,Q];linarith only[N,E0,j,F,d,ie,lm,high.eq,E,A,I,O,C,B,J,Q];rcases h.ubv high with ⟨B,J⟩|⟨B,J,W,Q⟩|⟨B,J,W,Q⟩|⟨B,J,W,Q,B0⟩|⟨B,J,W,Q,B0⟩;clear * - M0 B;omega;linarith only[N,K,U,j,F,l,high.eq,high.w2,E,A,I,O,C,C0,N0,Q];linarith only[K,U,high.w2,C,C0,W];linarith only[ie,high.w2,C,C0,J];linarith only[ie,high.w2,C,C0,J]
   ·rcases se E A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[N,g,K,j,F,R,l,O0,d,o,lm,high.eq,high.w2,E,A,y7]
    ·linarith only[N,g,K,t,j,F,l,O0,d,o,lm,high.eq,high.w2,E,I,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g,K,U,V,F,R,l,d,o,lm,la,high.eq,high.w2,E,A0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g,K,U,V,F,R,l,d,o,lm,la,high.eq,high.w2,E,A0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g,K,U,V,F,R,l,d,o,cm,lm,la,high.eq,high.w2,A0,y]

theorem uChY:Rules53 .f 16 ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,ezr,kwz,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,d,g,D,O,R,j,l,m,S,U,n,E,o⟩,_,F,I,_,V,J,K,P,_,_,Q,_,N,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩;rcases more (by omega) with C|C;linarith only[I,P,J,V,N,K,F,D,R,S,U,E,hg,A,B,C];linarith only[I,P,J,Q,N,K,F,D,O,E,hg,A,B,C];linarith only[I,J,Q,N,K,F,D,O,E,ie,gr,her,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,S,um,F,d,n,uk,ur,W,yn,ya,ay,s,rb⟩,R,B,_,F0,l,C,D,J,_,_,_,t,E,_,x,_,m,_,G0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨K,N⟩|⟨K,N,g,U⟩|⟨K,N,g,U⟩|⟨K,N,g⟩;rcases nu with A|A;linarith only[R,J,C,l,m,E,D,B,F,n,hg,hs,hL,K,N,A];linarith only[R,J,C,E,D,B,S,F,d,hg,hk,hL,K,N,A];rcases nu with A|A;linarith only[R,J,C,l,m,E,D,B,F,n,hg,hs,K,N,U,A];linarith only[R,J,C,E,D,B,S,F,d,hg,hk,K,N,U,A];rcases nu with A|A;linarith only[R,J,C,l,m,E,D,B,F,n,hg,hs,K,N,U,A];obtain I|I:=h.byR74 3;linarith only[R,J,E,D,B,F,d,hg,ie,hk,K,N,U,A,I];linarith only[R,J,C,E,D,B,F,d,ie,hk,P,N,U,I];linarith only[R,C,x,E,D,B,S,F,W,hk,rv,P,K,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[J,C,l,m,E,D,B,S,F,W,s,hs,lmu,P,y,A]
   ·rcases h.bucket hg with I|⟨I,O⟩|⟨I,O⟩|⟨I,O⟩
    ·clear * - P I;omega
    ·linarith only[J,C,E,D,B,S,F,W,hk,rv,lmu,P,y,A,O]
    ·rcases h.vCases with V|⟨V,B0,C0,D0,E0,o⟩
     ·rcases uca nuq with Q|⟨Q,j⟩;linarith only[J,C,E,D,B,um,F,hk,lmu,y,A,I,O,V,Q];linarith only[C,x,G0,F0,B,S,F,W,hk,y,I,O,V,Q,j]
     ·have vr:=hv V
      rcases uca nuq with Q|⟨Q,j⟩;linarith only[J,C,E,D,B,t,hk,lmu,y,A,I,O,V,o,Q];linarith only[J,C,E,D,B,t,hk,y,I,O,V,o,vr,Q,j]
    ·linarith only[J,C,E,D,B,S,F,W,s,hk,rv,lmu,y,A,O]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,m,um,R,uv,g,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,D,S,V,U,P,d,N,_,B0,n,t,O,_,_,_,l,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,o⟩|⟨B,o⟩|⟨B,o⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,E,I,C0⟩|⟨A,E,I⟩|⟨A,E,I⟩|⟨A,E⟩|⟨A,E,I,C0⟩|⟨A,E,I⟩|⟨A,E,I,_⟩|⟨A,E⟩
   ·linarith only[U,n,l,O,d,hg,hw,high.eq,A]
   ·linarith only[U,n,l,O,d,hg,hw,high.eq,A]
   ·linarith only[J,U,O,d,D,m,R,g,hg,la,hw,high.eq,A,E,I]
   ·obtain F|F:=step53 r 14;linarith only[J,S,U,O,D,m,R,g,hg,ie,la,high.eq,A,E,F];rcases h.uCases with C|⟨C,Q,j,s,x⟩;linarith only[J,S,N,P,O,d,D,t,hg,la,high.eq,A,E,F,C];linarith only[J,S,N,P,U,O,d,D,um,hg,high.eq,A,E,Q,j]
   ·linarith only[J,B0,P,U,O,d,D,R,g,hg,la,high.eq,A,E,C0]
   ·obtain F|F:=h.byR74 5;obtain C|C:=step53 i 0;linarith only[N,U,l,O,hg,la,high.eq,A,F,C];obtain K|K:=step53 r 10;linarith only[U,n,l,O,d,hg,high.eq,A,K];rcases h.uCases with W|⟨W,K0,E0,L0,M0⟩;obtain A0|A0:=step53 k 9;linarith only[U,n,O,d,A,K,A0];linarith only[J,S,N,n,V,D,t,B,A,I,C,K,W,A0];linarith only[N,U,n,O,d,hg,high.eq,A,F,E0];rcases h.vCases with C|⟨C,Q,j,s,x,F0⟩;rcases h.uCases with K|⟨K,G0,H0,N0,O0⟩;obtain W|W:=step53 k 10;linarith only[J,S,U,O,d,D,t,ie,B,A,I,F,K,W];linarith only[J,S,B0,P,V,D,t,B,A,I,F,C,K,W];linarith only[J,S,N,P,U,O,d,D,um,hg,high.eq,A,I,G0,H0];linarith only[J,S,P,V,D,t,ie,high.eq,B,A,I,F,C,Q,F0]
   ·rcases h.vCases with F|⟨F,I0,P0,Q0,R0,J0⟩;rcases h.ubv high with ⟨C,Q⟩|⟨C,Q,j,s⟩|⟨C,Q,j,s⟩|⟨C,Q,j,s,x⟩|⟨C,Q,j,s,x⟩;linarith only[J,N,P,l,V,D,g,lm,high.eq,B,A,E,I,F,C];obtain K|K:=step53 k 13;obtain W|W:=step53 r 10;linarith only[U,n,l,hg,lm,high.eq,Q,W];linarith only[J,V,D,R,high.eq,B,A,E,I,F,C,Q,j,K,W];linarith only[J,N,P,l,V,D,R,high.eq,B,A,E,I,F,C,K];obtain K|K:=step53 k 13;linarith only[N,lm,high.eq,B,A,F,Q,K];linarith only[J,N,P,l,V,D,R,high.eq,B,A,E,I,F,C,K];linarith only[J,B0,V,D,R,ie,lm,high.eq,B,A,E,I,F,C,Q];linarith only[J,B0,V,D,R,ie,lm,high.eq,B,A,E,I,F,C,Q];linarith only[J,N,P,V,D,t,high.eq,high.w2,B,A,E,I,F,I0,J0]
   ·rcases se B A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[J,S,N,P,V,D,m,R,g,lm,high.eq,high.w2,B,A,y7]
    ·linarith only[J,S,N,P,V,D,m,R,g,lm,high.eq,high.w2,B,E,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,N,P,O,D,m,R,g,lm,la,high.eq,high.w2,B,o,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,N,P,O,D,m,R,g,lm,la,high.eq,high.w2,B,o,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,N,P,O,D,m,R,g,lm,la,high.eq,high.w2,B,o,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof

end ProofsH16PassF367

section ProofsH16PassP367
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgO:Rules53 .p 16 ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,N,um,R,uv,av,V,n,ue,F,ya,S,cm,o⟩,D,K,J,_,g,E,s,j,_,O,t,I,x,Q,l,W,_,A0,m,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,P,U⟩|⟨A,B,P,U,d⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩;linarith only[D,E,l,m,K,Q,I,N,F,ezr,kz,A,B,U];linarith only[D,E,l,m,Q,I,N,F,ezr,kz,A,B,U,d];rcases h.zero67 with C|C|C|⟨C,f⟩|C|C|C;linarith only[D,J,O,E,K,Q,N,F,ezr,erz,hz.hw,A,B,C];linarith only[D,J,O,E,t,K,W,I,A0,N,S,ezr,A,B,C];linarith only[D,J,O,E,g,K,W,I,n,F,S,erz,A,B,C];linarith only[D,J,O,E,K,W,I,N,F,ezr,erz,hz.hw,A,B,f];linarith only[D,J,O,E,K,I,N,F,ezr,erz,az,hz.hw,A,B,C];linarith only[D,J,O,E,K,I,N,F,S,ezr,erz,hz.hw,A,B,C];linarith only[D,J,O,E,K,I,N,F,S,ezr,erz,hz.hw,A,B,C];linarith only[D,J,O,E,Q,I,N,F,ezr,erz,hz.hw,A,B,P];linarith only[D,J,O,E,K,I,R,F,o,ezr,erz,hz.hw,A,B];linarith only[D,J,j,E,K,Q,I,R,V,F,kz,kwz,A,P];linarith only[D,J,j,E,Q,I,R,V,F,kz,kwz,A,B,P];obtain C|C:=h.byR74 3;linarith only[g,ez,kwz,A,C];linarith only[D,J,E,x,s,K,Q,I,R,V,F,kz,A,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,f,t,g,m,C,n,x,ue,U,ya,d,R,rb⟩,o,D,N,_,j,E,S,J,_,_,Q,F,K,I,_,_,l,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨O,B⟩|⟨O,B,V⟩|⟨O,B,V⟩|⟨O,B⟩;rcases hf with A|A;linarith only[N,J,E,Q,K,S,D,I,F,g,C,n,d,R,hg,B,A];linarith only[N,J,E,j,l,K,S,D,I,F,C,U,R,hg,O,B,A];rcases hf with A|A;linarith only[N,J,E,Q,K,S,D,I,F,g,C,d,R,hg,B,V,A];linarith only[N,J,E,j,l,K,S,D,I,F,C,U,R,hg,B,V,A];rcases hf with A|A;linarith only[J,E,Q,K,S,D,I,F,g,C,d,R,hg,O,B,V,A];linarith only[E,K,S,D,I,F,f,C,U,R,hg,ef,her,O,B,V,A];rcases hf with A|A;linarith only[N,J,E,Q,K,S,D,I,F,g,C,d,R,hg,ef,B,A];rcases h.bucket hg with P|⟨P,W⟩|⟨P,W⟩|⟨P,W⟩;linarith only[o,N,J,E,Q,D,I,F,m,C,d,her,hw,O,B,P];linarith only[N,J,E,Q,K,D,I,F,f,C,U,ef,hw,B,A,P,W];linarith only[N,J,E,Q,K,D,I,F,f,C,U,ef,hw,B,A,P,W];linarith only[N,J,E,Q,K,D,I,F,f,C,U,ef,hw,B,A,P,W]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨o,s,t,U,x,O,m,ur,j,Q,ya,f,l,rb⟩,P,D,_,_,W,E,F,N,_,_,g,I,J,K,_,_,d,_,n,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,V,S⟩|⟨B,C,V,S⟩|⟨B,C,V⟩;rcases nu with A|A;linarith only[P,N,E,W,d,J,F,D,K,I,O,Q,hg,hk,hL,B,C,A];linarith only[P,N,E,g,J,F,D,K,I,U,O,f,hg,hk,hL,B,C,A];rcases nu with A|A;linarith only[P,N,E,W,d,J,F,D,K,I,O,Q,hg,hk,B,C,S,A];linarith only[P,N,E,g,J,F,D,K,I,U,O,f,hg,hk,B,C,S,A];rcases nu with A|A;linarith only[P,N,E,W,d,J,F,D,K,I,O,Q,hg,hk,B,C,S,A];linarith only[P,N,E,g,J,F,D,K,I,U,O,f,hg,hk,B,C,S,A];linarith only[P,E,n,J,F,D,K,I,m,j,Q,hk,rv,R,B,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[N,E,W,d,J,F,D,K,I,O,Q,l,hk,hL,lmu,R,y,A];linarith only[N,E,J,F,D,K,I,U,j,Q,l,hs,rv,lmu,R,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,m,uv,s,uk,ur,ue,N,ya,t,cm,rb⟩,S,E,J,_,V,U,R,I,_,H0,A0,g,K,P,_,_,l,L0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,n⟩|⟨C,n⟩|⟨C,n⟩
  ·specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,Q,j,D0⟩|⟨B,Q,j⟩|⟨B,Q,j⟩|⟨B,Q⟩|⟨B,Q,j,D0⟩|⟨B,Q,j⟩|⟨B,Q,j,_⟩|⟨B,Q⟩
   ·linarith only[V,A0,l,K,R,hg,hw,high.eq,B]
   ·linarith only[V,A0,l,K,R,hg,hw,high.eq,B]
   ·linarith only[S,I,V,K,R,E,P,g,m,s,N,hg,la,high.eq,B,Q,j]
   ·obtain D|D:=h.byR74 6;linarith only[I,V,A0,l,K,R,hg,high.eq,B,D];rcases h.uCases with A|⟨A,F,d,f,C0⟩;obtain O|O:=step53 k 8;linarith only[S,J,V,K,R,E,P,g,t,ie,high.eq,C,B,Q,D,A,O];linarith only[S,J,I,U,K,R,E,P,g,N,hg,la,high.eq,B,Q,A,O];linarith only[S,J,I,U,V,K,R,E,P,um,t,hg,high.eq,B,Q,F,d]
   ·obtain D|D:=h.byR74 5;linarith only[I,V,A0,l,K,R,hg,high.eq,B,D];rcases h.uCases with A|⟨A,F,d,f,C0⟩;obtain O|O:=step53 r 12;linarith only[V,l,K,R,hg,ie,high.eq,B,D,O];obtain W|W:=step53 w 19;linarith only[S,I,U,K,E,P,g,N,hg,la,high.eq,B,Q,D0,A,O,W];linarith only[S,I,V,K,R,E,P,g,N,C,B,Q,D0,A,O,W];linarith only[S,I,U,V,K,R,E,P,um,t,hg,high.eq,B,Q,D0,F,d]
   ·obtain D|D:=step53 r 10;linarith only[V,A0,l,K,R,hg,high.eq,B,D];rcases h.uCases with A|⟨A,F,d,f,C0⟩;obtain O|O:=step53 w 21;obtain W|W:=h.byR74 5;obtain o|o:=step53 i 0;linarith only[I,V,l,K,hg,la,high.eq,B,W,o];linarith only[S,J,I,A0,E,P,g,N,C,B,j,D,A,O,o];rcases h.vCases with o|⟨o,M0,P0,Q0,R0,S0⟩;linarith only[S,J,H0,U,E,P,g,N,C,B,j,A,O,W,o];linarith only[S,J,U,E,P,g,N,ie,high.eq,C,B,j,A,W,o,M0];rcases h.ueM high with ⟨W,E0⟩|W|⟨W,E0,F0,N0⟩|⟨W,E0,F0,N0⟩;linarith only[S,J,I,V,A0,K,R,E,P,t,high.eq,C,B,j,A,O,W];linarith only[V,A0,K,R,high.eq,C,B,O,W];obtain o|o:=h.byR74 5;linarith only[I,V,A0,hg,high.eq,E0,F0,o];linarith only[S,J,U,V,K,R,E,P,g,t,high.eq,C,B,j,A,O,o];linarith only[S,J,I,V,K,R,E,P,g,t,hg,high.eq,B,j,A,O,F0];linarith only[S,J,I,U,V,K,R,E,P,um,t,hg,high.eq,B,j,F,d]
   ·linarith only[S,I,U,E,P,m,s,N,t,lm,high.eq,high.w2,C,B,Q,j]
   ·rcases se C B with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with D|⟨D,x,J0,K0,G0,B0⟩;rcases h.ubv high with ⟨A,F⟩|⟨A,F,d,f⟩|⟨A,F,d,f⟩|⟨A,F,d,f,C0⟩|⟨A,F,d,f,C0⟩;linarith only[S,J,H0,U,E,s,N,lm,high.eq,high.w2,C,B,Q,D,A,F];obtain O|O:=step53 k 17;obtain W|W:=step53 r 10;linarith only[V,A0,l,hg,lm,high.eq,F,W];linarith only[S,J,E,m,N,high.eq,C,B,Q,D,A,F,d,f,O,W];linarith only[S,J,I,U,l,E,m,N,high.eq,C,Q,eq7,D,A,f,O];obtain O|O:=step53 k 17;linarith only[I,lm,high.eq,C,B,D,F,O];linarith only[S,J,I,U,l,E,m,N,high.eq,C,Q,eq7,D,A,f,O];linarith only[S,J,H0,E,m,t,ie,lm,high.eq,C,B,Q,D,A,F,f];linarith only[S,J,H0,E,m,t,ie,lm,high.eq,C,B,Q,D,A,F,f];rcases h.ubv high with ⟨A,F⟩|⟨A,F,d,f⟩|⟨A,F,d,f⟩|⟨A,F,d,f,C0⟩|⟨A,F,d,f,C0⟩;clear * - G0 A;omega;linarith only[S,J,I,U,E,g,N,high.eq,high.w2,C,B,Q,D,x,B0,f];linarith only[I,U,high.w2,D,x,d];linarith only[ie,high.w2,D,x,F];linarith only[ie,high.w2,D,x,F]
    ·linarith only[S,J,I,U,E,L0,m,s,N,t,lm,high.eq,high.w2,C,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with D|⟨D,x,J0,K0,G0,B0⟩;rcases hb2 C with A|⟨A,F⟩|A;linarith only[J,I,V,l,K,R,E,P,m,s,N,la,high.eq,C,n,y,A];linarith only[I,V,l,K,R,E,P,m,s,N,la,high.eq,C,n,y,A,F];linarith only[J,I,U,l,E,P,g,s,N,lm,high.eq,C,n,y,D,A];linarith only[J,I,U,K,R,E,P,g,N,high.eq,high.w2,C,n,y,D,x,B0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with D|⟨D,x,J0,K0,G0,B0⟩;rcases hb3 C with A|⟨A,F,d⟩|A;linarith only[J,I,V,l,K,R,E,P,m,s,N,la,high.eq,C,n,y,A];linarith only[U,K,R,E,P,g,m,s,N,lm,la,high.eq,C,n,y,D,F];linarith only[J,U,l,E,P,L0,m,s,N,lm,high.eq,C,n,y,D,A];rcases hb3 C with A|⟨A,F,d⟩|A;linarith only[J,I,U,K,R,E,P,g,N,high.eq,C,n,y,D,x,B0,A];linarith only[I,U,E,P,g,N,high.eq,high.w2,C,n,y,D,x,B0,A,F];linarith only[J,I,U,E,g,L0,N,high.eq,high.w2,C,n,y,D,x,B0,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,I,U,K,R,E,P,m,s,N,cm,lm,la,high.eq,high.w2,n,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof
end ProofsH16PassP367
