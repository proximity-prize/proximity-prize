import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000






end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uBXx:Rules53 .f 512 ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b4:=h.q.hc
  have b5:=h.bi
  have b6:=h.cz
  have b7:=h.q.hL
  have b8:=h.q.hr
  have b9:=h.q.hv.1
  have c0:=h.q.hv.2
  have c1:=h.q.he.1
  have c2:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[b4,h.q.hi,b5,b6,h.pay.pos,c2,un,ue,ezr,erz,kz,t0,l0,y0]
  ·rcases h.noGPay with J|⟨J,W⟩|J
   ·linarith only[c1,b9,c0,h.b0,h.so,az,hz.hw,t0,J]
   ·rcases h.cash67 with F|⟨F,Q⟩;linarith only[J,F];linarith only[b4,b7,c1,b9,b8,b5,b6,h.pay.floor,ez,ezr,erz,az,t0,y0,Q]
   ·rcases h.ucJ with ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,B,V⟩|⟨F,Q,B,V⟩|⟨F,Q,B,V⟩|⟨F,Q,B,V⟩|⟨F,Q,B,V⟩;rcases h.cash67 with D|⟨D,j⟩;linarith only[F,D];linarith only[b4,b7,b9,b8,b5,b6,ez,ezr,erz,az,hz.hw,t0,y0,J,j];linarith only[b4,b7,h.q.he.2,b9,b5,b6,h.limit,c2,un,ez,ezr,t0,y0,J,Q];rcases h.ucM with D|D|D|D|⟨D,j⟩|D|D|D;linarith only[F,D];linarith only[Q,D];linarith only[b4,b7,b9,b8,b5,b6,re,ut,ez,erz,t0,y0,F,V,D];linarith only[b4,b7,c1,b9,c0,b8,b5,b6,h.limit,ut,erz,t0,y0,F,D];linarith only[b4,b7,b9,c0,b5,b6,h.limit,c2,un,ezr,erz,hz.hw,t0,y0,j];linarith only[b4,b7,c1,c0,b5,b6,c2,un,ezr,erz,hz.hw,t0,y0,B,D];linarith only[b4,b7,b9,c0,b5,b6,h.limit,c2,un,ezr,erz,hz.hw,t0,y0,D];linarith only[b4,b7,b9,c0,b5,b6,h.limit,c2,un,ezr,erz,hz.hw,t0,y0,D];rcases h.zero66 with D|D|D|D;linarith only[F,D];linarith only[Q,D];rcases h.ufO F Q with ⟨I,alignedPay⟩|⟨⟨I,l⟩,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩;rcases alignedPay with U|U;linarith only[b4,b7,c1,b8,b5,b6,ut,erz,hz.hw,t0,y0,F,V,I,U];linarith only[b4,b7,c1,c0,b8,b5,b6,h.limit,ut,erz,hz.hw,t0,y0,F,U];rcases alignedPay with U|⟨U,a6⟩;linarith only[b4,b7,b8,b5,b6,ut,ezr,erz,t0,y0,F,V,D,l,U];linarith only[b4,b7,c0,b8,b5,b6,h.limit,ut,ezr,erz,t0,y0,F,D,a6];linarith only[b4,b7,c0,b8,b5,b6,ut,ezr,erz,t0,y0,F,V,D,I];rcases alignedPay with U|U;linarith only[b4,b7,b8,b5,b6,ut,ezr,erz,t0,y0,F,V,D,I,U];linarith only[b4,b7,c0,b8,b5,b6,h.limit,ut,ezr,erz,t0,y0,F,D,U];rcases alignedPay with U|U;linarith only[b4,b7,b8,b5,b6,ut,ezr,erz,t0,y0,F,V,D,I,U];linarith only[b4,b7,b9,c0,b8,b5,b6,h.limit,ut,erz,t0,y0,F,D,U];rcases h.zero67 with I|I|I|⟨I,l⟩|I|I|I;linarith only[F,I];linarith only[Q,I];linarith only[b4,b7,c1,h.q.hi,b8,b5,b6,ut,erz,t0,y0,F,V,D,I];linarith only[b4,b7,b9,b5,b6,c2,un,ezr,erz,hz.hw,t0,y0,D,I,l];linarith only[b4,b7,b9,b5,b6,c2,un,ezr,erz,hz.hw,t0,y0,V,D,I];linarith only[b4,b7,b9,b5,b6,c2,un,ezr,erz,hz.hw,t0,y0,V,D,I];linarith only[b4,b7,b9,b5,b6,c2,un,ezr,erz,hz.hw,t0,y0,B,D,I];linarith only[b4,b7,b9,b8,b5,b6,re,ut,ez,erz,t0,y0,F,B,V];rcases h.ufO F Q with ⟨D,alignedPay⟩|⟨⟨D,j⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with I|I;linarith only[b4,b7,c1,b9,b8,b5,b6,ut,erz,t0,y0,F,V,D,I];linarith only[b4,b7,c1,b5,b6,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,F,I];rcases alignedPay with I|⟨I,l⟩;linarith only[b4,b7,b9,b8,b5,b6,ut,ezr,erz,t0,y0,F,D,j,I];linarith only[b4,b7,b9,b8,b5,b6,h.limit,ut,ez,ezr,erz,t0,y0,F,l];linarith only[b4,b7,c0,b8,b5,b6,ut,ez,ezr,erz,t0,y0,F,V,D];rcases alignedPay with I|I;linarith only[b4,b7,b9,b8,b5,b6,ut,ezr,erz,t0,y0,F,V,D,I];linarith only[b4,b7,b9,c0,b8,b5,b6,h.limit,ut,ezr,erz,t0,y0,F,I];rcases alignedPay with I|I;linarith only[b4,b7,b9,b8,b5,b6,ut,ezr,erz,t0,y0,F,V,D,I];linarith only[b4,b7,b9,c0,b8,b5,b6,h.limit,ut,ez,erz,t0,y0,F,I];rcases h.ufO F Q with ⟨D,alignedPay⟩|⟨⟨D,j⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with I|I;linarith only[b4,b7,c1,b9,b8,b5,b6,ut,erz,t0,y0,F,V,D,I];linarith only[b4,b7,c1,b5,b6,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,F,I];rcases alignedPay with I|⟨I,l⟩;linarith only[b4,b7,b9,b8,b5,b6,ut,ezr,erz,t0,y0,F,V,j,I];linarith only[b4,b7,b9,c0,b8,b5,b6,h.limit,ut,ezr,erz,t0,y0,F,l];linarith only[b4,b7,b9,c0,b8,b5,b6,ut,ez,erz,t0,y0,F,V,D];rcases alignedPay with I|I;linarith only[b4,b7,b9,b8,b5,b6,ut,ezr,erz,t0,y0,F,V,D,I];linarith only[b4,b7,b9,c0,b8,b5,b6,h.limit,ut,ezr,erz,t0,y0,F,I];rcases alignedPay with I|I;linarith only[b4,b7,b9,b8,b5,b6,ut,ezr,erz,t0,y0,F,V,D,I];linarith only[b4,b7,b9,c0,b8,b5,b6,h.limit,ut,ez,erz,t0,y0,F,I]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   linarith only[b4,b7,h.q.hi,b5,b6,h.pay.pos,um,ut,uv,uk,ez,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b4:=h.q.hL
  have b5:=h.q.he.1
  have b8:=h.pay.pos
  have b9:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨a0,o⟩|⟨a0,o⟩;rcases h.fix with J|⟨J,W,a5⟩;rcases hf with F|F;rcases more (by omega) with D|D;linarith only[b4,b5,b9,h.q.ha,h.b0,h.so,h.cz,b8,ut,cm,hg,ie,o,J,F,D];linarith only[b4,b5,b9,h.bi,h.so,h.cz,b8,ut,cm,hg,ie,a0,o,J,D];rcases more (by omega) with D|D;linarith only[b4,b5,b9,h.q.ha,h.b0,h.so,h.cz,b8,ut,cm,hg,ie,a0,o,J,D];linarith only[b4,b5,b9,h.bi,h.so,h.cz,b8,ut,cm,hg,ie,a0,o,J,D];rcases h.cash67 with F|⟨F,Q⟩;linarith only[J,F];rcases hf with D|D;rcases more (by omega) with I|I;linarith only[b4,b5,b9,h.q.ha,h.b0,h.so,h.cz,b8,av,cm,hg,o,J,W,D,I];linarith only[b4,b5,h.bi,h.so,h.cz,b8,um,cm,hg,ie,a0,o,J,W,I];rcases more (by omega) with I|I;linarith only[b4,b5,b9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,b8,av,cm,hg,a0,o,J,I];linarith only[b4,b5,h.bi,h.so,h.cz,b8,um,cm,hg,ie,a0,o,J,W,I];linarith only[b4,b5,b9,h.bi,h.so,h.cz,b8,um,ut,cm,hg,ie,gr,a0,o]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b4:=h.q.he.1
  have b5:=h.q.hi
  have b6:=h.cz
  have b7:=h.pay.pos
  have b9:=h.pay.pole.1
  have c1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨K,O⟩|⟨K,O,S,a1⟩|⟨K,O,S,a1⟩|⟨K,O,S⟩;rcases nu with J|J;linarith only[c1,b4,b5,h.q.hv.1,h.q.ha,h.b0,h.so,b6,b7,b9,av,hg,hk,hL,K,O,J];linarith only[c1,b4,b5,h.bi,h.so,b6,b7,um,ut,hg,ie,hk,hL,K,O,J];rcases nu with J|J;linarith only[c1,b4,b5,h.q.hv.1,h.q.ha,h.b0,h.so,b6,b7,b9,av,hg,hk,K,O,a1,J];linarith only[c1,b4,b5,h.bi,h.so,b6,b7,um,ut,hg,ie,hk,K,O,a1,J];rcases nu with J|J;linarith only[c1,b4,b5,h.q.hv.1,h.q.ha,h.b0,h.so,b6,b7,b9,av,hg,hk,K,O,a1,J];linarith only[c1,b4,b5,h.bi,h.so,b6,b7,um,ut,hg,ie,hk,K,O,a1,J];linarith only[c1,b4,b5,h.q.hr,h.q.hs,h.bi,b6,b7,b9,ue,ie,hk,N,K,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with J|J;linarith only[b4,b5,h.q.ha,h.so,b6,b7,b9,av,ur,cm,ie,hk,hs,lmu,N,y,J];rcases uca nuq with F|⟨F,Q⟩;linarith only[b4,b5,h.bi,h.so,b6,b7,ut,uv,cm,ie,hk,lmu,N,y,J,F];rcases h.bucket hg with D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩;linarith only[N,D];linarith only[b4,b5,h.q.hr,h.q.hs,h.bi,b6,b7,b9,ue,ie,hk,N,y,F,Q,j];linarith only[b4,b5,h.q.hr,h.q.hs,h.bi,b6,b7,b9,ue,ie,hk,y,F,Q,D,j];linarith only[b4,b5,h.q.hs,h.bi,b6,b7,b9,uk,ue,cm,ie,hk,y,J,F,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b4:=h.cz
  have b5:=h.q.hc
  have b6:=h.bi
  have b7:=h.q.hv.1
  have b8:=h.q.he.1
  have b9:=h.so
  have c0:=h.q.hi
  have c1:=h.b0
  have c2:=h.pay.pos
  have c3:=h.q.hL
  have c4:=h.q.ha
  have c5:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with N|⟨N,a4⟩|⟨N,a4⟩|⟨N,a4⟩
  ·specialize one N
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨K,O,S,a1⟩|⟨K,O,S⟩|⟨K,O,S⟩|⟨K,O⟩|⟨K,O,S,a1⟩|⟨K,O,S⟩|⟨K,O,S,_⟩|⟨K,O⟩
   ·linarith only[b7,h.q.hv.2,c4,c1,b9,hg,hw,high.eq,K]
   ·linarith only[b7,h.q.hv.2,c4,c1,b9,hg,hw,high.eq,K]
   ·linarith only[b5,b7,c4,c1,b9,b4,c2,c5,av,hg,ie,hw,high.eq,K,O,S]
   ·obtain J|J:=h.byR74 230;obtain F|F:=step53 r 460;linarith only[b7,h.q.hv.2,c4,c1,b9,hg,high.eq,K,F];linarith only[b5,c3,b7,c4,c1,b4,c2,ut,av,hg,la,high.eq,K,O,J,F];rcases h.uCases with F|⟨F,Q,B,V,a9⟩;linarith only[b5,c3,b8,c0,b6,b9,b4,c2,c5,ie,N,K,O,J,F];obtain D|D:=step53 r 462;linarith only[b7,c1,b9,hg,ie,high.eq,K,J,B,D];linarith only[b5,c3,b8,c0,b6,b9,b4,c2,uv,N,K,O,F,Q,D]
   ·linarith only[b5,b8,c0,b7,c4,c1,b9,b4,c2,c5,av,hg,high.eq,K,O,a1]
   ·obtain J|J:=step53 r 358;obtain F|F:=h.byR74 178;linarith only[h.q.he.2,b7,h.q.hv.2,c4,c1,b9,hg,high.eq,K,F];linarith only[b7,c4,c1,b9,hg,ie,high.eq,K,J,F];rcases h.uCases with F|⟨F,Q,B,V,a9⟩;obtain D|D:=h.byR74 179;rcases h.vCases with I|⟨I,l,a7,a8,b1,b3⟩;linarith only[b5,c3,c0,c1,b4,c2,c5,la,high.eq,N,K,S,J,F,D,I];linarith only[h.q.he.2,hg,high.eq,K,D,l,a8];obtain I|I:=step53 w 666;linarith only[b5,c3,c0,b7,b6,b4,c2,c5,ie,N,K,S,F,D,I];linarith only[b5,c3,b8,b7,c1,b9,b4,c2,c5,ie,N,K,S,F,I];obtain D|D:=step53 k 333;obtain I|I:=step53 e 0;linarith only[b7,c1,b9,hg,ie,high.eq,K,B,D,I];linarith only[b5,c3,b7,c1,b9,b4,c2,um,hg,high.eq,K,S,Q,B,D,I];rcases h.fix with I|⟨I,l,a7⟩;linarith only[Q,I];rcases h.cash67 with U|⟨U,a6⟩;linarith only[Q,U];obtain s|s:=step53 r 360;linarith only[hg,high.eq,K,B,D,s];linarith only[b5,c3,b8,c0,b6,b4,c2,um,high.eq,N,K,S,D,l,a6,s]
   ·rcases h.ubv high with ⟨J,W⟩|⟨J,W,a5,a2⟩|⟨J,W,a5,a2⟩|⟨J,W,a5,a2,b2⟩|⟨J,W,a5,a2,b2⟩;rcases h.cash67 with F|⟨F,Q⟩;linarith only[J,F];obtain D|D:=h.byR74 170;linarith only[b5,b7,c4,b6,b4,h.pay.floor,av,ie,lm,high.w2,N,K,O,S,Q,D];rcases h.uCases with I|⟨I,l,a7,a8,b1⟩;obtain U|U:=h.byT74 170;obtain s|s:=step53 p 658;obtain a3|a3:=step53 a 1;linarith only[b8,c0,un,high.eq,N,K,Q,D,U,s,a3];linarith only[b5,b8,c0,b6,b4,ie,lm,high.eq,N,K,O,S,Q,I,U,a3];obtain a3|a3:=step53 k 426;linarith only[b5,b7,b6,b4,ie,high.eq,high.w5,N,K,O,S,Q,D,I,U,a3];linarith only[b5,b8,c0,b6,b4,ie,high.eq,N,K,O,S,Q,D,I,U,a3];obtain s|s:=step53 k 426;linarith only[b5,b7,b6,b4,h.pay.floor,ie,lm,high.eq,N,K,O,S,Q,D,I,s];linarith only[b5,b8,c0,b6,b4,h.pay.floor,ie,high.eq,N,K,O,S,Q,D,I,s];obtain U|U:=h.byR74 171;linarith only[b5,b6,b4,h.pay.floor,um,uv,ie,lm,high.eq,N,K,O,S,Q,a7,U];linarith only[b5,b8,c0,b6,b4,h.pay.floor,uv,high.eq,high.w5,N,K,O,S,Q,I,U];obtain F|F:=h.byR74 170;linarith only[b5,b7,c4,b6,b4,ut,ie,lm,high.w2,N,K,O,S,J,a2,F];linarith only[b5,b8,c0,b6,b4,ut,ie,high.eq,N,K,O,S,J,W,a2,F];linarith only[b5,c0,b6,b4,ut,ie,lm,high.w2,high.w5,N,K,O,S,J,W,a2];linarith only[b5,b8,b7,b6,b4,ut,ie,lm,high.eq,N,K,O,S,J,W,a2];linarith only[b5,b8,b7,b6,b4,ut,ie,lm,high.eq,N,K,O,S,J,W,a2]
   ·rcases se N K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[b5,c3,b8,b7,b6,b4,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,N,K,y7]
    ·linarith only[b5,c3,b8,b7,b6,b4,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,N,O,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[c3,b8,c0,b6,b9,b4,c2,c5,un,av,ie,lm,high.eq,N,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[c3,b8,c0,b6,b9,b4,c2,c5,un,av,ie,lm,high.eq,N,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[c3,b8,c0,c4,b6,b9,b4,c2,c5,av,ie,lm,high.eq,N,a4,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
