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
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uBh6:Rules53 .a 1024 ⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.bi
  have f0:=h.q.hL
  have g0:=h.cz
  have g1:=h.q.hX
  have g2:=h.q.hv.1
  have g3:=h.q.hr
  have g4:=h.q.hi
  have g5:=h.q.he.1
  have g6:=h.pay.pos
  have g7:=h.pay.pole.1
  have g8:=h.q.hv.2
  have h0:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨N,O,a4,c4⟩|⟨N,O,a4,c4,d4⟩|⟨N,O⟩|⟨N,O,a4⟩|⟨N,O⟩|⟨N,O,a4⟩|⟨N,O,a4⟩|⟨N,O⟩
  ·linarith only[e8,g4,e9,h.so,g0,g6,g7,un,ue,ezr,erz,N,O,a4,c4]
  ·linarith only[e8,g4,e9,h.so,g6,g7,un,ue,ezr,erz,N,O,a4,c4,d4]
  ·rcases h.noGPay with F|⟨F,b4⟩|F;linarith only[g5,g2,g8,h.b0,h.so,az,hz.hw,N,F];rcases h.cash67 with I|⟨I,Q⟩;linarith only[F,I];linarith only[e8,f0,g1,g2,g3,e9,g0,h.pay.floor,ue,ezr,erz,az,hz.hw,N,O,Q];rcases h.ucJ with ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,a5,a6⟩|⟨I,Q,a5,a6⟩|⟨I,Q,a5,a6⟩|⟨I,Q,a5,a6⟩|⟨I,Q,a5,a6⟩;rcases h.cash67 with D|⟨D,a3⟩;linarith only[I,D];linarith only[e8,f0,g1,g2,g3,e9,g0,ez,ezr,erz,az,hz.hw,N,O,F,a3];linarith only[e8,f0,g1,h0,g4,e9,g0,h.limit,g7,un,ez,ezr,N,O,F,Q];rcases h.ucM with D|D|D|D|⟨D,a3⟩|D|D|D;linarith only[I,D];linarith only[Q,D];linarith only[e8,f0,g1,g5,g4,g2,g3,e9,g0,ut,erz,N,O,I,a6,D];linarith only[e8,f0,g1,g5,g2,g8,g3,e9,g0,h.limit,ut,erz,N,O,I,D];linarith only[e8,f0,g1,g5,g2,e9,g0,h.limit,g7,un,ezr,erz,N,O,D,a3];linarith only[e8,f0,g1,g5,g2,g8,e9,g0,ut,ezr,erz,N,O,I,a5,D];linarith only[e8,f0,g1,g5,g2,g8,e9,g0,h.limit,g7,un,ezr,erz,N,O,D];linarith only[e8,f0,g1,g5,g2,g8,e9,g0,h.limit,g7,un,ezr,erz,N,O,D];rcases h.zero66 with D|D|D|D;linarith only[I,D];linarith only[Q,D];rcases h.ufO I Q with ⟨J,alignedPay⟩|⟨⟨J,a0⟩,alignedPay⟩|⟨J,alignedPay⟩|⟨J,alignedPay⟩|⟨J,alignedPay⟩;rcases alignedPay with K|K;linarith only[e8,f0,g1,g5,g4,g3,e9,g0,ut,erz,hz.hw,N,O,I,J,K];linarith only[e8,f0,g1,g5,g8,g3,e9,g0,h.limit,ut,erz,hz.hw,N,O,I,K];rcases alignedPay with K|⟨K,S⟩;linarith only[e8,f0,g1,g4,g3,e9,g0,ut,ezr,erz,N,O,I,D,a0,K];linarith only[e8,f0,g1,g3,e9,g0,h.limit,ut,ezr,erz,N,O,I,D,K,S];linarith only[e8,f0,g1,g4,g3,e9,g0,ut,ezr,erz,N,O,I,a6,D,J];rcases alignedPay with K|K;linarith only[e8,f0,g1,g4,g3,e9,g0,ut,ezr,erz,N,O,I,D,J,K];linarith only[e8,f0,g1,g8,g3,e9,g0,h.limit,ut,ezr,erz,N,O,I,D,K];linarith only[e8,f0,g1,g5,g2,g8,g3,e9,g0,h.limit,ut,erz,N,O,I,J];rcases h.zero67 with J|J|J|⟨J,a0⟩|J|J|J;linarith only[I,J];linarith only[Q,J];linarith only[e8,f0,g1,g4,g2,e9,g0,g7,un,ezr,erz,N,O,a6,D,J];linarith only[e8,f0,g1,g4,g2,g3,e9,g0,ut,ezr,erz,N,O,I,D,a0];linarith only[e8,f0,g1,g2,g3,h.q.ha,e9,g0,re,ut,erz,N,O,I,a6,J];linarith only[e8,f0,g1,g4,g2,g3,e9,g0,ut,ezr,erz,N,O,I,D,J];linarith only[e8,f0,g1,g5,g2,g3,e9,g0,ut,erz,N,O,I,a5,D,J];linarith only[e8,f0,g1,g2,g3,e9,g0,re,ut,ez,erz,N,O,I,a5,a6];rcases h.ufO I Q with ⟨D,alignedPay⟩|⟨⟨D,a3⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with J|J;linarith only[e8,f0,g1,g5,g4,g2,g3,e9,g0,ut,erz,N,O,I,D,J];linarith only[e8,f0,g1,g5,g2,g3,e9,g0,h.limit,ut,ez,erz,N,O,I,J];rcases alignedPay with J|⟨J,a0⟩;linarith only[e8,f0,g1,g4,g2,g3,e9,g0,ut,ezr,erz,N,O,I,a3,J];linarith only[e8,f0,g1,g2,g3,e9,g0,h.limit,ut,ez,ezr,erz,N,O,I,a0];linarith only[e8,f0,g1,g5,g2,g3,e9,g0,ut,ez,erz,N,O,I,a6,D];rcases alignedPay with J|J;linarith only[e8,f0,g1,g4,g2,g3,e9,g0,ut,ezr,erz,N,O,I,D,J];linarith only[e8,f0,g1,g5,g3,e9,g0,h.limit,ut,ez,ezr,erz,N,O,I,J];linarith only[e8,f0,g1,g5,g2,g3,e9,g0,h.limit,ut,ez,erz,N,O,I,D];rcases h.ufO I Q with ⟨D,alignedPay⟩|⟨⟨D,a3⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with J|J;linarith only[e8,f0,g1,g5,g4,g2,g3,e9,g0,ut,erz,N,O,I,D,J];linarith only[e8,f0,g1,g5,g2,g3,e9,g0,h.limit,ut,ez,erz,N,O,I,J];rcases alignedPay with J|⟨J,a0⟩;linarith only[e8,f0,g1,g4,g2,g3,e9,g0,ut,ezr,erz,N,O,I,a3,J];linarith only[e8,f0,g1,g2,g3,e9,g0,h.limit,ut,ez,ezr,erz,N,O,I,a0];linarith only[e8,f0,g1,g5,g2,g3,e9,g0,ut,ez,erz,N,O,I,a6,D];rcases alignedPay with J|J;linarith only[e8,f0,g1,g4,g2,g3,e9,g0,ut,ezr,erz,N,O,I,D,J];linarith only[e8,f0,g1,g5,g3,e9,g0,h.limit,ut,ez,ezr,erz,N,O,I,J];linarith only[e8,f0,g1,g5,g2,g3,e9,g0,h.limit,ut,ez,erz,N,O,I,D]
  ·linarith only[e8,f0,g1,g2,e9,h.pay.floor,re,rb,ez,ezr,erz,az,hz.hw,N,O,a4]
  ·linarith only[e8,f0,g1,g2,e9,g0,h.pay.floor,re,rb,ez,ezr,erz,az,hz.hw,N,O]
  ·rcases h.fix with F|⟨F,b4,b8⟩
   ·obtain I|I:=h.byR74 127
    ·linarith only[g2,ez,kwz,N,I]
    ·rcases h.neg hz with D|⟨D,a3⟩
     ·rcases h.vCases with J|⟨J,a0,a9,a7,c5,d9⟩
      ·linarith only[e8,f0,h0,g4,h.b0,h.so,g0,g6,ut,N,O,a4,F,I,J]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
       linarith only[e8,f0,g4,e9,g0,g6,g7,N,O,a4,D,J,a7,d9,ve]
     ·linarith only[e8,f0,g4,e9,g0,g6,ut,ez,N,O,a4,F,I,D,a3]
   ·rcases h.cash67 with I|⟨I,Q⟩;linarith only[F,I];rcases h.uCases with D|⟨D,a3,c0,c3,c6⟩;obtain J|J:=h.byR74 127;linarith only[g2,ez,kwz,N,J];linarith only[e8,f0,h0,g4,h.b0,h.so,g0,g6,N,O,a4,F,b4,D,J];obtain J|J:=h.byR74 127;linarith only[g2,ez,kwz,N,J];obtain K|K:=step53 T 10;linarith only[e8,f0,h0,g4,e9,g0,uk,N,O,a4,b4,Q,D,c0,J,K];obtain U|U:=h.byT74 2;linarith only[um,K,U];linarith only[e8,f0,h0,g4,e9,g0,g6,um,uk,O,a4,b4,J,U]
  ·linarith only[e8,f0,g1,g4,e9,g6,um,ut,uv,uk,ez,kwz,N,O,a4]
  ·linarith only[e8,f0,g1,g4,e9,g0,g6,um,ut,uv,uk,ez,kwz,N,O]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g1:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨N,O⟩|⟨N,O,a4⟩|⟨N,O,a4⟩|⟨N,O⟩;rcases hf with F|F;linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,g1,ut,uv,uk,cm,hg,ie,O,F];linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,g1,h.pay.pole.1,av,cm,hg,N,O,F];rcases hf with F|F;linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,g1,ut,uv,cm,hg,ie,N,a4,F];linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,g1,h.pay.pole.1,av,cm,hg,O,a4,F];linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,g1,ut,uv,cm,hg,ie,gr,N,O,a4];linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,N,O]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.he.1
  have e9:=h.q.hi
  have f0:=h.b0
  have g0:=h.so
  have g1:=h.cz
  have g2:=h.pay.pos
  have g3:=h.q.hc
  have g4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain o|o:=h.step hg
  ·specialize eqn o
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨W,B⟩|⟨W,B,a1,b7⟩|⟨W,B,a1,b7⟩|⟨W,B,a1⟩;rcases nu with F|F;linarith only[g3,e8,e9,h.q.hv.1,h.q.ha,f0,g0,g1,g2,g4,av,hg,hk,hL,hX,W,B,F];linarith only[g3,e8,e9,f0,g0,g1,g2,ut,uv,hg,ie,hk,hL,hX,W,B,F];rcases nu with F|F;linarith only[g3,e8,e9,h.q.hv.1,h.q.ha,f0,g0,g1,g2,g4,av,hg,hk,W,B,a1,b7,F];linarith only[g3,e8,e9,f0,g0,g1,g2,ut,uv,hg,ie,hk,W,B,a1,b7,F];rcases nu with F|F;linarith only[g3,e8,e9,h.q.hv.1,h.q.ha,f0,g0,g1,g2,g4,av,hg,hk,W,B,a1,b7,F];linarith only[g3,e8,e9,f0,g0,g1,g2,ut,uv,hg,ie,hk,W,B,a1,b7,F];linarith only[g3,e8,e9,f0,g0,g1,g2,g4,un,ur,hk,rv,o,W,B,a1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F;linarith only[e8,e9,h.q.hv.1,h.q.ha,f0,g0,g1,g2,g4,av,cm,hs,hX,lmu,xmu,o,y,F];rcases uca nuq with I|⟨I,Q⟩;linarith only[e8,e9,f0,g0,g1,g2,ut,uv,cm,ie,hk,lmu,xmu,o,y,F,I];rcases h.bucket hg with D|⟨D,a3⟩|⟨D,a3⟩|⟨D,a3⟩;linarith only[o,D];linarith only[e8,e9,f0,g0,g1,g2,g4,un,ur,hk,rv,xmu,o,y,I,Q,a3];linarith only[e8,e9,f0,g0,g1,g2,g4,un,ur,hk,rv,xmu,y,I,Q,D,a3];linarith only[e8,e9,f0,g0,g1,g2,ut,ur,cm,ie,hk,rv,xmu,y,F,I,a3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.cz
  have e9:=h.q.hc
  have f0:=h.q.hX
  have g0:=h.q.hv.1
  have g1:=h.bi
  have g2:=h.q.hi
  have g3:=h.q.he.1
  have g4:=h.b0
  have g5:=h.q.hv.2
  have g6:=h.q.ha
  have g8:=h.pay.pos
  have g9:=h.q.hL
  have h0:=h.pay.pole.1
  have h1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with o|⟨o,c1⟩|⟨o,c1⟩|⟨o,c1⟩
  ·specialize one o
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨W,B,a1,b7⟩|⟨W,B,a1⟩|⟨W,B,a1⟩|⟨W,B⟩|⟨W,B,a1,b7⟩|⟨W,B,a1⟩|⟨W,B,a1,_⟩|⟨W,B⟩
   ·linarith only[g0,g5,g6,g4,h.so,hg,hw,high.eq,W]
   ·linarith only[g0,g5,g6,g4,h.so,hg,hw,high.eq,W]
   ·linarith only[e9,f0,g0,g4,h.so,e8,g8,ut,av,hg,ie,la,hw,high.eq,W,B,a1]
   ·linarith only[e9,g9,f0,g3,g2,g0,g4,h.so,e8,g8,ut,av,hg,la,high.eq,W,B]
   ·linarith only[e9,g3,g2,g0,g4,h.so,e8,g8,ut,av,hg,la,high.eq,W,B,a1,b7]
   ·obtain F|F:=h.byR74 358;obtain I|I:=step53 r 716;linarith only[g0,g5,g6,g4,h.so,hg,high.eq,W,I];linarith only[e9,g9,g0,g6,g4,e8,g8,ut,av,hg,la,high.eq,W,B,a1,F,I];rcases h.uCases with I|⟨I,Q,a5,a6,d0⟩;linarith only[e9,g9,g3,g2,g4,h.so,e8,g8,h0,ie,o,W,B,a1,F,I];obtain D|D:=step53 r 718;linarith only[g0,g4,h.so,hg,ie,high.eq,W,F,a5,D];linarith only[e9,g9,g3,g2,g4,h.so,e8,g8,uv,o,W,B,a1,I,Q,D]
   ·rcases h.ubv high with ⟨F,b4⟩|⟨F,b4,b8,b6⟩|⟨F,b4,b8,b6⟩|⟨F,b4,b8,b6,d3⟩|⟨F,b4,b8,b6,d3⟩
    ·rcases h.cash67 with I|⟨I,Q⟩
     ·linarith only[F,I]
     ·obtain D|D:=h.byR74 341
      ·obtain J|J:=h.byT74 343;obtain K|K:=step53 r 682;linarith only[g0,g5,g6,hg,ie,lm,K];rcases h.vCases with U|⟨U,b9,d5,d6,c7,d7⟩;rcases h.uCases with V|⟨V,e1,d8,e2,e3⟩;obtain a2|a2:=h.byT74 342;linarith only[e9,f0,g2,g1,e8,lm,high.eq,o,W,B,a1,Q,D,K,U,V,a2];obtain j|j:=step53 k 853;linarith only[e9,f0,g1,e8,lm,high.eq,o,W,B,a1,Q,D,J,K,U,V,j];linarith only[e9,f0,g2,g6,g1,e8,o,W,B,a1,Q,D,J,K,U,V,j];linarith only[h1,g0,g5,hg,lm,D,d8];linarith only[F,c7];obtain K|K:=step53 r 682;linarith only[g0,g5,g6,hg,ie,lm,K];rcases h.vCases with U|⟨U,b9,d5,d6,c7,d7⟩;rcases h.uCases with V|⟨V,e1,d8,e2,e3⟩;obtain a2|a2:=step53 p 1310;obtain j|j:=step53 b 0;obtain l|l:=step53 i 0;linarith only[h.pay.floor,high.eq,high.w5,o,W,D,K,a2,l];obtain s|s:=step53 T 1379;linarith only[e9,f0,g0,e8,ie,lm,high.eq,o,W,B,a1,Q,K,V,j,l,s];obtain a8|a8:=step53 k 852;linarith only[g0,g5,ie,lm,high.eq,o,W,a8];linarith only[e9,f0,e8,h.pay.floor,ie,high.eq,o,W,B,a1,Q,K,U,V,j,l,a8];obtain l|l:=step53 T 1379;obtain s|s:=step53 p 1295;linarith only[g0,un,ie,lm,high.eq,o,W,Q,D,K,l,s];linarith only[e9,f0,g1,e8,lm,high.eq,o,W,B,a1,Q,D,K,U,V,j,s];obtain s|s:=step53 k 852;linarith only[g0,g5,ie,lm,high.eq,o,W,s];linarith only[e9,f0,g1,e8,h.pay.floor,high.eq,o,W,B,a1,Q,D,K,U,V,j,s];obtain j|j:=step53 b 0;obtain l|l:=step53 i 0;linarith only[e9,f0,e8,h.pay.floor,lm,high.eq,o,W,B,a1,D,J,K,U,V,j,l];linarith only[e9,f0,e8,ie,lm,high.eq,o,W,B,a1,J,K,U,V,a2,j,l];linarith only[e9,f0,g1,e8,lm,high.eq,o,W,B,a1,D,J,K,U,V,a2,j];linarith only[h1,g0,g5,hg,lm,D,d8];linarith only[un,J,c7]
      ·rcases h.uCases with J|⟨J,a0,a9,a7,c5⟩
       ·obtain K|K:=step53 p 1328
        ·obtain U|U:=step53 T 1364
         ·obtain V|V:=step53 k 853
          ·linarith only[g0,un,ie,lm,high.eq,high.w5,o,W,Q,K,U,V]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,o,W,B,a1,Q,J,K,U,V]
         ·obtain V|V:=step53 k 853;linarith only[e9,f0,g0,g1,e8,h.pay.floor,ie,high.eq,high.w5,o,W,B,a1,Q,D,J,V];linarith only[e9,f0,g5,g1,e8,h.pay.floor,ie,high.eq,o,W,B,a1,Q,D,J,K,V]
        ·obtain U|U:=step53 k 853;linarith only[e9,f0,g0,g1,e8,ie,high.eq,high.w5,o,W,B,a1,Q,D,J,K,U];linarith only[e9,f0,g3,g2,g1,e8,h.pay.floor,ie,high.eq,o,W,B,a1,Q,D,J,U]
       ·obtain K|K:=step53 k 853;obtain U|U:=ubS (ubj a) (by decide) 1;linarith only[g0,ay,ie,lm,high.eq,o,W,D,K,U];obtain V|V:=step53 r 684;linarith only[g0,ya,hg,ie,lm,D,U,V];linarith only[e9,f0,g0,g1,e8,h.pay.floor,um,ie,high.eq,high.w5,o,W,B,a1,Q,K,V];obtain U|U:=step53 r 684;linarith only[hg,high.eq,W,a9,K,U];obtain V|V:=h.byR74 342;linarith only[e9,f0,g2,g1,e8,h.pay.floor,uv,high.eq,o,W,B,a1,Q,J,K,U,V];linarith only[e9,f0,g3,g2,g1,e8,h.pay.floor,uv,high.eq,o,W,B,a1,Q,J,K,V]
    ·obtain I|I:=h.byR74 341;obtain D|D:=step53 r 682;linarith only[g0,g5,g6,hg,lm,high.eq,b4,D];rcases h.vCases with J|⟨J,a0,a9,a7,c5,d9⟩;linarith only[e9,f0,g1,e8,ut,high.eq,o,W,B,a1,F,b4,b8,b6,I,D,J];linarith only[h1,g5,hg,high.eq,high.w2,I,J,a0];rcases h.vCases with D|⟨D,a3,c0,c3,c6,d1⟩;rcases h.ueM high with ⟨J,a0⟩|J|⟨J,a0,a9,a7⟩|⟨J,a0,a9,a7⟩;linarith only[F,J];linarith only[e9,f0,g3,g2,g1,e8,ut,high.eq,o,W,B,a1,F,b6,I,D,J];linarith only[e9,f0,g3,g2,g1,e8,ut,high.eq,o,W,B,a1,F,b4,D,a0,a7];linarith only[e9,f0,g2,g1,e8,ut,high.eq,o,W,B,a1,F,b4,I,D,a9,a7];linarith only[e9,f0,g2,g1,e8,h0,ie,high.eq,o,W,B,a1,b6,I,D,a3,d1]
    ·rcases h.vCases with I|⟨I,Q,a5,a6,d0,d2⟩;obtain D|D:=step53 k 853;linarith only[h1,lm,high.eq,o,W,b4,I,D];linarith only[e9,f0,g2,g6,g1,e8,ut,high.eq,o,W,B,a1,F,b8,b6,I,D];linarith only[h1,g2,high.w2,b8,I,Q]
    ·linarith only[e9,f0,g3,g0,g1,e8,ut,ie,lm,high.eq,o,W,B,a1,F,b4,b6]
    ·linarith only[e9,f0,g3,g0,g1,e8,ut,ie,lm,high.eq,o,W,B,a1,F,b4,b6]
   ·rcases se o W with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[e9,g9,f0,g3,g6,g1,e8,h0,h.pay.floor,av,ie,lm,high.eq,high.w2,o,W,B]
    ·linarith only[e9,g9,f0,g3,g6,g1,e8,h0,h.pay.floor,av,ie,lm,high.eq,high.w2,o,B,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g9,f0,g3,g2,g0,g4,e8,g8,ut,av,lm,la,high.eq,high.w2,o,c1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g9,f0,g3,g2,g0,g4,e8,g8,ut,av,lm,la,high.eq,high.w2,o,c1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g9,f0,g3,g2,g4,e8,g8,h0,ut,av,lm,la,high.eq,high.w2,o,c1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBh5:EvenRules53 32 ⟨2017870472,1236265091,-2322243505,640883560,697261361,-1163415306,-809773289,12581560,281417656,1972824275,27213467,23962430,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.pay.pole.1
  have f0:=h.pay.pos
  have g0:=h.so
  have g1:=h.bi
  have g2:=h.q.hv.1
  have g4:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with F|F|F;rcases h.ucJ with ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,a5,a6⟩|⟨I,Q,a5,a6⟩|⟨I,Q,a5,a6⟩|⟨I,Q,a5,a6⟩|⟨I,Q,a5,a6⟩;linarith only[e8,g2,g1,g0,f0,un,yn,ez,ezr,erz,F,I];obtain D|D:=step53 r 0;linarith only[e8,h.q.hi,g1,g0,f0,e9,re,un,yn,ezr,F,D];obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e8,h.q.hi,g2,g1,f0,e9,un,ay,erz,F,Q,D,J];obtain K|K:=step53 e 0;linarith only[e8,h.b0,g1,g0,f0,e9,un,ezr,F,D,J,K];linarith only[e8,g2,g1,g0,f0,e9,un,ay,ez,erz,F,Q,K];obtain D|D:=step53 k 0;linarith only[e8,g2,h.b0,g0,f0,e9,un,ay,ez,F,Q,a5,D];obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[e8,g1,g0,f0,e9,un,ay,ez,erz,az,F,D,J];linarith only[e8,g4,h.q.hi,g1,g0,f0,e9,un,ya,ez,F,Q,J];obtain D|D:=step53 w 1;linarith only[e8,g2,g1,f0,e9,un,ay,erz,az,F,Q,a5,D];obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[e8,g2,h.b0,g0,f0,e9,un,ay,ez,F,a5,D,J];linarith only[e8,g4,g2,g1,g0,f0,e9,un,ez,erz,D,J];obtain D|D:=step53 w 1;linarith only[e8,g2,g1,f0,e9,un,ay,erz,az,F,Q,a5,D];obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[e8,g2,h.b0,g0,f0,e9,un,ay,ez,F,a5,D,J];linarith only[e8,g4,g2,g1,g0,f0,e9,un,ez,erz,D,J];obtain D|D:=step53 k 0;linarith only[e8,g2,h.b0,g0,f0,e9,un,ay,ez,F,Q,a5,D];obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[e8,g1,g0,e9,un,ay,ez,erz,F,Q,a6,D,J];linarith only[e8,g4,h.q.hi,g1,g0,f0,e9,un,erz,F,D,J];obtain D|D:=step53 k 0;linarith only[e8,g2,h.b0,g0,f0,e9,un,ay,ez,F,Q,a5,D];linarith only[e8,g4,g1,g0,e9,un,ay,ez,erz,F,Q,a6,D];linarith only[e8,h.q.he.1,g2,h.q.hv.2,g1,g0,f0,e9,un,ay,erz,az,F];linarith only[e8,g4,g2,g1,g0,f0,e9,un,yn,ez,kz,F]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain F|F:=step53 k 2;rcases h.vCases with I|⟨I,Q,a5,a6,d0,d2⟩;linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,hw,I];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,F,I,a5,a6];linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,F]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.bi
  have e9:=h.q.hc
  have f0:=h.q.hv.1
  have g0:=h.pay.pole.1
  have g1:=h.q.hi
  have g2:=h.q.he.1
  have g3:=h.pay.pos
  have g4:=h.so
  have g5:=h.q.he.2
  have g6:=h.b0
  have g7:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain F|F:=ubV hb0 (by decide) 2
  ·obtain I|I:=step53 w 38;obtain D|D:=ubV hb0 (by decide) 1;linarith only[f0,h.q.ha,g6,g4,g3,g0,un,yn,cm,hg,ie,hw,high.eq,D];linarith only[g1,e8,g4,g3,g0,un,av,yn,cm,hg,ie,high.eq,I,D];rcases h.ueM high.toHigh53 with ⟨D,a3⟩|D|⟨D,a3,c0,c3⟩|⟨D,a3,c0,c3⟩;obtain J|J:=h.byT74 0;obtain K|K:=step53 r 27;linarith only[f0,g6,g4,g3,av,ay,cm,hg,ie,high.eq,F,D,J,K];linarith only[g2,g1,e8,g4,g3,uv,ay,cm,hg,high.eq,F,D,J,K];obtain K|K:=step53 k 19;obtain U|U:=step53 e 0;linarith only[f0,g6,g4,ie,I,K,U];linarith only[f0,e8,g4,g3,un,yn,cm,hg,la,high.eq,F,I,J,U];rcases h.vCases with U|⟨U,b9,d5,d6,c7,d7⟩;linarith only[g2,g1,e8,g4,g3,un,ay,cm,hg,high.eq,F,J,K,U];linarith only[D,c7];rcases h.bucket hg with J|⟨J,a0⟩|⟨J,a0⟩|⟨J,a0⟩;obtain K|K:=step53 e 0;linarith only[f0,g6,g4,ie,high.eq,F,I,D,J,K];linarith only[e9,f0,e8,g4,g3,g0,un,yn,hg,la,high.eq,F,I,K];linarith only[f0,h.q.ha,g6,g4,g3,g0,un,yn,ie,hw,high.eq,F,J,a0];linarith only[f0,g7,h.q.ha,g6,g4,hw,high.eq,F,J];linarith only[f0,g7,h.q.ha,g6,g4,hw,high.eq,F,J];obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[ay,a3,J];obtain K|K:=h.byR74 13;linarith only[f0,e8,g4,g3,g0,un,cm,hg,ie,high.eq,F,a3,J,K];obtain U|U:=ubS (ubj a) (by decide) 1;linarith only[g2,g6,e8,g4,g3,g0,un,ay,cm,ie,high.eq,F,K,U];linarith only[g2,g6,e8,g4,g3,g0,un,cm,hg,ie,F,K,U];linarith only[g5,f0,g6,g4,g3,g0,h.pay.floor,un,ay,cm,hg,high.eq,F,c0]
  ·rcases h.bucket hg with I|⟨I,Q⟩|⟨I,Q⟩|⟨I,Q⟩
   ·rcases h.vCases with D|⟨D,a3,c0,c3,c6,d1⟩
    ·rcases h.ueM high.toHigh53 with ⟨J,a0⟩|J|⟨J,a0,a9,a7⟩|⟨J,a0,a9,a7⟩
     ·rcases h.cash67 with K|⟨K,S⟩;linarith only[J,K];obtain U|U:=ubS (ubj a) (by decide) 1;obtain V|V:=h.byR74 11;obtain a2|a2:=h.byT74 10;obtain j|j:=step53 p 18;linarith only[g2,f0,un,ie,lm,high.eq,F,I,S,V,a2,j];obtain l|l:=step53 k 26;linarith only[e9,f0,e8,un,ay,ie,lm,high.eq,F,I,S,U,a2,l];linarith only[e9,g2,g1,e8,un,ay,lm,high.eq,I,D,S,V,a2,l];obtain j|j:=step53 w 43;obtain l|l:=step53 k 26;linarith only[e9,f0,h.q.ha,e8,g3,un,yn,hg,ie,high.w2,F,S,j,l];linarith only[e9,g2,g1,e8,h.pay.floor,un,yn,lm,high.eq,I,D,S,j,l];obtain l|l:=step53 a 2;linarith only[e9,e8,g3,un,ay,ie,lm,high.eq,F,I,D,S,j,l];linarith only[e9,e8,g3,un,ay,ie,lm,high.eq,F,I,D,S,V,l];linarith only[e9,g2,g1,e8,h.pay.floor,un,ay,high.eq,F,I,D,S,U,V];obtain V|V:=h.byR74 11;linarith only[e9,e8,g3,un,ya,ie,lm,high.w5,F,I,D,S,U,V];obtain a2|a2:=step53 T 40;obtain j|j:=step53 k 26;linarith only[f0,g7,ie,high.w5,F,I,V,j];obtain l|l:=h.byR74 12;obtain s|s:=step53 w 45;linarith only[e9,g2,g1,e8,un,high.eq,I,D,S,U,V,a2,j,s];linarith only[e9,e8,un,ay,ie,high.eq,high.w5,I,D,S,a2,j,l,s];obtain s|s:=step53 k 27;linarith only[e9,f0,e8,un,ay,ie,high.eq,high.w5,F,I,S,a2,l,s];linarith only[e9,g2,g1,e8,un,ay,high.eq,high.w5,F,I,D,S,a2,s];obtain j|j:=h.byT74 10;rcases h.uCases with l|⟨l,e4,e5,e6,e7⟩;linarith only[a2,j,l];obtain s|s:=step53 k 26;linarith only[f0,g7,ie,high.w5,F,I,V,s];obtain a8|a8:=h.byR74 12;linarith only[e9,g2,g1,e8,ay,high.eq,high.w5,I,D,S,j,l,s,a8];linarith only[e9,g2,e8,ay,ie,high.eq,high.w5,F,I,D,S,j,l,a8];obtain l|l:=step53 p 4;obtain s|s:=step53 a 5;linarith only[e9,f0,e8,h.pay.floor,un,ie,high.eq,F,I,S,U,V,l,s];obtain a8|a8:=ubS (ubj a) (by decide) 2;linarith only[ay,s,a8];obtain b2|b2:=step53 r 24;linarith only[f0,hg,ie,high.eq,high.w5,V,s,b2];obtain b3|b3:=h.byR74 12;linarith only[e9,e8,g3,un,ay,ie,high.eq,high.w5,F,I,D,S,b2,b3];linarith only[e9,e8,h.pay.floor,un,ay,ie,high.eq,high.w5,F,I,D,j,l,b3];obtain s|s:=step53 k 26;linarith only[f0,g7,ie,high.w5,F,I,V,s];obtain a8|a8:=step53 p 6;obtain b2|b2:=step53 a 5;linarith only[e9,f0,e8,h.pay.floor,un,ie,high.eq,F,I,S,U,V,a8,b2];obtain b3|b3:=ubS (ubj a) (by decide) 2;linarith only[ay,b2,b3];obtain c8|c8:=step53 r 24;linarith only[f0,hg,ie,high.eq,high.w5,V,b2,c8];obtain c9|c9:=h.byR74 12;linarith only[e9,e8,un,high.eq,high.w5,F,I,D,S,l,s,b3,c8,c9];linarith only[e9,g2,e8,h.pay.floor,un,ay,ie,high.eq,high.w5,F,I,D,j,c9];obtain b2|b2:=step53 w 45;linarith only[e9,g2,g1,e8,un,hg,D,U,V,j,s,a8,b2];obtain b3|b3:=h.byR74 12;linarith only[e9,e8,un,ay,ie,high.eq,high.w5,I,D,S,s,a8,b2,b3];linarith only[e9,g2,e8,un,ay,ie,high.eq,high.w5,F,I,D,j,a8,b3]
     ·rcases h.ubv high.toHigh53 with ⟨K,S⟩|⟨K,S,b5,b1⟩|⟨K,S,b5,b1⟩|⟨K,S,b5,b1,c2⟩|⟨K,S,b5,b1,c2⟩;rcases h.cash67 with U|⟨U,b9⟩;linarith only[K,U];obtain V|V:=step53 p 7;obtain a2|a2:=step53 T 43;linarith only[f0,h.pay.floor,un,ie,lm,high.eq,F,I,J,b9,V,a2];obtain j|j:=step53 k 26;linarith only[e9,e8,g3,un,yn,ie,lm,high.eq,F,I,D,J,b9,j];linarith only[e9,e8,h.pay.floor,un,yn,ie,lm,high.eq,I,D,J,b9,V,j];obtain a2|a2:=step53 k 26;linarith only[e9,e8,un,yn,ie,lm,high.eq,F,I,D,J,b9,V,a2];linarith only[e9,g2,g1,e8,h.pay.floor,un,yn,lm,high.eq,I,D,J,b9,a2];obtain U|U:=h.byR74 10;obtain V|V:=step53 p 53;linarith only[g5,f0,g7,high.eq,F,I,S,b1,U,V];linarith only[e9,g5,f0,g7,e8,g0,un,yn,hg,high.w2,F,U,V];obtain V|V:=step53 p 79;linarith only[e9,f0,e8,g0,un,yn,ie,high.eq,F,I,J,b1,U,V];linarith only[e9,g2,g1,e8,g0,un,yn,high.eq,F,I,D,S,U,V];linarith only[e9,g5,e8,g0,un,yn,lm,high.eq,F,I,D,J,S,b1];linarith only[f0,ie,lm,high.eq,J,S];linarith only[f0,ie,lm,high.eq,J,S]
     ·rcases h.ubv high.toHigh53 with ⟨K,S⟩|⟨K,S,b5,b1⟩|⟨K,S,b5,b1⟩|⟨K,S,b5,b1,c2⟩|⟨K,S,b5,b1,c2⟩;linarith only[J,K];linarith only[e9,g1,e8,g0,un,ay,high.eq,F,I,D,a0,a9,a7,S];linarith only[e9,g1,e8,g0,un,ay,high.eq,F,I,D,a0,a9,a7,S];linarith only[e9,g2,f0,e8,g0,un,ay,ie,high.eq,F,I,a0,a9,b1];linarith only[e9,g2,f0,e8,g0,un,ay,ie,high.eq,F,I,a0,a9,b1]
     ·rcases h.ubv high.toHigh53 with ⟨K,S⟩|⟨K,S,b5,b1⟩|⟨K,S,b5,b1⟩|⟨K,S,b5,b1,c2⟩|⟨K,S,b5,b1,c2⟩;linarith only[J,K];linarith only[e9,g1,e8,g0,un,ay,high.eq,F,I,D,a0,a7,S,b5];obtain U|U:=ubS (ubj a) (by decide) 4;obtain V|V:=h.byR74 12;obtain a2|a2:=step53 b 0;obtain j|j:=ubS (ubj a) (by decide) 2;obtain l|l:=h.byR74 11;obtain s|s:=step53 k 26;linarith only[g5,lm,high.eq,F,I,D,S,s];linarith only[e9,g1,g0,un,ay,lm,high.eq,I,D,a7,S,a2,l,s];linarith only[e9,g1,g0,un,ay,high.eq,F,I,D,a7,S,a2,j,l];obtain l|l:=step53 w 45;linarith only[e9,g1,g0,un,ya,hg,high.eq,F,D,a7,V,a2,j,l];obtain s|s:=step53 i 0;linarith only[g5,high.w5,I,V,l,s];linarith only[g5,D,S,s];linarith only[g5,e8,D,S,a2];linarith only[e9,g1,e8,g0,un,ay,high.eq,F,I,D,a7,S,U,V];obtain V|V:=step53 k 27;linarith only[g5,ya,high.eq,high.w5,F,I,D,S,U,V];obtain a2|a2:=step53 e 0;linarith only[g1,D,S,a2];obtain j|j:=step53 w 47;linarith only[e9,g1,e8,g0,h.pay.floor,un,ya,hg,high.eq,D,U,V,a2,j];obtain l|l:=step53 r 27;linarith only[g5,high.w5,I,D,S,j,l];obtain s|s:=h.byR74 13;linarith only[g5,l,s];obtain a8|a8:=ubS (ubj a) (by decide) 6;linarith only[e9,g1,e8,g0,h.pay.floor,un,ay,high.eq,F,I,D,a2,s,a8];obtain b2|b2:=step53 b 0;obtain b3|b3:=step53 i 0;linarith only[e9,g0,h.pay.floor,un,ya,high.eq,high.w5,F,I,D,a2,a8,b2,b3];linarith only[g5,D,S,b3];linarith only[g5,e8,D,S,b2];linarith only[e9,g2,e8,g0,un,ay,ie,lm,high.eq,high.w5,F,I,D,b1];linarith only[e9,g2,e8,g0,un,ay,ie,lm,high.eq,high.w5,F,I,D,b1]
    ·rcases h.ubv high.toHigh53 with ⟨J,a0⟩|⟨J,a0,a9,a7⟩|⟨J,a0,a9,a7⟩|⟨J,a0,a9,a7,c5⟩|⟨J,a0,a9,a7,c5⟩;linarith only[c6,J];linarith only[e9,g1,e8,g0,un,yn,ie,high.eq,high.w2,F,I,D,a3,a7];linarith only[g5,g1,high.w2,D,a3,a9];linarith only[ie,high.w2,D,a3,a0];linarith only[ie,high.w2,D,a3,a0]
   ·linarith only[g2,g6,e8,g4,g3,g0,un,yn,ie,lm,high.eq,high.w2,I,Q]
   ·linarith only[g2,g6,e8,g4,g3,g0,un,yn,ie,lm,high.eq,high.w2,I,Q]
   ·linarith only[g1,f0,e8,g4,g3,g0,un,yn,cm,ie,lm,high.eq,high.w2,Q]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
