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
end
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
theorem uBX6:Rules53 .p 128 ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.bi
  have e4:=h.q.hL
  have e5:=h.cz
  have e6:=h.q.hX
  have e7:=h.q.hr
  have e8:=h.q.hv.1
  have e9:=h.q.he.1
  have f0:=h.q.hv.2
  have g0:=h.pay.pos
  have g1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨F,I,j,b6⟩|⟨F,I,j,b6,c3⟩|⟨F,I⟩|⟨F,I,j⟩|⟨F,I⟩|⟨F,I,j⟩|⟨F,I,j⟩|⟨F,I⟩
  ·linarith only[e2,e8,e3,e5,g0,g1,re,uk,ue,ezr,erz,F,I,j,b6]
  ·linarith only[e2,e8,e3,g0,g1,re,uk,ue,ezr,erz,F,I,j,b6,c3]
  ·rcases h.fix with D|⟨D,o,a3⟩
   ·rcases h.ucJ with ⟨N,W⟩|⟨N,W⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩
    ·linarith only[D,N]
    ·linarith only[e2,e4,e6,f0,e3,e5,h.limit,ut,uv,rb,ez,ezr,F,I,D,W]
    ·rcases h.ucM with J|J|J|J|⟨J,a0⟩|J|J|J;linarith only[D,J];linarith only[W,J];linarith only[e2,e4,e6,e8,e7,e3,e5,ut,ez,erz,F,I,D,a5,l,J];linarith only[e2,e4,e6,e9,e8,e7,e3,e5,h.limit,ut,ez,erz,F,I,D,J];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,D,a0];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,ut,erz,F,I,D,a5,J];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,D,J];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,D,J]
    ·rcases h.ucM with J|J|J|J|⟨J,a0⟩|J|J|J;linarith only[D,J];linarith only[W,J];linarith only[e2,e4,e6,h.q.hi,e8,e7,e3,e5,g1,un,ezr,erz,F,I,l,J];linarith only[e2,e4,e6,e9,e8,e7,e3,e5,h.limit,ut,ez,erz,F,I,D,J];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,D,a0];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,ut,erz,F,I,D,l,J];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,D,J];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,D,J]
    ·linarith only[e2,e4,e6,e8,f0,e7,e3,e5,ut,ez,erz,F,I,D,a5,l]
    ·rcases h.vCases with J|⟨J,a0,b4,a8,c1,c2⟩
     ·rcases h.noGPay with K|⟨K,a1⟩|K;linarith only[e9,e8,f0,h.b0,h.so,az,hz.hw,F,K];linarith only[D,K];rcases h.ufO N W with ⟨S,alignedPay⟩|⟨⟨S,b2⟩,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩;rcases alignedPay with V|V;linarith only[e2,e4,e6,e9,e8,e7,e3,e5,ut,erz,F,I,D,l,S,V];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,D,V];rcases alignedPay with V|⟨V,b8⟩;linarith only[e2,e4,e6,e7,e3,e5,re,ut,erz,F,I,D,J,S,b2,V];linarith only[e2,e4,e6,e7,e3,e5,h.limit,ut,ez,erz,F,I,D,J,V,b8];linarith only[e2,e4,e6,e7,e3,e5,ut,ez,erz,hz.hw,F,I,D,l,J,S];rcases alignedPay with V|V;linarith only[e2,e4,e6,e7,e3,e5,re,ut,erz,F,I,D,l,J,S,V];linarith only[e2,e4,e6,e7,e3,e5,h.limit,ut,ez,erz,hz.hw,F,I,D,J,V];rcases alignedPay with V|V;linarith only[e2,e4,e6,e7,e3,e5,re,ut,erz,F,I,D,l,J,S,V];linarith only[e2,e4,e6,e7,e3,e5,h.limit,ut,ez,erz,hz.hw,F,I,D,J,V]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[e2,e4,e6,h.q.hi,e3,e5,g1,rb,F,I,l,J,a0,c2,ve,vr]
    ·rcases h.ufO N W with ⟨J,alignedPay⟩|⟨⟨J,a0⟩,alignedPay⟩|⟨J,alignedPay⟩|⟨J,alignedPay⟩|⟨J,alignedPay⟩;rcases alignedPay with K|K;linarith only[e2,e4,e6,e7,e3,e5,re,ut,ezr,erz,F,I,D,l,J,K];linarith only[e2,e4,e6,e9,e8,e7,e3,e5,h.limit,ut,ez,erz,F,I,D,K];rcases alignedPay with K|⟨K,a1⟩;linarith only[e2,e4,e6,e7,e3,e5,re,ut,ezr,erz,F,I,D,l,a0,K];linarith only[e2,e4,e6,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,D,K,a1];linarith only[e2,e4,e6,e8,f0,e7,e3,e5,ut,erz,hz.hw,F,I,D,l,J];rcases alignedPay with K|K;linarith only[e2,e4,e6,e7,e3,e5,re,ut,ezr,erz,F,I,D,l,J,K];linarith only[e2,e4,e6,e8,f0,e7,e3,e5,h.limit,ut,erz,hz.hw,F,I,D,K];rcases alignedPay with K|K;linarith only[e2,e4,e6,e7,e3,e5,re,ut,ezr,erz,F,I,D,l,J,K];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,D,K]
   ·rcases h.cash67 with N|⟨N,W⟩;linarith only[D,N];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.pay.floor,av,ezr,erz,F,I,W]
  ·linarith only[e2,e4,e6,e9,e8,e7,e3,h.pay.floor,av,rb,ez,ezr,erz,F,I,j]
  ·rcases h.noGPay with D|⟨D,o⟩|D;linarith only[e9,e8,f0,h.b0,h.so,az,hz.hw,F,D];rcases h.cash67 with N|⟨N,W⟩;linarith only[D,N];linarith only[e2,e4,e6,e8,e7,e3,e5,h.pay.floor,av,ez,ezr,erz,hz.hw,F,I,W];linarith only[e2,e4,e6,e9,e8,e3,e5,ut,av,ez,ezr,erz,az,F,I,D]
  ·linarith only[e2,e4,h.q.he.2,h.q.hi,e3,e5,g0,ut,uk,ez,kz,kwz,F,I,j]
  ·linarith only[e2,e4,e6,h.q.he.2,h.q.hi,e3,g0,ut,uk,ez,kz,kwz,F,I,j]
  ·linarith only[e2,e4,e6,h.q.hi,e3,h.so,e5,g0,g1,ut,uk,ez,kwz,F,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e6:=h.pay.pos
  have e9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨F,I⟩|⟨F,I,j⟩|⟨F,I,j⟩|⟨F,I⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,e6,e9,uv,uk,cm,hg,ie,I,D];linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e6,e9,av,cm,hg,F,I,D];linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,e6,um,ut,uv,cm,hg,ie,gr,I,j];rcases hf with D|D;linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,e6,um,ut,uv,cm,hg,ie,F,I,j,D];linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.cz,e6,e9,av,cm,hg,ie,ef,F,I,j,D];linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,e9,h.pay.floor,uv,av,cm,ie,gr,her,hw,F,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.he.1
  have e5:=h.pay.pos
  have e7:=h.q.hc
  have e9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain U|U:=h.step hg
  ·specialize eqn U
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,Q⟩|⟨O,Q,B,a4⟩|⟨O,Q,B,a4⟩|⟨O,Q,B⟩;rcases nu with D|D;linarith only[e7,e2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e5,e9,av,hg,hs,hL,hX,O,Q,D];linarith only[e7,e2,h.bi,h.so,h.cz,e5,um,ut,uv,hg,ie,hs,hL,hX,O,Q,D];rcases nu with D|D;linarith only[e7,e2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e5,e9,av,hg,hs,O,Q,B,a4,D];linarith only[e7,e2,h.bi,h.so,h.cz,e5,um,ut,uv,hg,ie,hs,O,Q,B,a4,D];rcases nu with D|D;linarith only[e7,e2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e5,e9,av,hg,hs,O,Q,B,a4,D];linarith only[e7,e2,h.bi,h.so,h.cz,e5,um,ut,uv,hg,ie,hs,O,Q,B,a4,D];linarith only[e7,e2,h.q.hi,h.q.hs,h.bi,h.cz,e5,e9,uk,ur,hs,rv,U,O,Q,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[e2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e5,e9,av,cm,hk,hL,hX,xmu,U,y,D];linarith only[e2,h.q.hi,h.bi,h.so,h.cz,e5,e9,ur,cm,ie,hs,rv,lmu,xmu,U,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.cz
  have e3:=h.bi
  have e4:=h.q.hc
  have e5:=h.q.hX
  have e6:=h.q.hv.1
  have e7:=h.q.hL
  have e8:=h.q.he.1
  have e9:=h.so
  have f0:=h.pay.pole.1
  have g0:=h.q.ha
  have g1:=h.pay.pos
  have g2:=h.q.hi
  have g4:=h.q.hv.2
  have g5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with U|⟨U,a6⟩|⟨U,a6⟩|⟨U,a6⟩
  ·specialize one U
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,Q,B,a4⟩|⟨O,Q,B⟩|⟨O,Q,B⟩|⟨O,Q⟩|⟨O,Q,B,a4⟩|⟨O,Q,B⟩|⟨O,Q,B,_⟩|⟨O,Q⟩
   ·linarith only[e6,g4,g0,h.b0,e9,hg,hw,high.eq,O]
   ·linarith only[e6,g4,g0,h.b0,e9,hg,hw,high.eq,O]
   ·linarith only[e4,e5,e6,g0,h.b0,e9,e2,g1,f0,av,hg,ie,hw,high.eq,O,Q,B]
   ·linarith only[e4,e7,e5,e8,g2,e6,g0,e3,e9,e2,g1,f0,av,hg,high.eq,O,Q]
   ·obtain D|D:=step53 r 102;obtain N|N:=h.byR74 50;linarith only[g5,e6,g4,g0,h.b0,e9,hg,high.eq,O,N];linarith only[e6,g0,h.b0,e9,hg,ie,high.eq,O,D,N];rcases h.uCases with N|⟨N,W,a5,l,c0⟩;rcases h.vCases with J|⟨J,a0,b4,a8,c1,c2⟩;obtain K|K:=h.byR74 51;linarith only[e4,g2,h.b0,e2,g1,f0,hg,la,high.eq,O,Q,B,a4,D,N,J,K];linarith only[e4,e8,g2,e3,e9,e2,g1,f0,U,O,Q,B,a4,N,J,K];linarith only[e4,g2,e3,e9,e2,g1,f0,hg,ie,high.eq,O,Q,B,a4,N,J,a0];linarith only[e4,e8,g2,e6,e3,e9,e2,g1,um,hg,high.eq,O,Q,B,a4,W,a5]
   ·obtain D|D:=step53 r 89;linarith only[e4,e7,e6,g0,h.b0,e9,e2,g1,f0,av,hg,ie,high.eq,O,Q,B,D];rcases h.uCases with N|⟨N,W,a5,l,c0⟩;rcases h.vCases with J|⟨J,a0,b4,a8,c1,c2⟩;obtain K|K:=step53 a 0;linarith only[e4,e7,e8,g2,e3,e2,g1,f0,high.eq,U,O,Q,B,D,N,J,K];obtain S|S:=step53 k 83;obtain V|V:=step53 e 0;linarith only[e6,h.b0,e9,ie,O,D,S,V];linarith only[e4,e7,e6,e3,e9,e2,g1,f0,U,O,Q,B,D,N,S,V];linarith only[e4,e7,e8,g2,e3,e2,g1,f0,hg,high.eq,O,Q,B,N,J,K,S];linarith only[e4,e7,g2,e3,e9,e2,g1,f0,hg,ie,high.eq,O,Q,B,N,J,a0];linarith only[e4,e7,e8,g2,e6,e3,e9,e2,g1,um,hg,high.eq,O,Q,B,W,a5]
   ·rcases h.ubv high with ⟨D,o⟩|⟨D,o,a3,s⟩|⟨D,o,a3,s⟩|⟨D,o,a3,s,b7⟩|⟨D,o,a3,s,b7⟩;linarith only[e4,e5,g5,g0,e3,e2,h.pay.floor,av,ie,lm,high.eq,high.w2,U,O,Q,B,o];linarith only[e4,e5,e8,e6,e3,e2,ut,ie,high.eq,high.w2,U,O,Q,B,D,o,s];linarith only[e4,e5,g4,e3,e2,ut,uv,ie,high.eq,high.w2,high.w5,U,O,Q,B,D,s];linarith only[e4,e5,e8,e6,e3,e2,ut,ie,lm,high.eq,U,O,Q,B,D,o,s];linarith only[e4,e5,e8,e6,e3,e2,ut,ie,lm,high.eq,U,O,Q,B,D,o,s]
   ·rcases se U O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,o⟩|⟨D,o,a3,s⟩|⟨D,o,a3,s⟩|⟨D,o,a3,s,b7⟩|⟨D,o,a3,s,b7⟩;rcases h.cash67 with N|⟨N,W⟩;linarith only[D,N];rcases h.vCases with J|⟨J,a0,b4,a8,c1,c2⟩;obtain K|K:=h.byR74 42;obtain S|S:=h.byT74 110;linarith only[e4,e7,e5,g5,e6,g0,e3,e2,av,high.eq,high.w2,U,O,Q,W,K,S];linarith only[e4,e7,e5,g5,e6,g4,e3,e2,h.pay.floor,av,high.eq,high.w2,U,O,Q,K,S];rcases h.uCases with S|⟨S,b2,c9,d4,d5⟩;obtain V|V:=h.byT74 106;linarith only[e4,e7,e5,e8,g2,e3,e2,lm,high.eq,U,O,Q,W,J,K,S,V];obtain a2|a2:=step53 k 138;linarith only[e4,e7,e5,e6,e3,e2,h.pay.floor,ie,high.eq,high.w5,U,O,Q,W,K,S,a2];linarith only[e4,e7,e5,e8,g2,e3,e2,h.pay.floor,high.eq,U,Q,eq7,W,J,K,S,a2];obtain V|V:=h.byR74 43;linarith only[e4,e7,e5,e3,e2,h.pay.floor,um,ie,lm,high.eq,U,O,Q,W,J,c9,V];linarith only[e4,e7,e5,e8,e3,e2,h.pay.floor,um,ie,high.eq,high.w5,U,O,Q,W,J,V];linarith only[D,c1];linarith only[e4,e7,e5,e8,e6,e3,e2,ut,ie,high.eq,high.w2,U,O,Q,D,o,s];rcases h.vCases with N|⟨N,W,a5,l,c0,c6⟩;linarith only[e4,e7,e5,g5,g0,e3,e2,ut,lm,high.eq,U,O,Q,D,o,s,N];linarith only[g5,g2,high.w2,a3,N,W];linarith only[e4,e7,e5,e8,e6,e3,e2,ut,ie,lm,high.eq,U,O,Q,D,o,s];linarith only[e4,e7,e5,e8,e6,e3,e2,ut,ie,lm,high.eq,U,O,Q,D,o,s]
    ·linarith only[e4,e7,e5,g4,g0,e3,e2,f0,h.pay.floor,av,ie,lm,high.eq,high.w2,U,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 U with D|⟨D,o⟩|D;linarith only[e7,e5,e8,g2,e6,g0,e3,e9,e2,g1,f0,av,high.eq,U,a6,y,D];linarith only[e5,e8,g2,e6,g0,e3,e9,e2,g1,f0,av,high.eq,U,a6,y,D,o];linarith only[e7,e5,g5,e3,e2,f0,h.pay.floor,un,av,ie,lm,high.eq,high.w2,U,a6,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 U with D|⟨D,o,a3⟩|D;linarith only[e7,e5,e8,g2,e6,g0,e3,e9,e2,g1,f0,av,high.eq,U,a6,y,D];linarith only[e8,g2,g0,e3,e9,e2,g1,f0,av,lm,high.eq,high.w2,U,a6,y,o,a3];linarith only[e7,e5,g4,g0,e3,e2,f0,h.pay.floor,av,ie,lm,high.eq,high.w2,U,a6,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e7,e5,e8,g2,e6,g0,e3,e9,e2,g1,f0,av,cm,high.eq,high.w2,a6,y]

theorem uBX7:Rules53 .p 256 ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.bi
  have e4:=h.q.hL
  have e5:=h.cz
  have e6:=h.q.hX
  have e7:=h.q.hr
  have e8:=h.q.hv.1
  have e9:=h.q.he.1
  have f0:=h.q.hv.2
  have g0:=h.pay.pole.1
  have g2:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨F,I,j,b6⟩|⟨F,I,j,b6,c3⟩|⟨F,I⟩|⟨F,I,j⟩|⟨F,I⟩|⟨F,I,j⟩|⟨F,I,j⟩|⟨F,I⟩
  ·linarith only[e2,e8,e3,e5,g2,g0,un,ue,ezr,erz,kwz,F,I,j,b6]
  ·linarith only[e2,e8,e3,g2,g0,un,ue,ezr,erz,kwz,F,I,j,b6,c3]
  ·rcases h.noGPay with D|⟨D,o⟩|D
   ·linarith only[e9,e8,f0,h.b0,h.so,az,hz.hw,F,D]
   ·rcases h.cash67 with N|⟨N,W⟩;linarith only[D,N];linarith only[e2,e4,e6,e9,e8,e7,e3,e5,h.pay.floor,av,ez,ezr,erz,F,I,W]
   ·rcases h.ucJ with ⟨N,W⟩|⟨N,W⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩
    ·rcases h.cash67 with J|⟨J,a0⟩;linarith only[N,J];linarith only[e2,e4,e6,e8,e7,e3,e5,ez,ezr,erz,az,hz.hw,F,I,D,a0]
    ·linarith only[e2,e4,e6,h.q.hi,e3,e5,h.limit,g0,un,uv,ez,ezr,F,I,D,W]
    ·rcases h.ucM with J|J|J|J|⟨J,a0⟩|J|J|J;linarith only[N,J];linarith only[W,J];linarith only[e2,e4,e6,e8,e7,e3,e5,ut,ez,erz,F,I,N,a5,l,J];linarith only[e2,e4,e6,e9,e8,e7,e3,e5,h.limit,ut,ez,erz,F,I,N,J];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,N,a0];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,ut,erz,F,I,N,a5,J];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,N,J];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,N,J]
    ·rcases h.ucM with J|J|J|J|⟨J,a0⟩|J|J|J;linarith only[N,J];linarith only[W,J];linarith only[e2,e4,e6,h.q.hi,e8,e7,e3,e5,g0,un,ezr,hz.hw,F,I,l,J];linarith only[e2,e4,e6,e9,e8,e7,e3,e5,h.limit,ut,ez,erz,F,I,N,J];linarith only[e2,e4,e6,e9,e8,f0,e3,e5,h.limit,g0,un,ezr,erz,F,I,J];linarith only[e2,e4,e6,e9,e8,f0,e3,e5,g0,un,ezr,erz,F,I,l,J];linarith only[e2,e4,e6,e9,e8,f0,e3,e5,h.limit,g0,un,ezr,erz,F,I,J];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,N,J]
    ·linarith only[e2,e4,e6,e8,f0,e7,e3,e5,ut,ez,erz,F,I,N,a5,l]
    ·rcases h.vCases with J|⟨J,a0,b4,a8,c1,c2⟩
     ·rcases h.ufO N W with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with S|S;linarith only[e2,e4,e6,e9,e8,e7,e3,e5,ut,erz,F,I,N,l,K,S];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,N,S];rcases alignedPay with S|⟨S,b2⟩;linarith only[e2,e4,e6,e7,e3,e5,re,ut,erz,F,I,N,J,K,a1,S];linarith only[e2,e4,e6,e7,e3,e5,h.limit,ut,ez,erz,F,I,N,J,S,b2];linarith only[e2,e4,e6,e7,e3,e5,ut,ez,erz,hz.hw,F,I,N,l,J,K];rcases alignedPay with S|S;linarith only[e2,e4,e6,e7,e3,e5,re,ut,erz,F,I,N,l,J,K,S];linarith only[e2,e4,e6,e7,e3,e5,h.limit,ut,ez,erz,hz.hw,F,I,N,J,S];rcases alignedPay with S|S;linarith only[e2,e4,e6,e7,e3,e5,re,ut,erz,F,I,N,l,J,K,S];linarith only[e2,e4,e6,e7,e3,e5,h.limit,ut,ez,erz,hz.hw,F,I,N,J,S]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[e2,e4,e6,h.q.hi,e3,e5,g0,F,I,D,l,J,a0,c2,ve,vr]
    ·rcases h.ufO N W with ⟨J,alignedPay⟩|⟨⟨J,a0⟩,alignedPay⟩|⟨J,alignedPay⟩|⟨J,alignedPay⟩|⟨J,alignedPay⟩;rcases alignedPay with K|K;linarith only[e2,e4,e6,e7,e3,e5,re,ut,ezr,erz,F,I,N,l,J,K];linarith only[e2,e4,e6,e9,e8,f0,e7,e3,e5,h.limit,ut,erz,F,I,N,K];rcases alignedPay with K|⟨K,a1⟩;linarith only[e2,e4,e6,e7,e3,e5,re,ut,ezr,erz,F,I,N,l,a0,K];linarith only[e2,e4,e6,e8,f0,e7,e3,e5,h.limit,ut,erz,hz.hw,F,I,N,a1];linarith only[e2,e4,e6,e8,f0,e7,e3,e5,ut,erz,hz.hw,F,I,N,l,J];rcases alignedPay with K|K;linarith only[e2,e4,e6,e7,e3,e5,re,ut,ezr,erz,F,I,N,l,J,K];linarith only[e2,e4,e6,e8,f0,e7,e3,e5,h.limit,ut,erz,hz.hw,F,I,N,K];rcases alignedPay with K|K;linarith only[e2,e4,e6,e7,e3,e5,re,ut,ezr,erz,F,I,N,l,J,K];linarith only[e2,e4,e6,e8,f0,e7,e3,e5,h.limit,ut,erz,hz.hw,F,I,N,K]
  ·linarith only[e2,e4,e6,e9,e8,f0,e7,h.q.ha,e3,h.pay.floor,rb,ezr,erz,F,I,j]
  ·rcases h.noGPay with D|⟨D,o⟩|D;linarith only[e9,e8,f0,h.b0,h.so,az,hz.hw,F,D];rcases h.cash67 with N|⟨N,W⟩;linarith only[D,N];linarith only[e2,e4,e6,e8,e7,h.q.ha,e3,e5,h.pay.floor,ez,ezr,erz,hz.hw,F,I,W];linarith only[e2,e4,e6,e9,e8,e3,e5,g0,ut,av,ez,ezr,erz,F,I,D]
  ·linarith only[e2,e4,h.q.he.2,h.q.hi,e3,e5,g2,ut,uk,ez,kz,kwz,F,I,j]
  ·linarith only[e2,e4,e6,h.q.he.2,h.q.hi,e3,g2,ut,uk,ez,kz,kwz,F,I,j]
  ·linarith only[e2,e4,e6,h.q.hi,e3,h.so,e5,g2,ut,uk,ez,kz,kwz,F,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e6:=h.pay.pos
  have e9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨F,I⟩|⟨F,I,j⟩|⟨F,I,j⟩|⟨F,I⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,e6,e9,ut,uv,uk,cm,hg,ie,I,D];linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e6,e9,av,cm,hg,F,I,D];linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,e6,um,ut,uv,cm,hg,ie,gr,I,j];rcases hf with D|D;linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,e6,um,ut,uv,cm,hg,ie,F,I,j,D];linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.cz,e6,e9,av,cm,hg,ie,ef,F,I,j,D];linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,e9,h.pay.floor,uv,av,cm,ie,gr,her,hw,F,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.he.1
  have e5:=h.pay.pos
  have e7:=h.q.hc
  have e9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain U|U:=h.step hg
  ·specialize eqn U
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,Q⟩|⟨O,Q,B,a4⟩|⟨O,Q,B,a4⟩|⟨O,Q,B⟩;rcases nu with D|D;linarith only[e7,e2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e5,e9,av,hg,hs,hL,hX,O,Q,D];linarith only[e7,e2,h.bi,h.so,h.cz,e5,um,ut,uv,hg,ie,hs,hL,hX,O,Q,D];rcases nu with D|D;linarith only[e7,e2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e5,e9,av,hg,hs,O,Q,B,a4,D];linarith only[e7,e2,h.bi,h.so,h.cz,e5,um,ut,uv,hg,ie,hs,O,Q,B,a4,D];rcases nu with D|D;linarith only[e7,e2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e5,e9,av,hg,hs,O,Q,B,a4,D];linarith only[e7,e2,h.bi,h.so,h.cz,e5,um,ut,uv,hg,ie,hs,O,Q,B,a4,D];linarith only[e7,e2,h.q.hi,h.q.hs,h.bi,h.cz,e5,e9,uk,ur,hs,rv,U,O,Q,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[e2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e5,e9,av,cm,hk,hL,hX,xmu,U,y,D];linarith only[e2,h.q.hi,h.bi,h.so,h.cz,e5,e9,ur,cm,ie,hs,rv,lmu,xmu,U,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.cz
  have e3:=h.q.hv.1
  have e4:=h.q.hc
  have e5:=h.bi
  have e6:=h.q.hX
  have e7:=h.q.hL
  have e8:=h.q.he.1
  have e9:=h.q.ha
  have f0:=h.q.hi
  have g0:=h.so
  have g1:=h.pay.pos
  have g2:=h.pay.pole.1
  have g3:=h.q.hv.2
  have g5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with U|⟨U,a6⟩|⟨U,a6⟩|⟨U,a6⟩
  ·specialize one U
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,Q,B,a4⟩|⟨O,Q,B⟩|⟨O,Q,B⟩|⟨O,Q⟩|⟨O,Q,B,a4⟩|⟨O,Q,B⟩|⟨O,Q,B,_⟩|⟨O,Q⟩
   ·linarith only[e3,g3,e9,h.b0,g0,hg,hw,high.eq,O]
   ·linarith only[e3,g3,e9,h.b0,g0,hg,hw,high.eq,O]
   ·linarith only[e4,e6,e3,e9,h.b0,g0,e2,g1,g2,av,hg,ie,hw,high.eq,O,Q,B]
   ·linarith only[e4,e7,e6,e8,f0,e3,e9,e5,g0,e2,g1,g2,av,hg,high.eq,O,Q]
   ·obtain D|D:=h.byR74 102;obtain N|N:=step53 r 204;linarith only[e3,g3,e9,h.b0,g0,hg,high.eq,O,N];rcases h.uCases with J|⟨J,a0,b4,a8,c1⟩;linarith only[e4,f0,h.b0,e2,g1,g2,yn,ya,hg,la,high.eq,O,Q,B,a4,D,N,J];linarith only[g5,e3,g3,h.b0,g0,hg,high.eq,O,D,b4];rcases h.uCases with N|⟨N,W,a5,l,c0⟩;linarith only[e4,e8,f0,e5,g0,e2,g1,g2,ie,U,O,Q,B,a4,D,N];linarith only[e4,e8,f0,e3,e5,g0,e2,g1,um,hg,high.eq,O,Q,B,a4,W,a5]
   ·obtain D|D:=h.byR74 89;obtain N|N:=step53 k 165;linarith only[e3,g3,e9,h.b0,g0,hg,high.eq,O,N];linarith only[e4,e7,e3,e9,h.b0,e2,g1,g2,av,hg,la,high.eq,O,Q,B,D,N];rcases h.uCases with N|⟨N,W,a5,l,c0⟩;rcases h.ueM high with ⟨J,a0⟩|J|⟨J,a0,b4,a8⟩|⟨J,a0,b4,a8⟩;obtain K|K:=h.byT74 0;linarith only[N,J,K];obtain S|S:=step53 k 166;linarith only[e4,e7,e3,h.b0,g0,e2,g1,ie,U,O,Q,B,D,N,K,S];linarith only[e4,e7,f0,e5,g0,e2,g1,ie,U,O,Q,B,D,N,K,S];linarith only[e4,e7,e8,f0,e5,e2,g1,g2,ie,high.eq,U,O,Q,B,D,N,J];linarith only[e4,e7,e8,f0,e3,e5,g0,e2,g1,g2,hg,high.eq,O,Q,B,N,a0];linarith only[e4,e7,g5,e3,h.b0,g0,e2,g2,h.pay.floor,hg,ie,high.eq,O,Q,B,N,b4];linarith only[e4,e7,e8,f0,e3,e5,g0,e2,g1,um,hg,high.eq,O,Q,B,W,a5]
   ·rcases h.ubv high with ⟨D,o⟩|⟨D,o,a3,s⟩|⟨D,o,a3,s⟩|⟨D,o,a3,s,b7⟩|⟨D,o,a3,s,b7⟩;linarith only[e4,e6,e8,e9,e5,e2,h.pay.floor,av,ie,lm,high.eq,high.w2,U,O,Q,B,o];linarith only[e4,e6,e8,e3,e5,e2,ut,ie,high.eq,high.w2,U,O,Q,B,D,o,s];linarith only[e4,e6,f0,e5,e2,ut,ie,lm,high.eq,high.w2,high.w5,U,O,Q,B,D,s];linarith only[e4,e6,e8,e3,e5,e2,ut,ie,lm,high.eq,U,O,Q,B,D,o,s];linarith only[e4,e6,e8,e3,e5,e2,ut,ie,lm,high.eq,U,O,Q,B,D,o,s]
   ·rcases se U O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,o⟩|⟨D,o,a3,s⟩|⟨D,o,a3,s⟩|⟨D,o,a3,s,b7⟩|⟨D,o,a3,s,b7⟩
     ·rcases h.cash67 with N|⟨N,W⟩
      ·linarith only[D,N]
      ·obtain J|J:=h.byR74 85
       ·obtain K|K:=h.byT74 215;obtain S|S:=step53 r 170;linarith only[e3,g3,e9,hg,ie,lm,S];rcases h.vCases with V|⟨V,b8,d6,d7,d0,d8⟩;rcases h.uCases with a2|⟨a2,d1,d2,d9,e0⟩;obtain a7|a7:=step53 k 277;obtain a9|a9:=step53 b 0;linarith only[e4,e7,e6,e2,lm,high.eq,U,O,Q,W,J,K,S,V,a2,a7,a9];linarith only[e4,e7,e6,e5,e2,lm,high.eq,U,O,Q,W,J,K,S,V,a2,a9];linarith only[e4,e7,e6,f0,e9,e5,e2,U,Q,eq7,W,J,K,S,V,a2,a7];linarith only[g5,e3,g3,hg,lm,J,d2];linarith only[D,d0];obtain S|S:=step53 r 170;linarith only[e3,g3,e9,hg,ie,lm,S];rcases h.vCases with V|⟨V,b8,d6,d7,d0,d8⟩;rcases h.uCases with a2|⟨a2,d1,d2,d9,e0⟩;obtain a7|a7:=step53 T 867;obtain a9|a9:=h.byT74 216;obtain b9|b9:=step53 p 798;obtain b3|b3:=step53 b 0;linarith only[e4,e7,e6,e2,lm,high.eq,U,O,Q,W,J,S,V,a2,a9,b9,b3];obtain c7|c7:=step53 p 795;linarith only[e3,un,ie,lm,high.eq,U,O,W,J,S,a9,c7];obtain d3|d3:=step53 k 276;linarith only[e3,g3,ie,lm,high.eq,U,O,d3];linarith only[g5,e5,un,high.eq,U,eq7,W,J,a9,b9,b3,d3];obtain b3|b3:=step53 b 0;linarith only[e4,e7,e6,e2,h.pay.floor,lm,high.eq,U,O,Q,J,K,S,V,a2,b9,b3];obtain c7|c7:=step53 k 276;linarith only[e3,g3,ie,lm,high.eq,U,O,c7];linarith only[e4,e7,e6,e5,e2,high.eq,U,Q,eq7,W,J,S,V,a2,a9,b3,c7];linarith only[un,a7,a9];obtain a9|a9:=step53 k 276;linarith only[e3,g3,ie,lm,high.eq,U,O,a9];obtain b9|b9:=step53 p 795;obtain b3|b3:=step53 b 0;linarith only[e4,e7,e6,e2,h.pay.floor,high.eq,U,Q,eq7,J,S,V,a2,a7,a9,b9,b3];linarith only[e4,e7,e6,e5,e2,h.pay.floor,high.eq,U,Q,eq7,W,J,S,V,a2,a9,b3];obtain b3|b3:=step53 b 0;linarith only[e4,e7,e6,e2,h.pay.floor,lm,high.eq,U,O,Q,J,S,V,a2,a7,b9,b3];linarith only[e4,e7,e6,e5,e2,high.eq,U,Q,eq7,W,J,S,V,a2,a9,b9,b3];linarith only[g5,e3,g3,hg,lm,J,d2];linarith only[un,K,d0]
       ·rcases h.vCases with K|⟨K,a1,b1,b5,c5,c8⟩;rcases h.uCases with S|⟨S,b2,c9,d4,d5⟩;obtain V|V:=step53 p 816;obtain a2|a2:=step53 T 852;obtain a7|a7:=step53 k 277;linarith only[e3,un,ie,lm,high.eq,high.w5,U,O,W,V,a2,a7];linarith only[e4,e7,e6,e5,e2,h.pay.floor,ie,high.eq,U,Q,eq7,W,K,S,V,a2,a7];obtain a7|a7:=step53 k 277;obtain a9|a9:=ubS (ubj a) (by decide) 1;linarith only[e3,ay,ie,lm,high.eq,U,O,J,a7,a9];obtain b9|b9:=h.byT74 214;obtain b3|b3:=step53 r 172;linarith only[e3,ya,hg,ie,lm,J,a9,b3];linarith only[e4,e7,e6,e3,e5,e2,ie,high.eq,high.w5,U,O,Q,W,S,a7,b9,b3];obtain b3|b3:=step53 r 172;linarith only[e3,ya,hg,ie,lm,J,a9,b3];linarith only[e4,e7,e6,e3,e5,e2,h.pay.floor,ie,high.eq,high.w5,U,O,Q,W,S,a7,b3];linarith only[e4,e7,e6,e5,e2,h.pay.floor,ie,high.eq,U,Q,eq7,W,J,K,S,V,a7];obtain a2|a2:=step53 k 277;linarith only[e4,e7,e6,e3,e5,e2,ie,high.eq,high.w5,U,O,Q,W,J,S,V,a2];linarith only[e4,e7,e6,e8,f0,e5,e2,h.pay.floor,high.eq,U,Q,eq7,W,J,K,S,a2];obtain V|V:=step53 k 277;obtain a2|a2:=ubS (ubj a) (by decide) 1;linarith only[e3,ay,ie,lm,high.eq,U,O,J,V,a2];obtain a7|a7:=step53 r 172;linarith only[e3,ya,hg,ie,lm,J,a2,a7];obtain a9|a9:=step53 e 0;linarith only[e3,ie,high.w5,U,O,V,a7,a9];linarith only[e4,e7,e6,g3,e5,e2,h.pay.floor,um,high.eq,high.w5,U,O,Q,W,K,a7,a9];obtain a2|a2:=step53 r 172;linarith only[hg,high.eq,eq7,c9,V,a2];linarith only[e4,e7,e6,e8,f0,e5,e2,h.pay.floor,um,high.eq,U,Q,eq7,W,K,V,a2];linarith only[D,c5]
     ·obtain N|N:=h.byR74 85;obtain J|J:=step53 r 170;linarith only[e3,g3,e9,hg,lm,high.eq,o,J];rcases h.vCases with K|⟨K,a1,b1,b5,c5,c8⟩;linarith only[e4,e7,e6,e5,e2,ut,high.eq,U,O,Q,D,o,a3,s,N,J,K];linarith only[g5,g3,hg,high.eq,high.w2,N,K,a1];linarith only[e4,e7,e6,f0,e5,e2,ut,ie,high.eq,U,O,Q,D,o,a3,s,N]
     ·rcases h.vCases with N|⟨N,W,a5,l,c0,c6⟩;obtain J|J:=step53 b 0;obtain K|K:=step53 k 277;linarith only[g5,lm,high.eq,U,O,o,N,K];linarith only[e4,e7,e6,f0,e9,e2,ut,high.eq,U,Q,eq7,D,a3,s,N,J,K];linarith only[g5,e5,o,N,J];linarith only[g5,f0,high.w2,a3,N,W]
     ·linarith only[e4,e7,e6,e8,e3,e5,e2,ut,ie,lm,high.eq,U,O,Q,D,o,s]
     ·linarith only[e4,e7,e6,e8,e3,e5,e2,ut,ie,lm,high.eq,U,O,Q,D,o,s]
    ·linarith only[e4,e7,e6,e8,e9,e5,e2,g2,h.pay.floor,av,ie,lm,high.eq,high.w2,U,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 U with D|⟨D,o⟩|D;linarith only[e7,e6,e8,f0,e3,e9,e5,g0,e2,g1,g2,av,high.eq,U,a6,y,D];linarith only[e6,e8,f0,e3,e9,e5,g0,e2,g1,g2,av,high.eq,U,a6,y,D,o];linarith only[e7,e6,e8,e9,e5,e2,g2,h.pay.floor,av,ie,lm,high.eq,high.w2,U,a6,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 U with D|⟨D,o,a3⟩|D;linarith only[e7,e6,e8,f0,e3,e9,e5,g0,e2,g1,g2,av,high.eq,U,a6,y,D];linarith only[e8,f0,e9,e5,g0,e2,g1,g2,av,lm,high.eq,high.w2,U,a6,y,o,a3];linarith only[e7,e6,e8,e9,e5,e2,g2,h.pay.floor,av,ie,lm,high.eq,high.w2,U,a6,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e7,e6,e8,f0,e3,e9,e5,g0,e2,g1,g2,av,cm,high.eq,high.w2,a6,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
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
theorem uBXs:Rules53 .a 128 ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.bi
  have e4:=h.q.hL
  have e5:=h.cz
  have e6:=h.q.hX
  have e7:=h.q.hv.1
  have e8:=h.q.hr
  have e9:=h.q.hv.2
  have f0:=h.q.hi
  have g0:=h.so
  have g1:=h.pay.pos
  have g2:=h.q.he.1
  have g3:=h.q.he.2
  have g4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨F,I,j,b6⟩|⟨F,I,j,b6,c3⟩|⟨F,I⟩|⟨F,I,j⟩|⟨F,I⟩|⟨F,I,j⟩|⟨F,I,j⟩|⟨F,I⟩
  ·linarith only[e2,f0,e3,g0,e5,g1,g4,un,ue,ezr,erz,F,I,j,b6]
  ·linarith only[e2,f0,e3,g0,g1,g4,un,ue,ezr,erz,F,I,j,b6,c3]
  ·rcases h.fix with D|⟨D,o,a3⟩
   ·rcases h.ucJ with ⟨N,W⟩|⟨N,W⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩|⟨N,W,a5,l⟩;linarith only[D,N];linarith only[e2,e4,e6,e7,e9,e3,e5,h.limit,ut,rb,ez,ezr,F,I,D,W];rcases h.ucM with J|J|J|J|⟨J,a0⟩|J|J|J;linarith only[D,J];linarith only[W,J];linarith only[e2,e4,e6,e7,e8,e3,e5,ut,ez,erz,F,I,D,a5,l,J];linarith only[e2,e4,e6,g2,e7,e8,e3,e5,h.limit,ut,ez,erz,F,I,D,J];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,h.limit,ut,ezr,erz,F,I,D,a0];linarith only[e2,e4,e6,g2,e7,e9,e8,e3,e5,ut,erz,F,I,D,a5,J];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,h.limit,re,ut,erz,F,I,D,J];linarith only[e2,e4,e6,g2,e7,e9,e3,e5,h.limit,g4,un,ezr,erz,F,I,J];rcases h.zero66 with J|J|J|J;linarith only[D,J];linarith only[W,J];rcases h.ucM with K|K|K|K|⟨K,a1⟩|K|K|K;linarith only[D,K];linarith only[W,K];rcases h.zero67 with S|S|S|⟨S,b2⟩|S|S|S;linarith only[D,S];linarith only[W,S];linarith only[e2,e4,e6,g2,e8,e3,e5,ut,erz,hz.hw,F,I,D,l,K,S];linarith only[e2,e4,e6,e8,e3,e5,ut,ezr,erz,F,I,D,l,J,K,b2];linarith only[e2,e4,e6,e8,e3,e5,ut,ezr,erz,F,I,D,l,J,K,S];linarith only[e2,e4,e6,e8,e3,e5,ut,ezr,erz,F,I,D,l,J,K,S];linarith only[e2,e4,e6,e8,e3,e5,ut,ezr,erz,F,I,D,l,J,K,S];linarith only[e2,e4,e6,g2,e7,e9,e8,e3,e5,h.limit,ut,erz,F,I,D,K];linarith only[e2,e4,e6,e9,e8,e3,e5,h.limit,ut,erz,F,I,D,J,K,a1];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,ut,erz,F,I,D,l,J,K];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,h.limit,ut,erz,F,I,D,J,K];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,h.limit,ut,erz,F,I,D,J,K];linarith only[e2,e4,e6,g3,f0,e7,e3,e5,g4,un,ezr,erz,F,I,l,J];linarith only[e2,e4,e6,e7,e3,e5,g4,ut,ez,ezr,erz,hz.hw,F,I,a5,l];rcases h.noGPay with J|⟨J,a0⟩|J;linarith only[g2,e7,e9,h.b0,g0,az,hz.hw,F,J];linarith only[D,J];rcases h.ufO N W with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with S|S;linarith only[e2,e4,e6,g2,e7,e8,e3,e5,ut,erz,F,I,D,l,K,S];linarith only[e2,e4,e6,g2,e7,e8,e3,e5,h.limit,ut,ez,erz,F,I,D,S];rcases alignedPay with S|⟨S,b2⟩;linarith only[e2,e4,e6,e8,e3,e5,re,ut,ezr,erz,F,I,D,K,a1,S];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,h.limit,ut,ez,erz,F,I,D,b2];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,ut,erz,hz.hw,F,I,D,l,K];rcases alignedPay with S|S;linarith only[e2,e4,e6,e8,e3,e5,re,ut,ezr,erz,F,I,D,l,K,S];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,h.limit,ut,ez,erz,F,I,D,S];rcases alignedPay with S|S;linarith only[e2,e4,e6,e8,e3,e5,re,ut,ezr,erz,F,I,D,l,K,S];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,h.limit,ut,ez,erz,F,I,D,S];rcases h.noGPay with J|⟨J,a0⟩|J;linarith only[g2,e7,e9,h.b0,g0,az,hz.hw,F,J];linarith only[D,J];rcases h.ufO N W with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with S|S;linarith only[e2,e4,e6,g2,e7,e8,e3,e5,ut,erz,F,I,D,l,K,S];linarith only[e2,e4,e6,g2,e7,e9,e8,e3,e5,h.limit,ut,erz,F,I,D,S];rcases alignedPay with S|⟨S,b2⟩;linarith only[e2,e4,e6,e8,e3,e5,re,ut,ezr,erz,F,I,D,l,a1,S];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,h.limit,ut,ez,erz,F,I,D,b2];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,ut,erz,hz.hw,F,I,D,l,K];rcases alignedPay with S|S;linarith only[e2,e4,e6,e8,e3,e5,re,ut,ezr,erz,F,I,D,l,K,S];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,h.limit,ut,ez,erz,F,I,D,S];rcases alignedPay with S|S;linarith only[e2,e4,e6,e8,e3,e5,re,ut,ezr,erz,F,I,D,l,K,S];linarith only[e2,e4,e6,e7,e9,e8,e3,e5,h.limit,ut,ez,erz,F,I,D,S]
   ·rcases h.cash67 with N|⟨N,W⟩;linarith only[D,N];linarith only[e2,e4,e6,g2,e7,e8,e3,e5,h.pay.floor,av,ur,ezr,erz,F,I,W]
  ·linarith only[e2,e4,e6,e7,e9,e3,h.pay.floor,re,rb,ez,ezr,az,hz.hw,F,I,j]
  ·linarith only[e2,e4,e6,e7,e9,e3,e5,h.pay.floor,re,rb,ez,ezr,az,hz.hw,F,I]
  ·rcases h.vCases with D|⟨D,o,a3,s,b7,c4⟩
   ·rcases h.fix with N|⟨N,W,a5⟩;obtain J|J:=h.byR74 15;linarith only[e7,ez,kwz,F,J];rcases h.ucJ with ⟨K,a1⟩|⟨K,a1⟩|⟨K,a1,b1,b5⟩|⟨K,a1,b1,b5⟩|⟨K,a1,b1,b5⟩|⟨K,a1,b1,b5⟩|⟨K,a1,b1,b5⟩;linarith only[N,K];obtain S|S:=ubS (ubj a) (by decide) 0;obtain V|V:=step53 w 0;linarith only[e2,e4,f0,e3,e5,g1,ut,kwz,F,I,j,D,N,J,V];linarith only[e2,e4,e7,h.b0,g0,e5,g1,ut,ay,ez,I,j,N,J,a1,S,V];obtain V|V:=step53 w 0;linarith only[e2,e4,f0,e3,e5,g1,ut,kwz,F,I,j,D,N,J,V];linarith only[e2,e4,g3,e7,h.b0,g0,e5,g1,ut,ez,F,I,j,N,V];linarith only[e2,e4,g3,e3,g0,e5,h.pay.floor,ut,ez,F,I,j,D,N,a1,b1];linarith only[e2,e4,g3,f0,e3,g0,e5,ut,F,I,j,D,N,a1,b1,b5];linarith only[e2,e4,g3,e3,g0,e5,h.pay.floor,ut,ez,F,I,j,D,N,a1,b1];linarith only[e2,e4,g3,f0,e3,g0,e5,ut,F,I,j,D,N,a1,b1,b5];linarith only[e2,e4,g3,f0,e3,g0,e5,ut,F,I,j,D,N,a1,b1,b5];rcases h.cash67 with J|⟨J,a0⟩;linarith only[N,J];rcases h.uCases with K|⟨K,a1,b1,b5,c5⟩;obtain S|S:=h.byR74 15;linarith only[e7,ez,kwz,F,S];obtain V|V:=h.byT74 0;linarith only[N,K,V];linarith only[e2,e4,g3,f0,e3,g0,e5,g1,F,I,j,D,K,S,V];obtain S|S:=h.byR74 15;linarith only[e7,ez,kwz,F,S];obtain V|V:=step53 T 10;linarith only[e2,e4,g3,f0,e3,e5,uk,F,I,j,D,a0,K,b1,S,V];linarith only[e2,e4,g3,f0,e3,e5,g1,um,uk,I,j,D,S,V]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
    rcases h.neg hz with N|⟨N,W⟩;linarith only[e2,e4,f0,e3,e5,g1,g4,F,I,j,D,s,c4,ve,N];linarith only[e2,e4,f0,e3,e5,g1,g4,kz,F,I,j,D,c4,ve,W]
  ·linarith only[e2,e4,e6,f0,e3,g1,ut,uv,uk,ez,kz,kwz,F,I,j]
  ·linarith only[e2,e4,e6,f0,e3,e5,g1,ut,uv,uk,ez,kz,kwz,F,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e6:=h.pay.pos
  have e7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨F,I⟩|⟨F,I,j⟩|⟨F,I,j⟩|⟨F,I⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,e6,e7,un,uv,uk,cm,hg,ie,I,D];linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e6,e7,av,cm,hg,F,I,D];rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,e6,e7,ut,uv,cm,hg,ie,F,j,D];linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,e6,e7,av,cm,hg,I,j,D];linarith only[h.q.hX,h.b0,h.bi,h.so,h.cz,e6,ut,uv,cm,hg,ie,gr,her,F,I,j];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.cz,e7,h.pay.floor,uv,av,cm,ie,gr,her,hw,F,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hi
  have e3:=h.bi
  have e4:=h.so
  have e5:=h.cz
  have e6:=h.pay.pos
  have e7:=h.pay.pole.1
  have e8:=h.q.he.1
  have e9:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain U|U:=h.step hg
  ·specialize eqn U
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,Q⟩|⟨O,Q,B,a4⟩|⟨O,Q,B,a4⟩|⟨O,Q,B⟩;rcases nu with D|D;linarith only[e9,e8,e2,h.q.hv.1,h.q.ha,e3,e4,e5,e6,e7,av,hg,hk,hL,hX,O,Q,D];linarith only[e9,e2,e3,e4,e5,e6,e7,ut,uv,hg,ie,hk,hL,hX,O,Q,D];rcases nu with D|D;linarith only[e9,e8,e2,h.q.hv.1,h.q.ha,e3,e4,e5,e6,e7,av,hg,hk,O,Q,B,a4,D];linarith only[e9,e2,e3,e4,e5,e6,e7,ut,uv,hg,ie,hk,O,Q,B,a4,D];rcases nu with D|D;linarith only[e9,e8,e2,h.q.hv.1,h.q.ha,e3,e4,e5,e6,e7,av,hg,hk,O,Q,B,a4,D];linarith only[e9,e2,e3,e4,e5,e6,e7,ut,uv,hg,ie,hk,O,Q,B,a4,D];linarith only[e9,e8,e2,h.q.hr,e3,e4,e5,e6,ut,ur,hk,rv,U,O,Q,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[e8,e2,h.q.hv.1,h.q.ha,e3,e4,e5,e6,e7,av,ur,cm,hs,lmu,xmu,U,y,D];rcases uca nuq with N|⟨N,W⟩;linarith only[e2,e3,e4,e5,e6,e7,ut,uv,cm,ie,hk,lmu,xmu,U,y,D,N];rcases h.bucket hg with J|⟨J,a0⟩|⟨J,a0⟩|⟨J,a0⟩;linarith only[U,J];linarith only[e8,e2,h.q.hr,e3,e4,e5,e6,ut,ur,hk,rv,xmu,U,y,N,W,a0];linarith only[e8,e2,h.q.hr,e3,e4,e5,e6,ut,ur,hk,rv,xmu,y,N,W,J,a0];linarith only[e8,e2,e3,e4,e5,e6,e7,ur,cm,hk,rv,xmu,y,D,N,W,a0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.cz
  have e3:=h.q.hc
  have e4:=h.q.hv.1
  have e5:=h.q.hX
  have e6:=h.bi
  have e7:=h.pay.pos
  have e8:=h.q.hL
  have e9:=h.q.hi
  have g0:=h.pay.pole.1
  have g1:=h.q.he.1
  have g3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with U|⟨U,a6⟩|⟨U,a6⟩|⟨U,a6⟩
  ·specialize one U
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,Q,B,a4⟩|⟨O,Q,B⟩|⟨O,Q,B⟩|⟨O,Q⟩|⟨O,Q,B,a4⟩|⟨O,Q,B⟩|⟨O,Q,B,_⟩|⟨O,Q⟩
   ·linarith only[e4,g3,h.q.ha,h.b0,h.so,hg,hw,high.eq,O]
   ·linarith only[e4,g3,h.q.ha,h.b0,h.so,hg,hw,high.eq,O]
   ·linarith only[e3,e5,e4,h.b0,h.so,e2,e7,g0,av,hg,ie,la,hw,high.eq,O,Q,B]
   ·linarith only[e3,e8,e5,g1,e9,e4,h.b0,h.so,e2,e7,g0,av,hg,la,high.eq,O,Q]
   ·linarith only[e3,g1,e9,e4,h.b0,h.so,e2,e7,g0,av,hg,la,high.eq,O,Q,B,a4]
   ·obtain D|D:=step53 r 89;linarith only[e3,e8,e4,h.b0,e2,e7,g0,un,av,hg,ie,la,high.eq,O,Q,B,D];rcases h.vCases with N|⟨N,W,a5,l,c0,c6⟩;rcases h.uCases with J|⟨J,a0,b4,a8,c1⟩;obtain K|K:=step53 a 0;linarith only[e3,e8,g1,e9,e6,e2,e7,g0,high.eq,U,O,Q,B,D,N,J,K];obtain S|S:=step53 k 83;linarith only[e3,e8,e4,h.b0,h.so,e2,e7,g0,ie,U,O,Q,B,D,J,S];linarith only[e3,e8,g1,e9,e6,e2,e7,g0,hg,high.eq,O,Q,B,N,J,K,S];linarith only[e3,e8,g1,e9,e6,h.so,e2,e7,um,hg,high.eq,O,Q,B,N,a0,b4];linarith only[e3,e8,e9,e6,h.so,e2,e7,g0,hg,ie,high.eq,O,Q,B,N,W,c6]
   ·rcases h.ubv high with ⟨D,o⟩|⟨D,o,a3,s⟩|⟨D,o,a3,s⟩|⟨D,o,a3,s,b7⟩|⟨D,o,a3,s,b7⟩;rcases h.cash67 with N|⟨N,W⟩;linarith only[D,N];linarith only[e3,e5,g1,e9,e6,e2,h.pay.floor,av,ie,lm,high.eq,high.w2,U,O,Q,B,W];obtain N|N:=h.byR74 42;obtain J|J:=step53 p 373;linarith only[h.q.he.2,e4,g3,high.eq,U,O,o,s,N,J];linarith only[e3,e5,h.q.ha,e6,e2,ut,lm,high.eq,high.w2,U,O,Q,B,D,a3,N,J];linarith only[e3,e5,e9,e6,e2,ut,ie,high.eq,U,O,Q,B,D,o,a3,s,N];rcases h.vCases with N|⟨N,W,a5,l,c0,c6⟩;linarith only[e3,e5,h.q.he.2,h.q.ha,e6,e2,ut,lm,high.eq,U,O,Q,B,D,o,s,N];linarith only[h.q.he.2,e9,high.w2,a3,N,W];linarith only[e3,e5,g1,e4,e6,e2,ut,ie,lm,high.eq,U,O,Q,B,D,o,s];linarith only[e3,e5,g1,e4,e6,e2,ut,ie,lm,high.eq,U,O,Q,B,D,o,s]
   ·rcases se U O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[e3,e8,e5,e4,g3,e6,e2,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,U,O,Q]
    ·linarith only[e3,e8,e5,e4,g3,e6,e2,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,U,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e8,e5,g1,e9,h.b0,h.so,e2,e7,g0,av,lm,la,high.eq,high.w2,U,a6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e8,e5,g1,e9,h.b0,h.so,e2,e7,g0,av,lm,la,high.eq,high.w2,U,a6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e8,e5,g1,e9,e4,e6,h.so,e2,e7,g0,av,la,high.eq,high.w2,U,a6,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
