import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
section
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
theorem uChJ:MixRules62 .aux 32 ⟨40000003000,16341214572,-39999997000,9689104149,21744602718,31433706467,206204487,0,9476556034,120,1097540355,2195080901,-20094063849,4845650084,1531073502,0,206182762⟩ 807608346:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.q.he.1
  have f0:=h.bi
  have g0:=h.q.hL
  have g1:=h.cz
  have g2:=h.q.hv.2
  have g3:=h.q.hr
  have g4:=h.q.hv.1
  have g5:=h.pay.pole.1
  have g6:=h.pay.pos
  have g7:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,N,b1,c3⟩|⟨J,N⟩|⟨J,N⟩|⟨J,N⟩|⟨J,N⟩
  ·have mixZ:=uo5 (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨F,Q,s,a2⟩|⟨F,Q,s,a2,b3⟩;linarith only[e8,e9,g7,g3,f0,g1,g6,g5,uk,ezr,kz,J,N,c3,a2];linarith only[e8,e9,g7,g3,f0,g6,g5,uk,ezr,kz,J,N,c3,a2,b3]
  ·have mixZ:=ukU (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨F,Q⟩|⟨F,Q,s⟩
   ·rcases h.noGPay with D|⟨D,U⟩|D
    ·rcases h.ucJ with ⟨I,j⟩|⟨I,j⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩;rcases h.cash67 with K|⟨K,a1⟩;linarith only[I,K];linarith only[e8,g0,e9,g4,g3,f0,g1,g6,av,ezr,erz,J,N,Q,D,a1];linarith only[e8,g0,e9,g4,g2,h.so,g1,h.limit,g6,ut,J,N,Q,D,I,j];rcases h.ucM with K|K|K|K|⟨K,a1⟩|K|K|K;linarith only[I,K];linarith only[j,K];linarith only[e8,g0,e9,g3,f0,g1,g5,un,ezr,hz.hw,J,N,Q,a8,a3,K];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,K];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,a1];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,ut,erz,J,N,Q,I,a8,K];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,K];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,K];rcases h.ufO I j with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g2,f0,g1,h.limit,ut,ezr,erz,hz.hw,J,N,Q,I,O];rcases alignedPay with O|⟨O,a6⟩;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,a1,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,a6];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,ut,erz,J,N,Q,I,a3,K];rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,O];rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,ut,erz,J,N,Q,I,a8,a3];rcases h.ufO I j with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with O|O;linarith only[e8,g0,e9,g3,f0,g1,g5,un,ezr,J,N,Q,D,a3,K,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,O];rcases alignedPay with O|⟨O,a6⟩;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,a1,O];linarith only[e8,g0,e9,g4,g2,f0,g1,h.limit,g5,un,ezr,J,N,Q,O,a6];linarith only[e8,g0,e9,g4,g2,f0,g1,g5,un,ezr,hz.hw,J,N,Q,a3,K];rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,f0,g1,h.limit,g5,un,ezr,hz.hw,J,N,Q,O];rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,f0,g1,h.limit,g5,un,ezr,erz,J,N,Q,O];rcases h.ufO I j with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,O];rcases alignedPay with O|⟨O,a6⟩;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,a1,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,a6];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,ut,erz,J,N,Q,I,a3,K];rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,O];rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,O]
    ·rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];linarith only[e8,g0,e9,g4,g3,f0,g1,g6,h.pay.floor,av,ezr,erz,J,N,Q,j]
    ·rcases h.ucJ with ⟨I,j⟩|⟨I,j⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩;rcases h.cash67 with K|⟨K,a1⟩;linarith only[I,K];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,av,erz,az,J,N,Q,D,a1];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,J,N,Q,D,I,j];rcases h.ucM with K|K|K|K|⟨K,a1⟩|K|K|K;linarith only[I,K];linarith only[j,K];linarith only[e8,g0,e9,g3,f0,g1,g5,un,ezr,hz.hw,J,N,Q,a8,a3,K];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,K];linarith only[e8,g0,e9,g2,g3,f0,g1,h.limit,g5,ut,ezr,J,N,Q,K,a1];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,ut,erz,J,N,Q,I,a8,K];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,K];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,K];rcases h.neg hz with K|⟨K,a1⟩;rcases h.ufO I j with ⟨O,alignedPay⟩|⟨⟨O,a6⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with B|B;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,O,B];linarith only[e8,g0,e9,g2,f0,g1,h.limit,ut,ezr,erz,hz.hw,J,N,Q,I,B];rcases alignedPay with B|⟨B,b7⟩;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,a6,B];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,b7];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,ut,erz,J,N,Q,I,a3,O];rcases alignedPay with B|B;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,O,B];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,B];rcases alignedPay with B|B;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,O,B];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,B];rcases h.zero67 with O|O|O|⟨O,a6⟩|O|O|O;linarith only[I,O];linarith only[j,O];linarith only[e8,g0,e9,g7,g3,f0,g1,h.limit,g5,un,ezr,J,N,Q,K,O];linarith only[e8,g0,e9,g2,g3,f0,g1,h.limit,g5,un,ezr,J,N,Q,K,a6];linarith only[e8,g0,e9,g2,g3,h.q.ha,f0,g1,g5,un,ezr,J,N,Q,K,O];linarith only[e8,g0,e9,g2,g3,f0,g1,h.limit,g5,un,ezr,J,N,Q,K,O];linarith only[e8,g0,e9,g2,g3,f0,g1,h.limit,g5,un,ezr,J,N,Q,K,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,ut,erz,J,N,Q,I,a8,a3];rcases h.ufO I j with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with O|O;linarith only[e8,g0,e9,g3,f0,g1,g5,un,ezr,hz.hw,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,O];rcases alignedPay with O|⟨O,a6⟩;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,a1,O];linarith only[e8,g0,e9,g4,g2,f0,g1,h.limit,g5,un,ezr,J,N,Q,O,a6];linarith only[e8,g0,e9,g4,g2,f0,g1,g5,un,ezr,hz.hw,J,N,Q,a3,K];rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,f0,g1,h.limit,g5,un,ezr,hz.hw,J,N,Q,O];rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,f0,g1,h.limit,g5,un,ezr,erz,J,N,Q,O];rcases h.ufO I j with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,O];rcases alignedPay with O|⟨O,a6⟩;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,a1,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,a6];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,ut,erz,J,N,Q,I,a3,K];rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,O];rcases alignedPay with O|O;linarith only[e8,g0,e9,g2,g3,f0,g1,g5,un,ezr,J,N,Q,a3,K,O];linarith only[e8,g0,e9,g4,g2,g3,f0,g1,h.limit,ut,erz,J,N,Q,I,O]
   ·linarith only[e8,g0,e9,g3,f0,g6,g5,un,rb,ezr,hz.hw,J,N,Q,s]
  ·have mixZ:=uih (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨F,Q⟩
   ·rcases h.fix with D|⟨D,U,a0⟩;rcases h.noGPay with I|⟨I,j⟩|I;linarith only[e8,g0,e9,g4,g2,f0,g1,g6,ut,erz,az,J,N,Q,D,I];linarith only[D,I];linarith only[e8,g0,e9,g4,g2,g3,h.q.ha,f0,g1,ut,erz,J,N,Q,D,I];linarith only[e8,g0,e9,g4,g2,g3,h.q.ha,f0,g1,h.pay.floor,ezr,erz,J,N,Q,a0]
  ·rcases h.fix with F|⟨F,Q,s⟩
   ·have mixZ:=uiS (by decide) J mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨D,U⟩
    ·linarith only[e8,g0,e9,g4,g2,g3,f0,g1,ut,rb,erz,J,N,F,U]
   ·rcases h.cash67 with D|⟨D,U⟩
    ·linarith only[F,D]
    ·have mixZ:=uiS (by decide) J mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨I,j⟩
     ·linarith only[e8,g0,e9,g4,g2,g3,h.q.ha,f0,g1,h.pay.floor,ezr,erz,J,N,U,j]
  ·have mixZ:=ums (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨F,Q,s⟩|⟨F,Q,s⟩|⟨F,Q⟩
   ·rcases h.vCases with D|⟨D,U,a0,o,b4,c4⟩
    ·rcases h.cash67 with I|⟨I,j⟩;obtain K|K:=h.byR74 3;linarith only[g4,ez,kwz,J,K];linarith only[e8,g0,e9,g7,f0,h.so,g1,g6,ut,kwz,N,s,D,I,K];rcases h.uCases with K|⟨K,a1,a9,b8,c2⟩;obtain O|O:=h.byR74 3;linarith only[g4,ez,kwz,J,O];linarith only[e8,g0,e9,g7,f0,h.so,g1,g6,kwz,N,s,D,I,K,O];linarith only[e8,g0,e9,g2,f0,g1,g6,uk,kwz,J,N,s,D,j,K,a9]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     rcases h.neg hz with I|⟨I,j⟩;linarith only[e8,g0,e9,g7,f0,g1,g6,g5,J,N,s,D,o,c4,I];linarith only[e8,g0,e9,g7,f0,g1,g6,g5,kz,J,N,s,D,c4,j]
   ·linarith only[e8,g0,e9,g2,f0,g6,ut,uv,uk,kz,kwz,J,N,Q,s]
   ·linarith only[e8,g0,e9,g2,f0,g1,g6,ut,uv,uk,kz,kwz,N,F,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.bi
  have e9:=h.cz
  have f0:=h.q.hL
  have g0:=h.q.he.1
  have g1:=h.pay.pos
  have g2:=h.so
  have g3:=h.pay.pole.1
  have g4:=h.q.hi
  have g5:=h.q.ha
  have g6:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,N⟩|⟨J,N⟩|⟨J,N,b1⟩|⟨J,N,b1⟩|⟨J,N⟩
  ·rcases hf with F|F;rcases ucN mix hp with ⟨D,U⟩|⟨D,U,a0⟩|⟨D,U,a0⟩|⟨D,U⟩;linarith only[f0,g6,h.q.hv.2,e8,e9,g1,g3,h.pay.floor,ut,av,uk,cm,hg,ie,N,F,U];linarith only[f0,g0,g4,e8,g2,e9,g1,um,ut,cm,hg,ie,N,F,D,a0];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨D,U⟩|⟨D,U,a0⟩|⟨D,U,a0⟩|⟨D,U⟩;linarith only[f0,g0,g6,g5,e8,g2,e9,g1,g3,av,cm,hg,ie,J,N,F,U];linarith only[f0,g0,g6,g5,e8,g2,e9,g1,g3,av,cm,hg,ie,J,N,F,a0];linarith only[J,D];linarith only[J,D]
  ·rcases h.far1 hg more J with F|F;rcases ucN mix hp with ⟨D,U⟩|⟨D,U,a0⟩|⟨D,U,a0⟩|⟨D,U⟩;linarith only[J,D];rcases hf with I|I;linarith only[f0,g0,g4,e8,g2,e9,g1,um,ut,cm,hg,ie,J,N,a0,I];obtain K|K:=h.byR74 17;linarith only[f0,g6,e8,g2,e9,g1,g3,un,av,cm,hg,ie,J,N,a0,I,K];rcases h.uCases with O|⟨O,a6,b5,b9,c6⟩;rcases h.bucket hg with B|⟨B,b7⟩|⟨B,b7⟩|⟨B,b7⟩;linarith only[h.q.hc,f0,g0,g4,e8,g2,e9,g1,g3,ie,J,N,a0,K,O,B];linarith only[f0,g0,g4,g5,e8,g2,e9,g1,g3,ie,J,N,a0,I,O,B,b7];linarith only[f0,g0,g4,g5,e8,g2,e9,g1,g3,ie,J,N,a0,I,O,B,b7];linarith only[f0,g0,g4,g5,e8,g2,e9,g1,g3,ie,J,N,a0,I,O,B,b7];linarith only[f0,g0,e8,g2,e9,g1,um,uv,cm,hg,ie,J,N,a0,I,a6,b5];linarith only[J,D];linarith only[J,D];rcases hf with D|D;rcases h.bucket hg with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩;linarith only[F,I];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[f0,g0,e8,g2,e9,g1,um,ut,uv,ie,J,N,F,D,j,a9];linarith only[J,K];linarith only[J,K];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[f0,g0,e8,g2,e9,g1,um,ut,uv,ie,J,N,D,I,j,a9];linarith only[J,K];linarith only[J,K];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[f0,g0,e8,g2,e9,g1,um,ut,uv,ie,J,N,D,I,j,a9];linarith only[J,K];linarith only[J,K];rcases h.bucket hg with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩;linarith only[F,I];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[f0,g0,g6,g5,e8,g2,e9,g1,g3,av,ie,J,N,F,D,j,a9];linarith only[J,K];linarith only[J,K];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[f0,g0,g6,g5,e8,g2,e9,g1,g3,av,ie,J,N,D,I,j,a9];linarith only[J,K];linarith only[J,K];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[f0,g0,g6,g5,e8,g2,e9,g1,g3,av,ie,J,N,D,I,j,a9];linarith only[J,K];linarith only[J,K]
  ·rcases ucN mix hp with ⟨F,Q⟩|⟨F,Q,s⟩|⟨F,Q,s⟩|⟨F,Q⟩;linarith only[J,F];linarith only[J,Q];rcases hf with D|D;linarith only[g0,e8,g2,e9,g1,um,ut,uv,cm,hg,ie,J,b1,Q,s,D];linarith only[g0,g4,e8,e9,g1,g3,un,av,cm,hg,ie,ef,J,b1,Q,s,D];linarith only[f0,g0,g4,e8,e9,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,b1,F,Q]
  ·rcases ucN mix hp with ⟨F,Q⟩|⟨F,Q,s⟩|⟨F,Q,s⟩|⟨F,Q⟩;linarith only[J,F];linarith only[J,Q];linarith only[J,F];linarith only[f0,g0,g4,e8,e9,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,J,b1,Q]
  ·rcases ucN mix hp with ⟨F,Q⟩|⟨F,Q,s⟩|⟨F,Q,s⟩|⟨F,Q⟩;linarith only[J,F];linarith only[J,Q];linarith only[J,F];linarith only[f0,g0,g4,e8,e9,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,J,N,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.bi
  have e9:=h.cz
  have f0:=h.pay.pos
  have g0:=h.q.he.1
  have g1:=h.q.hc
  have g2:=h.pay.pole.1
  have g4:=h.q.hi
  have g5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain S|S:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) S cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨V,W⟩,mixCell,jetCell⟩|⟨⟨V,W,l,a7⟩,mixCell,jetCell⟩|⟨⟨V,W,l,a7⟩,mixCell,jetCell⟩|⟨⟨V,W,l⟩,mixCell,jetCell⟩
   ·rcases nu with F|F
    ·have D:=F
     obtain ⟨I,j⟩:=mixCell
     linarith only[g1,g0,g5,h.q.ha,e8,h.so,e9,f0,g2,av,hg,ie,hs,hL,W,F,I,j]
    ·have D:=F
     obtain ⟨I,j⟩:=mixCell
     linarith only[g1,g0,g4,e8,h.so,e9,f0,um,ut,hg,ie,hk,hL,W,F,I,j]
   ·rcases nu with F|F
    ·have D:=F
     obtain ⟨I,j,a8,a3⟩:=mixCell
     linarith only[g1,g0,g5,h.q.ha,e8,h.so,e9,f0,g2,av,hg,ie,hs,W,a7,F,I,a3]
    ·have D:=F
     obtain ⟨I,j,a8,a3⟩:=mixCell
     linarith only[g1,g0,g4,e8,h.so,e9,f0,um,ut,hg,ie,hk,W,a7,F,I,a3]
   ·rcases nu with F|F
    ·have D:=F
     obtain ⟨I,j,a8,a3⟩:=mixCell
     linarith only[g1,g0,g5,h.q.ha,e8,h.so,e9,f0,g2,av,hg,ie,hs,W,a7,F,I,a3]
    ·have D:=F
     obtain ⟨I,j,a8,a3⟩:=mixCell
     obtain K|K:=step53 w 10
     ·rcases h.fix with O|⟨O,a6,b5⟩
      ·rcases h.vCases with B|⟨B,b7,d0,d3,d4,d7⟩
       ·linarith only[g1,g0,e8,e9,f0,ut,hg,ie,hk,W,a7,F,I,a3,K,O,B]
       ·have vr:=hv B
        obtain a4|a4:=h.byR74 7;linarith only[h.q.he.2,h.q.hv.2,hg,F,I,B,a4];linarith only[g1,g4,e8,e9,f0,g2,ie,hk,S,W,a7,a3,K,B,d7,a4]
      ·rcases h.cash67 with B|⟨B,b7⟩;linarith only[O,B];obtain a4|a4:=step53 T 9;rcases h.uCases with b2|⟨b2,d8,d1,e3,e4⟩;linarith only[g1,g0,h.q.ha,e8,e9,f0,hg,ie,hk,W,a7,F,I,a3,K,a6,b7,b2];obtain b6|b6:=h.byT74 1;linarith only[g1,g0,e8,e9,um,hg,ie,hk,W,a7,F,I,a3,K,a6,b7,d1,b6];linarith only[a4,b2,b6];linarith only[g1,g0,e8,e9,f0,um,hg,ie,hk,W,a7,F,I,a3,K,a6,a4]
     ·obtain O|O:=step53 k 5;obtain B|B:=step53 e 0;linarith only[g5,h.b0,h.so,ie,K,O,B];linarith only[g1,g5,h.q.hv.2,e8,h.so,e9,f0,um,ut,hk,S,W,a7,a3,K,B];linarith only[g1,g4,e8,e9,f0,um,ut,uv,ie,hk,S,W,a7,a3,K,O]
   ·rcases nu with F|F
    ·have D:=F
     obtain ⟨I,j,a8⟩:=mixCell
     linarith only[g1,g0,g4,h.q.hr,e8,e9,f0,g2,un,av,uk,ie,hs,lmu,S,l,F,a8]
    ·have D:=F
     obtain ⟨I,j,a8⟩:=mixCell
     linarith only[g1,g0,g4,e8,e9,f0,g2,un,uk,ue,ie,hk,S,V,l,a8]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain F|F:=nu2;rcases nu with D|D;linarith only[g0,g5,h.q.hr,h.q.ha,e8,h.so,e9,f0,g2,av,cm,ie,hs,lmu2,S,y2,y,F,D];linarith only[g0,h.q.hr,h.q.ha,e8,h.so,e9,f0,g2,av,cm,ie,hs,rv,lmu2,S,y2,y,F,D];rcases nu with D|D;linarith only[g0,h.q.hr,e8,h.so,e9,f0,g2,un,av,cm,ie,hs,rv,lmu,S,y2,y,F,D];rcases h.bucket hg with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩;linarith only[S,I];linarith only[g0,g4,e8,e9,f0,g2,un,uk,ue,ie,hk,lmu2,S,y2,y,F,D,j];rcases uca nuq2 with K|⟨K,a1⟩;linarith only[g0,h.b0,e8,h.so,e9,f0,um,ut,ie,hk,lmu2,y2,y,F,D,I,j,K];linarith only[g0,g4,e8,e9,f0,g2,un,uk,ue,ie,hk,y2,y,D,I,j,K,a1];linarith only[g0,h.q.hK,h.b0,e8,e9,f0,g2,uk,ue,cm,ie,hk,lmu2,y2,y,F,D,j]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.cz
  have e9:=h.bi
  have f0:=h.q.hc
  have g0:=h.q.he.1
  have g1:=h.q.hL
  have g2:=h.q.hv.1
  have g3:=h.q.ha
  have g4:=h.so
  have g5:=h.pay.pos
  have g6:=h.q.hi
  have g7:=h.pay.pole.1
  have g9:=h.q.he.2
  have h0:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with S|⟨S,a5⟩|⟨S,a5⟩|⟨S,a5⟩
  ·have oneAll:=unV (by decide) (one S) (mainY S) (mainY S)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at oneAll
   rcases oneAll with ⟨⟨V,W,l,a7⟩,mixCell,jetCell⟩|⟨⟨V,W,l⟩,mixCell,jetCell⟩|⟨⟨V,W,l⟩,mixCell,jetCell⟩|⟨⟨V,W⟩,mixCell,jetCell⟩|⟨⟨V,W,l,a7⟩,mixCell,jetCell⟩|⟨⟨V,W,l⟩,mixCell,jetCell⟩|⟨⟨V,W,l,_⟩,mixCell,jetCell⟩|⟨⟨V,W⟩,mixCell,jetCell⟩
   ·linarith only[g2,h0,g3,h.b0,g4,hg,hw,high.eq,V]
   ·linarith only[g2,h0,g3,h.b0,g4,hg,hw,high.eq,V]
   ·obtain ⟨F,Q,s⟩:=mixCell
    linarith only[f0,g2,g3,h.b0,g4,e8,g5,g7,av,hg,ie,hw,high.eq,V,W,l,s]
   ·obtain ⟨F,Q⟩:=mixCell
    linarith only[f0,g1,g0,g2,g3,e9,g4,e8,g5,g7,av,hg,ie,high.eq,V,W,Q]
   ·obtain ⟨F,Q,s,a2⟩:=mixCell
    linarith only[f0,g0,g2,g3,e9,g4,e8,g5,g7,av,hg,ie,high.eq,V,W,a7,a2]
   ·obtain ⟨F,Q,s⟩:=mixCell
    obtain D|D:=step53 r 22;obtain I|I:=h.byR74 10;linarith only[g9,g2,h0,g3,h.b0,g4,hg,high.eq,V,I];linarith only[g2,g3,h.b0,g4,hg,ie,high.eq,V,D,I];rcases h.uCases with I|⟨I,j,a8,a3,c1⟩;obtain K|K:=h.byR74 11;rcases h.vCases with O|⟨O,a6,b5,b9,c6,c8⟩;linarith only[f0,g1,g6,e9,e8,g5,g7,la,high.eq,S,V,l,s,D,I,K,O];linarith only[g9,hg,high.eq,V,K,a6,b9];obtain O|O:=step53 w 42;linarith only[f0,g1,g0,g6,e9,e8,g5,g7,ie,S,V,l,s,I,K,O];linarith only[f0,g1,g0,g2,e9,g4,e8,g5,g7,ie,S,V,l,s,I,O];obtain K|K:=step53 k 21;obtain O|O:=step53 e 0;linarith only[g2,h.b0,g4,hg,ie,high.eq,V,a8,K,O];linarith only[f0,g1,e9,g4,e8,g5,um,uv,hg,ie,high.eq,V,l,s,j,a8,O];rcases h.fix with O|⟨O,a6,b5⟩;linarith only[j,O];rcases h.cash67 with B|⟨B,b7⟩;linarith only[j,B];linarith only[f0,g1,g0,g6,e9,e8,g5,um,high.eq,S,V,l,s,a8,K,a6,b7]
   ·obtain ⟨F,Q,s,_⟩:=mixCell
    rcases h.ubv high with ⟨D,U⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o,b4⟩|⟨D,U,a0,o,b4⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];linarith only[f0,g0,g6,g3,e9,e8,h.pay.floor,av,ie,lm,high.eq,S,V,W,l,s,j];obtain I|I:=h.byR74 10;obtain K|K:=step53 p 53;linarith only[g9,g2,h0,high.eq,S,V,U,o,I,K];linarith only[f0,g3,e9,e8,ut,hg,ie,lm,high.eq,high.w2,V,W,l,s,D,I,K];linarith only[f0,g0,g6,e9,e8,ut,ie,high.eq,S,V,W,l,s,D,U,o,I];rcases h.vCases with I|⟨I,j,a8,a3,c1,c0⟩;linarith only[f0,g9,g3,e9,e8,ut,lm,high.eq,S,V,W,l,s,D,U,o,I];linarith only[g9,g6,high.w2,a0,I,j];linarith only[f0,g0,g2,e9,e8,ut,ie,lm,high.eq,S,V,W,l,s,D,U,o];linarith only[f0,g0,g2,e9,e8,ut,ie,lm,high.eq,S,V,W,l,s,D,U,o]
   ·rcases se S V with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2,b3⟩|⟨F,Q,s,a2,b3⟩
     ·rcases h.cash67 with D|⟨D,U⟩
      ·linarith only[F,D]
      ·obtain ⟨I,j⟩:=mixCell
       linarith only[f0,g1,g0,g6,g3,e9,e8,h.pay.floor,av,ie,lm,high.eq,S,V,y7,U,j]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[f0,g1,g0,g6,g3,e9,e8,ut,ie,lm,high.eq,S,V,y7,F,a2,U]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[f0,g1,h0,e9,e8,ut,ie,lm,high.eq,high.w2,high.w5,S,V,y7,F,a2,U]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[f0,g1,g0,g2,e9,e8,ut,ie,lm,high.eq,S,V,y7,F,Q,a2,U]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[f0,g1,g0,g2,e9,e8,ut,ie,lm,high.eq,S,V,y7,F,Q,a2,U]
    ·rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2,b3⟩|⟨F,Q,s,a2,b3⟩
     ·rcases h.cash67 with D|⟨D,U⟩
      ·linarith only[F,D]
      ·obtain ⟨I,j⟩:=mixCell
       linarith only[f0,g1,g0,g2,e9,e8,h.pay.floor,av,ie,lm,high.eq,high.w2,S,W,ge8,U,j]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[f0,g1,g0,g6,g3,e9,e8,ut,ie,lm,high.eq,S,W,ge8,F,a2,U]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[f0,g1,g9,e9,e8,ut,ie,lm,high.eq,high.w2,high.w5,S,W,ge8,F,a2,U]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[f0,g1,g0,g2,e9,e8,ut,ie,lm,high.eq,S,W,ge8,F,Q,a2,U]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[f0,g1,g0,g2,e9,e8,ut,ie,lm,high.eq,S,W,ge8,F,Q,a2,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[g1,g0,g6,e9,g4,e8,g5,g7,un,av,ie,lm,high.eq,S,a5,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[g1,g0,e9,g4,e8,g5,g7,un,av,ie,lm,high.eq,high.w2,S,a5,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[g1,g0,h.b0,e9,g4,e8,g5,g7,un,av,ie,lm,high.eq,S,a5,y,y2]

theorem uChK:MixRules62 .skip 32 ⟨40000003000,40000003000,-30861891746,5084580538,24392237421,31073967591,-10885502214,798575016,4881713837,120,775158632,200,-7552515981,10,0,1122967437,464845986⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.he.1
  have e9:=h.q.hc
  have f0:=h.cz
  have g0:=h.q.hX
  have g1:=h.q.hv.1
  have g2:=h.q.hr
  have g3:=h.q.hv.2
  have g4:=h.pay.pole.1
  have g5:=h.q.hi
  have g6:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,N,b1,c3⟩|⟨J,N⟩|⟨J,N⟩|⟨J,N⟩|⟨J,N⟩
  ·linarith only[e9,e8,g5,g2,h.q.hs,f0,g6,g4,ur,yn,erz,kwz,b1,c3]
  ·rcases h.noGPay with F|⟨F,Q⟩|F
   ·rcases h.ucJ with ⟨D,U⟩|⟨D,U⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩
    ·rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];linarith only[e9,g0,e8,g1,g2,f0,g6,yn,ezr,erz,az,J,N,F,j]
    ·linarith only[e9,g0,e8,g1,g3,f0,h.limit,g6,ut,ay,J,N,F,D,U]
    ·rcases h.ucM with I|I|I|I|⟨I,j⟩|I|I|I;linarith only[D,I];linarith only[U,I];linarith only[e9,g0,e8,g1,g2,f0,ut,yn,erz,J,N,F,D,o,I];obtain K|K:=step53 a 10;obtain O|O:=ubS (ubj a) (by decide) 4;obtain B|B:=step53 r 3;obtain a4|a4:=h.byR74 1;linarith only[e9,g0,e8,g1,f0,h.limit,ut,ay,ez,erz,J,N,D,I,a4];linarith only[e8,B,a4];linarith only[e9,g0,e8,g1,f0,ut,ay,erz,J,N,F,D,I,O,B];linarith only[e9,g0,e8,g1,g3,f0,h.limit,ut,erz,J,N,D,I,K,O];obtain O|O:=step53 r 4;linarith only[g1,g3,h.limit,K,O];obtain B|B:=h.byR74 2;linarith only[g1,ez,erz,J,F,K,O,B];linarith only[e9,g0,e8,g1,f0,g6,ut,ay,erz,az,J,N,F,D,B];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,ut,ay,erz,J,N,D,j];linarith only[e9,g0,e8,g1,g3,f0,ut,yn,ay,erz,J,N,D,a0,I];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,ut,ay,erz,J,N,D,I];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,ut,ay,erz,J,N,D,I]
    ·rcases h.ufO D U with ⟨I,alignedPay⟩|⟨⟨I,j⟩,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩;rcases alignedPay with K|K;linarith only[e9,g0,e8,g2,f0,ut,yn,ezr,erz,J,N,F,D,o,K];linarith only[e9,g0,e8,g3,f0,h.limit,ut,ay,erz,hz.hw,J,N,D,o,K];rcases alignedPay with K|⟨K,a1⟩;linarith only[e9,g0,e8,g2,f0,ut,yn,ezr,erz,J,N,F,D,o,K];linarith only[e9,g0,e8,g2,f0,h.limit,ut,ay,erz,hz.hw,J,N,D,K,a1];linarith only[e9,g0,e8,g2,f0,ut,yn,erz,hz.hw,J,N,F,D,o,I];rcases alignedPay with K|K;linarith only[e9,g0,e8,g2,f0,ut,yn,ezr,erz,J,N,F,D,o,K];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,ut,ay,erz,J,N,D,K];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,ut,ay,erz,J,N,D,I]
    ·linarith only[e9,g0,e8,g3,f0,ut,yn,ay,erz,hz.hw,J,N,D,a0,o]
    ·rcases h.ufO D U with ⟨I,alignedPay⟩|⟨⟨I,j⟩,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩;rcases alignedPay with K|K;linarith only[e9,g0,e8,g2,f0,g4,un,yn,ezr,erz,J,N,F,o,K];linarith only[e9,g0,e8,g1,g3,f0,h.limit,ut,ay,erz,J,N,D,o,K];rcases alignedPay with K|⟨K,a1⟩;linarith only[e9,g0,e8,g2,f0,g4,un,yn,ezr,erz,J,N,F,o,K];linarith only[e9,g0,e8,g2,f0,h.limit,ut,ay,erz,hz.hw,J,N,D,K,a1];linarith only[e9,g0,e8,g1,g3,g2,f0,ut,ay,erz,J,N,D,o,I];rcases alignedPay with K|K;linarith only[e9,g0,e8,g2,f0,g4,un,yn,ezr,erz,J,N,F,o,K];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,ut,ay,erz,J,N,D,K];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,ut,ay,erz,J,N,D,I]
    ·rcases h.vCases with I|⟨I,j,a8,a3,c1,c0⟩
     ·rcases h.ufO D U with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with O|O;linarith only[e9,g0,e8,g2,f0,ut,yn,erz,J,N,F,D,o,I,O];linarith only[e9,g0,e8,g1,g3,f0,h.limit,ut,ay,erz,J,N,D,o,O];rcases alignedPay with O|⟨O,a6⟩;linarith only[e9,g0,e8,g2,f0,ut,yn,erz,J,N,F,D,o,I,O];linarith only[e9,g0,e8,g1,g2,f0,h.limit,ut,ay,erz,J,N,D,O,a6];linarith only[e9,g0,e8,g1,g3,g2,f0,ut,ay,erz,J,N,D,o,K];rcases alignedPay with O|O;linarith only[e9,g0,e8,g2,f0,ut,yn,erz,J,N,F,D,o,I,O];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,ut,ay,erz,J,N,D,O];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,ut,ay,erz,J,N,D,K]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[e8,g3,J,F,a0,I,vr,vw]
   ·rcases h.cash67 with D|⟨D,U⟩;linarith only[F,D];linarith only[e9,g0,e8,g5,g1,g2,f0,h.pay.floor,av,ur,yn,erz,J,N,U]
   ·rcases h.uCases with D|⟨D,U,a0,o,b4⟩
    ·rcases h.ucJ with ⟨I,j⟩|⟨I,j⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩
     ·rcases h.cash67 with K|⟨K,a1⟩;linarith only[I,K];linarith only[e9,g0,e8,g5,g1,h.q.ha,f0,yn,erz,az,J,N,F,D,a1]
     ·linarith only[e9,g0,e8,g3,f0,h.limit,g4,un,uv,ay,ezr,J,N,F,j]
     ·rcases h.ucM with K|K|K|K|⟨K,a1⟩|K|K|K;linarith only[I,K];linarith only[j,K];linarith only[e9,g0,e8,g5,g1,g2,f0,g4,yn,erz,J,N,D,a3,K];obtain O|O:=step53 a 10;obtain B|B:=ubS (ubj a) (by decide) 4;obtain a4|a4:=step53 r 3;obtain b2|b2:=h.byR74 1;linarith only[e9,g0,e8,g1,f0,h.limit,g4,ay,ez,erz,J,N,D,K,b2];linarith only[e8,a4,b2];linarith only[e9,g0,e8,g5,g1,f0,g4,ay,erz,J,N,D,K,B,a4];linarith only[e9,g0,e8,g1,g3,f0,h.limit,g4,erz,J,N,D,K,O,B];obtain B|B:=step53 r 4;linarith only[g1,g3,h.limit,O,B];obtain a4|a4:=h.byR74 2;linarith only[e9,g0,g1,f0,g4,ay,ez,erz,ar,J,N,D,K,B,a4];linarith only[e9,g0,e8,g1,f0,g6,g4,h.pay.floor,ay,erz,az,J,N,D,a4];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,g4,ay,erz,J,N,D,a1];linarith only[e9,g0,e8,g1,g3,f0,g4,yn,ay,erz,J,N,D,a8,K];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,g4,ay,erz,J,N,D,K];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,g4,ay,erz,J,N,D,K]
     ·rcases h.ufO I j with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with O|O;linarith only[e9,g0,e8,g5,g2,f0,g4,yn,erz,hz.hw,J,N,D,K,O];linarith only[e9,g0,e8,g1,g3,f0,h.limit,g4,ay,erz,J,N,D,a3,O];rcases alignedPay with O|⟨O,a6⟩;linarith only[e9,g0,e8,g5,g1,g2,f0,g4,yn,erz,J,N,D,a1,O];linarith only[e9,g0,e8,g1,g2,f0,h.limit,g4,ay,erz,J,N,D,O,a6];linarith only[e9,g0,e8,g5,g1,g2,f0,g4,yn,erz,J,N,D,a3,K];rcases alignedPay with O|O;linarith only[e9,g0,e8,g1,g2,f0,g4,yn,erz,J,N,D,a3,K,O];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,g4,ay,erz,J,N,D,O];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,g4,ay,erz,J,N,D,K]
     ·linarith only[e9,g0,e8,g3,f0,g4,yn,ay,erz,hz.hw,J,N,D,a8,a3]
     ·rcases h.vCases with K|⟨K,a1,a9,b8,c2,c5⟩
      ·rcases h.ufO I j with ⟨O,alignedPay⟩|⟨⟨O,a6⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with B|B;linarith only[e9,g0,e8,g5,g1,g2,f0,g4,yn,erz,J,N,D,O,B];linarith only[e9,g0,e8,g1,g3,f0,h.limit,g4,ay,erz,J,N,D,a3,B];rcases alignedPay with B|⟨B,b7⟩;linarith only[e9,g0,e8,g5,g1,g2,f0,g4,yn,erz,J,N,D,a6,B];linarith only[e9,g0,e8,g1,g2,f0,h.limit,g4,ay,erz,J,N,D,B,b7];linarith only[e9,g0,e8,g1,g3,g2,f0,g4,ay,erz,J,N,D,a3,O];rcases alignedPay with B|B;linarith only[e9,g0,e8,g1,g2,f0,g4,yn,erz,J,N,D,a3,O,B];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,g4,ay,erz,J,N,D,B];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,g4,ay,erz,J,N,D,O]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
       linarith only[e9,g0,e8,g5,f0,g4,yn,J,N,F,D,a3,K,a1,vr]
     ·rcases h.vCases with K|⟨K,a1,a9,b8,c2,c5⟩
      ·rcases h.ufO I j with ⟨O,alignedPay⟩|⟨⟨O,a6⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with B|B;linarith only[e9,g0,e8,g5,g1,g2,f0,g4,yn,erz,J,N,D,O,B];linarith only[e9,g0,e8,g1,g3,f0,h.limit,g4,ay,erz,J,N,D,a3,B];rcases alignedPay with B|⟨B,b7⟩;linarith only[e9,g0,e8,g5,g1,g2,f0,g4,yn,erz,J,N,D,a6,B];linarith only[e9,g0,e8,g1,g2,f0,h.limit,g4,ay,erz,J,N,D,B,b7];linarith only[e9,g0,e8,g1,g3,g2,f0,g4,ay,erz,J,N,D,a3,O];rcases alignedPay with B|B;linarith only[e9,g0,e8,g1,g2,f0,g4,yn,erz,J,N,D,a3,O,B];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,g4,ay,erz,J,N,D,B];linarith only[e9,g0,e8,g1,g3,g2,f0,h.limit,g4,ay,erz,J,N,D,O]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
       linarith only[e9,g0,e8,g5,f0,g4,yn,J,N,D,a3,K,a1,vr,vw]
    ·rcases h.fix with I|⟨I,j,a8⟩;linarith only[U,I];rcases h.cash67 with K|⟨K,a1⟩;linarith only[U,K];linarith only[e9,g0,e8,g5,g1,f0,ay,ezr,erz,az,J,N,F,D,a1]
  ·rcases h.fix with F|⟨F,Q,s⟩;rcases h.noGPay with D|⟨D,U⟩|D;linarith only[e9,g0,e8,g1,g3,f0,g6,ut,ay,erz,az,J,N,F,D];linarith only[F,D];linarith only[e9,g0,e8,g1,g3,h.q.ha,f0,ut,yn,erz,az,J,N,F,D];linarith only[e9,g0,e8,g1,g3,g2,h.q.ha,f0,h.pay.floor,yn,ezr,erz,J,N,s]
  ·linarith only[e9,g0,e8,g1,g3,g2,f0,h.pay.floor,av,yn,rb,ezr,erz,J,N]
  ·linarith only[e9,g0,e8,g5,f0,g6,ut,uv,av,uk,ay,kz,kwz,J,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e9:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,N⟩|⟨J,N⟩|⟨J,N,b1⟩|⟨J,N,b1⟩|⟨J,N⟩;linarith only[h.q.hX,e9,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,av,uk,ay,cm,hg,ie,gr,N];linarith only[h.q.hX,e9,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,av,ay,cm,hg,ie,gr,J,N];linarith only[h.q.hX,e9,h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,av,ay,cm,hg,ie,ef,gr,J,b1];linarith only[h.q.hX,e9,h.q.hi,h.cz,h.pay.floor,um,ut,av,ay,cm,hg,ie,gr,hw,J,b1];linarith only[h.q.hX,e9,h.q.hi,h.cz,h.pay.floor,um,ut,av,ay,cm,hg,ie,gr,hw,J,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.he.1
  have e9:=h.q.hi
  have g0:=h.pay.pos
  have g3:=h.q.hc
  have g4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨V,W⟩|⟨V,W,l,a7⟩|⟨V,W,l,a7⟩|⟨V,W,l⟩;rcases nu with F|F;linarith only[g3,e8,e9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,g0,g4,av,yn,hg,hs,hX,V,W,F];linarith only[g3,e8,e9,h.b0,h.so,h.cz,g0,um,ut,av,ay,hg,ie,hs,hX,V,W,F];rcases nu with F|F;linarith only[g3,e8,e9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,g0,g4,av,yn,hg,hs,V,l,a7,F];linarith only[g3,e8,e9,h.b0,h.so,h.cz,g0,um,ut,av,ay,hg,ie,hs,V,l,a7,F];rcases nu with F|F;linarith only[g3,e8,e9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,g0,g4,av,yn,hg,hs,V,l,a7,F];linarith only[g3,e8,e9,h.b0,h.so,h.cz,g0,um,ut,av,ay,hg,ie,hs,V,l,a7,F];linarith only[g3,e8,e9,h.q.hr,h.q.hs,h.cz,g0,g4,ur,yn,ie,hs,S,W,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F;linarith only[e8,e9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,g0,g4,av,ur,yn,cm,hs,xmu,S,y,F];linarith only[e8,e9,h.q.hr,h.b0,h.so,h.cz,g0,g4,ur,yn,cm,hs,rv,xmu,S,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.cz
  have e9:=h.q.hc
  have f0:=h.q.he.1
  have g0:=h.q.hv.1
  have g1:=h.q.hi
  have g2:=h.q.hX
  have g3:=h.pay.pos
  have g4:=h.b0
  have g5:=h.so
  have g6:=h.pay.pole.1
  have g7:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with S|⟨S,a5⟩|⟨S,a5⟩|⟨S,a5⟩
  ·have extra:=mainY S
   simp only[Main,ubq,skipSpec] at extra
   specialize one S
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨V,W,l,a7⟩|⟨V,W,l⟩|⟨V,W,l⟩|⟨V,W⟩|⟨V,W,l,a7⟩|⟨V,W,l⟩|⟨V,W,l,_⟩|⟨V,W⟩
   ·linarith only[g0,h.q.hv.2,g7,g4,g5,hg,hw,high.eq,V]
   ·linarith only[g0,h.q.hv.2,g7,g4,g5,hg,hw,high.eq,V]
   ·linarith only[e9,g2,g0,g4,g5,e8,g3,g6,av,yn,hg,ie,la,hw,high.eq,V,l]
   ·linarith only[e9,g2,f0,g1,g0,g4,g5,e8,g3,g6,av,yn,hg,la,high.eq,V,W]
   ·obtain F|F:=step53 r 25;linarith only[e9,g0,g7,g4,g5,e8,g3,g6,av,yn,hg,ie,high.eq,V,l,a7,F];rcases h.uCases with D|⟨D,U,a0,o,b4⟩;obtain I|I:=step53 a 0;linarith only[e9,f0,g1,e8,g3,g6,un,av,yn,high.eq,S,V,l,a7,F,I];obtain K|K:=step53 k 19;linarith only[e9,g0,g4,g5,e8,g3,g6,yn,ie,S,V,l,a7,F,D,K];linarith only[e9,f0,g1,e8,g3,g6,yn,hg,ie,high.eq,V,l,a7,D,I,K];linarith only[e9,f0,g1,g0,g4,g5,e8,g3,um,ay,hg,high.eq,V,l,a7,U,a0]
   ·obtain F|F:=step53 r 22;obtain D|D:=h.byR74 10;linarith only[h.q.he.2,g0,h.q.hv.2,g7,g4,g5,hg,high.eq,V,D];linarith only[g0,g7,g4,g5,hg,ie,high.eq,V,F,D];rcases h.uCases with D|⟨D,U,a0,o,b4⟩;obtain I|I:=h.byR74 11;linarith only[e9,g1,g4,g5,e8,g3,g6,yn,hg,la,high.eq,V,W,l,F,D,I];obtain K|K:=step53 w 42;obtain O|O:=ubS (ubj a) (by decide) 0;linarith only[e9,f0,g1,e8,g3,g6,ay,ie,high.eq,S,V,W,l,D,I,O];linarith only[e9,f0,g1,e8,g3,g6,ie,S,V,W,l,D,I,K,O];obtain O|O:=step53 k 21;linarith only[e9,g0,g4,g5,e8,g3,g6,ay,ie,high.eq,S,V,W,l,D,I,O];linarith only[e9,f0,g1,e8,g3,g6,ay,ie,high.eq,S,V,W,l,D,K,O];obtain I|I:=step53 k 21;obtain K|K:=step53 e 0;linarith only[g0,g4,g5,hg,ie,high.eq,V,a0,I,K];linarith only[e9,g0,g4,g5,e8,g3,um,ay,hg,high.eq,V,W,l,U,a0,I,K];rcases h.fix with K|⟨K,a1,a9⟩;linarith only[U,K];rcases h.cash67 with O|⟨O,a6⟩;linarith only[U,O];linarith only[e9,f0,g1,e8,g3,um,ay,high.eq,S,V,W,l,a0,I,a1,a6]
   ·clear * - V extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se S V with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2,b3⟩|⟨F,Q,s,a2,b3⟩;rcases h.cash67 with D|⟨D,U⟩;linarith only[F,D];linarith only[e9,g2,f0,g1,e8,h.pay.floor,av,yn,ie,lm,high.eq,high.w2,S,V,y7,U];obtain D|D:=h.byR74 10;linarith only[e9,g2,g0,g7,e8,ut,yn,ie,high.eq,high.w2,S,V,y7,F,a2,D];obtain I|I:=step53 p 239;rcases h.vCases with K|⟨K,a1,a9,b8,c2,c5⟩;linarith only[e9,g2,e8,ut,ay,ie,high.eq,S,V,y7,F,Q,a2,D,I,K];linarith only[h.q.hv.2,ie,high.eq,S,V,a2,D,I,K,a1];linarith only[e9,g2,f0,g1,e8,ut,yn,ie,high.eq,S,V,y7,F,Q,D,I];rcases h.vCases with D|⟨D,U,a0,o,b4,c4⟩;linarith only[e9,g2,g1,e8,ut,ay,lm,high.eq,high.w5,S,V,y7,F,Q,a2,D];linarith only[h.q.he.2,g1,high.w2,s,D,U];linarith only[e9,g2,f0,g0,e8,ut,ay,ie,lm,high.eq,S,V,y7,F,Q,a2];linarith only[e9,g2,f0,g0,e8,ut,ay,ie,lm,high.eq,S,V,y7,F,Q,a2]
    ·rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2,b3⟩|⟨F,Q,s,a2,b3⟩;rcases h.cash67 with D|⟨D,U⟩;linarith only[F,D];linarith only[e9,g2,f0,g1,e8,h.pay.floor,av,yn,ie,lm,high.eq,high.w2,S,W,ge8,U];linarith only[e9,g2,f0,g1,g0,e8,ut,yn,high.eq,high.w2,S,W,ge8,F,Q,a2];linarith only[e9,g2,g1,e8,ut,ay,ie,lm,high.w2,high.w5,S,W,ge8,F,Q,a2];linarith only[e9,g2,f0,g0,e8,ut,ay,ie,lm,high.eq,S,W,ge8,F,Q,a2];linarith only[e9,g2,f0,g0,e8,ut,ay,ie,lm,high.eq,S,W,ge8,F,Q,a2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g2,f0,g1,g4,g5,e8,g3,g6,av,yn,lm,la,high.eq,high.w2,S,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 S with F|⟨F,Q,s⟩|F;linarith only[g2,f0,g1,g0,g7,g4,g5,e8,g3,g6,av,yn,high.eq,S,a5,y,F];linarith only[f0,g1,g0,g4,g5,e8,g3,g6,av,yn,lm,high.w2,S,a5,y,F,s];linarith only[g2,f0,e8,g6,h.pay.floor,ut,av,yn,ie,lm,high.eq,high.w2,S,a5,y,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g2,f0,g1,g4,g5,e8,g3,g6,av,yn,cm,lm,la,high.eq,high.w2,a5,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end
section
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
theorem uChM:MixRules62 .aux 64 ⟨40000003000,40000003000,-34095855828,11492019193,19004005358,-30496024150,-1724049067,0,3884337939,35590172436,863997810,4293873037,-16695680471,2615101080,1270249949,1833483167,28010790⟩ 390808951:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.q.hL
  have f0:=h.q.hX
  have g0:=h.cz
  have g1:=h.q.hv.1
  have g2:=h.q.he.1
  have g3:=h.q.hr
  have g4:=h.q.hi
  have g5:=h.pay.pole.1
  have g6:=h.pay.pos
  have g7:=h.q.he.2
  have g8:=h.q.hv.2
  have g9:=h.b0
  have h0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,N,b1,c3⟩|⟨J,N⟩|⟨J,N⟩|⟨J,N⟩|⟨J,N⟩
  ·have mixZ:=uo5 (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨F,Q,s,a2⟩|⟨F,Q,s,a2,b3⟩;linarith only[e8,g4,h.q.hs,g0,g6,g5,un,ue,ezr,erz,J,N,b1,c3,a2];linarith only[e8,g4,h.q.hs,g6,g5,un,ue,ezr,erz,J,N,b1,c3,a2,b3]
  ·have mixZ:=ukU (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨F,Q⟩|⟨F,Q,s⟩
   ·rcases h.noGPay with D|⟨D,U⟩|D
    ·linarith only[e8,e9,f0,g2,g1,g0,g6,um,ut,ez,az,hz.hw,J,N,Q,D]
    ·rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];linarith only[e8,e9,f0,g2,g4,g1,h.q.ha,g0,h.oddLimit,av,yn,erz,J,N,Q,U,j]
    ·rcases h.ucJ with ⟨I,j⟩|⟨I,j⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩|⟨I,j,a8,a3⟩
     ·linarith only[e8,e9,f0,g2,g1,g0,av,ez,ezr,erz,az,J,N,Q,D,j]
     ·linarith only[e8,e9,f0,g7,g4,g0,h.limit,g5,un,ez,ezr,J,N,Q,D,j]
     ·rcases h.ucM with K|K|K|K|⟨K,a1⟩|K|K|K;linarith only[I,K];linarith only[j,K];linarith only[e8,e9,f0,g1,g0,g5,ut,ue,ezr,erz,hz.hw,J,N,Q,a3,K];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,K];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,a1];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,ut,erz,J,N,Q,I,a8,K];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,K];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,K]
     ·rcases h.zero66 with K|K|K|K;linarith only[I,K];linarith only[j,K];rcases h.ufO I j with ⟨O,alignedPay⟩|⟨⟨O,a6⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with B|B;linarith only[e8,e9,f0,g2,g4,g3,g0,ut,erz,hz.hw,J,N,Q,I,O,B];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,B];rcases alignedPay with B|⟨B,b7⟩;linarith only[e8,e9,f0,g2,g4,g1,g3,g0,ut,erz,J,N,Q,I,a6,B];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,b7];linarith only[e8,e9,f0,g2,g1,g3,g0,h.oddLimit,ut,yn,erz,J,N,Q,I,a3,O];rcases alignedPay with B|B;linarith only[e8,e9,f0,g2,g1,g3,g0,ut,erz,J,N,Q,I,a3,O,B];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,B];rcases alignedPay with B|B;linarith only[e8,e9,f0,g2,g1,g3,g0,ut,erz,J,N,Q,I,a3,O,B];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,B];rcases h.zero67 with O|O|O|⟨O,a6⟩|O|O|O;linarith only[I,O];linarith only[j,O];linarith only[e8,e9,f0,g2,g4,g1,g3,g0,ut,erz,J,N,Q,I,K,O];linarith only[e8,e9,f0,g2,g4,g1,g3,g0,ut,erz,J,N,Q,I,K,a6];linarith only[e8,e9,f0,g2,g4,g1,g3,g0,ut,erz,J,N,Q,I,a3,O];linarith only[e8,e9,f0,g2,g1,g3,g0,ut,erz,J,N,Q,I,a3,K,O];linarith only[e8,e9,f0,g2,g1,g3,g0,ut,erz,J,N,Q,I,a8,K,O]
     ·linarith only[e8,e9,f0,g2,g1,g3,g0,ut,ez,erz,J,N,Q,I,a8,a3]
     ·rcases h.neg hz with K|⟨K,a1⟩
      ·rcases h.vCases with O|⟨O,a6,b5,b9,c6,c8⟩
       ·rcases h.ufO I j with ⟨B,alignedPay⟩|⟨⟨B,b7⟩,alignedPay⟩|⟨B,alignedPay⟩|⟨B,alignedPay⟩|⟨B,alignedPay⟩;rcases alignedPay with a4|a4;linarith only[e8,e9,f0,g2,g4,g1,g3,g0,ut,erz,J,N,Q,I,B,a4];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,a4];rcases alignedPay with a4|⟨a4,d2⟩;linarith only[e8,e9,f0,g2,g4,g1,g3,g0,ut,erz,J,N,Q,I,b7,a4];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,d2];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,ut,erz,J,N,Q,I,a3,B];rcases alignedPay with a4|a4;linarith only[e8,e9,f0,g2,g1,g3,g0,ut,erz,J,N,Q,I,a3,B,a4];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,a4];rcases alignedPay with a4|a4;linarith only[e8,e9,f0,g2,g1,g3,g0,ut,erz,J,N,Q,I,a3,B,a4];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,a4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
        linarith only[e8,e9,f0,g4,g0,g5,N,F,Q,a3,K,O,a6,c8,ve,vr]
      ·rcases h.zero67 with O|O|O|⟨O,a6⟩|O|O|O;linarith only[I,O];linarith only[j,O];linarith only[e8,e9,f0,g2,g4,g3,g0,h.limit,g5,un,ezr,J,N,Q,K,O];linarith only[e8,e9,f0,g4,g3,g0,h.limit,g5,un,ue,ezr,J,N,Q,K,a6];linarith only[e8,e9,f0,g2,g4,g3,h.q.ha,g0,g5,un,ezr,J,N,Q,K,O];linarith only[e8,e9,f0,g2,g4,g3,g0,h.limit,g5,un,ezr,J,N,Q,K,O];linarith only[e8,e9,f0,g2,g4,g3,g0,h.limit,g5,un,ezr,J,N,Q,K,O]
     ·rcases h.ufO I j with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with O|O;linarith only[e8,e9,f0,g2,g4,g1,g3,g0,ut,erz,J,N,Q,I,K,O];linarith only[e8,e9,f0,g2,g1,g3,g0,h.limit,ut,ez,erz,J,N,Q,I,O];rcases alignedPay with O|⟨O,a6⟩;linarith only[e8,e9,f0,g2,g4,g1,g3,g0,ut,erz,J,N,Q,I,a1,O];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,a6];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,ut,erz,J,N,Q,I,a3,K];rcases alignedPay with O|O;linarith only[e8,e9,f0,g2,g1,g3,g0,ut,erz,J,N,Q,I,a3,K,O];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,O];rcases alignedPay with O|O;linarith only[e8,e9,f0,g2,g1,g3,g0,ut,erz,J,N,Q,I,a3,K,O];linarith only[e8,e9,f0,g2,g1,g8,g3,g0,h.limit,ut,erz,J,N,Q,I,O]
   ·rcases h.noGPay with D|⟨D,U⟩|D;linarith only[e8,e9,f0,g2,g1,g6,um,ut,ez,az,hz.hw,J,N,Q,s,D];linarith only[e8,e9,f0,g2,g1,g3,h.q.ha,h.pay.floor,ez,ezr,erz,J,N,Q,s,U];linarith only[e8,e9,f0,g3,re,ut,ez,ezr,erz,az,hz.hw,J,N,Q,s,D]
  ·rcases h.fix with F|⟨F,Q,s⟩
   ·have mixZ:=uih (by decide) J mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨D,U⟩
    ·linarith only[e8,e9,f0,g2,g1,g8,g0,re,ut,rb,erz,J,N,F,U]
   ·rcases h.cash67 with D|⟨D,U⟩
    ·linarith only[F,D]
    ·have mixZ:=uih (by decide) J mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨I,j⟩
     ·linarith only[e8,e9,f0,g2,g4,g1,h.q.ha,g0,h.oddLimit,av,yn,erz,J,N,s,U,j]
  ·rcases h.noGPay with F|⟨F,Q⟩|F
   ·linarith only[g2,g1,g8,g9,h0,az,hz.hw,J,F]
   ·rcases h.cash67 with D|⟨D,U⟩
    ·linarith only[F,D]
    ·have mixZ:=uiS (by decide) J mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨I,j⟩
     ·linarith only[e8,e9,f0,g4,g1,h.q.ha,g0,h.oddLimit,av,yn,erz,hz.hw,J,N,Q,U,j]
   ·have mixZ:=uiS (by decide) J mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨D,U⟩
    ·linarith only[e8,e9,f0,g3,g0,re,ut,ez,ezr,erz,az,hz.hw,J,N,F,U]
  ·have mixZ:=ums (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨F,Q,s⟩|⟨F,Q,s⟩|⟨F,Q⟩
   ·obtain D|D:=h.byR74 7
    ·linarith only[g1,ez,kwz,J,D]
    ·rcases h.vCases with I|⟨I,j,a8,a3,c1,c0⟩
     ·rcases h.uCases with K|⟨K,a1,a9,b8,c2⟩;rcases h.ucJ with ⟨O,a6⟩|⟨O,a6⟩|⟨O,a6,b5,b9⟩|⟨O,a6,b5,b9⟩|⟨O,a6,b5,b9⟩|⟨O,a6,b5,b9⟩|⟨O,a6,b5,b9⟩;obtain B|B:=h.byT74 0;linarith only[K,O,B];linarith only[e8,e9,g7,g4,g9,h0,g0,g6,N,F,Q,s,D,I,K,B];obtain B|B:=ubS (ubj a) (by decide) 0;obtain a4|a4:=step53 r 16;linarith only[e8,e9,g4,h.q.hK,g0,g6,g5,J,N,Q,s,D,I,K,a4];linarith only[e8,e9,g7,g4,g0,g6,g5,ay,N,F,Q,s,I,K,a6,B,a4];obtain a4|a4:=step53 w 0;linarith only[e8,e9,g4,h.q.hK,g0,g6,g5,N,F,Q,s,D,I,K,a4];linarith only[e8,e9,g7,g1,g9,h0,g0,g6,g5,ez,J,N,Q,s,K,a4];linarith only[e8,e9,g7,g4,g9,h0,g0,g6,g5,J,N,Q,s,I,K,a6,b5];linarith only[e8,e9,g7,g4,g9,h0,g0,g5,J,N,Q,s,I,K,a6,b5,b9];linarith only[e8,e9,g7,g4,g9,h0,g0,g6,g5,J,N,Q,s,I,K,a6,b5];linarith only[e8,e9,g7,g4,g9,h0,g0,g5,J,N,Q,s,I,K,a6,b5,b9];linarith only[e8,e9,g7,g1,g9,h0,g0,g5,ez,J,N,Q,s,K,a6,b5,b9];rcases h.fix with O|⟨O,a6,b5⟩;linarith only[a1,O];rcases h.cash67 with B|⟨B,b7⟩;linarith only[a1,B];linarith only[e8,e9,g7,g4,g0,uk,J,N,Q,s,D,I,K,a1,a9,b7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases h.neg hz with K|⟨K,a1⟩;linarith only[e8,e9,g4,g0,g6,g5,J,N,Q,s,I,a3,c0,ve,K];linarith only[e8,e9,g4,g0,g6,g5,kz,J,N,Q,s,I,c0,ve,a1]
   ·obtain D|D:=h.byR74 7
    ·linarith only[g1,ez,kwz,J,D]
    ·rcases h.vCases with I|⟨I,j,a8,a3,c1,c0⟩
     ·rcases h.uCases with K|⟨K,a1,a9,b8,c2⟩;rcases h.ucJ with ⟨O,a6⟩|⟨O,a6⟩|⟨O,a6,b5,b9⟩|⟨O,a6,b5,b9⟩|⟨O,a6,b5,b9⟩|⟨O,a6,b5,b9⟩|⟨O,a6,b5,b9⟩;obtain B|B:=h.byT74 0;linarith only[K,O,B];linarith only[e8,e9,f0,g7,g4,g9,h0,g6,N,F,Q,s,D,I,K,B];obtain B|B:=ubS (ubj a) (by decide) 0;obtain a4|a4:=step53 r 16;linarith only[e8,e9,f0,g4,h.q.hK,g6,g5,J,N,Q,s,D,I,K,a4];linarith only[e8,e9,f0,g7,g4,g6,g5,ay,N,F,Q,s,I,K,a6,B,a4];obtain a4|a4:=step53 w 0;linarith only[e8,e9,f0,g4,h.q.hK,g6,g5,N,F,Q,s,D,I,K,a4];linarith only[e8,e9,f0,g7,g1,g9,h0,g6,g5,ez,J,N,Q,s,K,a4];linarith only[e8,e9,f0,g7,g4,g9,h0,g6,g5,J,N,Q,s,I,K,a6,b5];linarith only[e8,e9,f0,g7,g4,g9,h0,g5,J,N,Q,s,I,K,a6,b5,b9];linarith only[e8,e9,f0,g7,g4,g9,h0,g6,g5,J,N,Q,s,I,K,a6,b5];linarith only[e8,e9,f0,g7,g4,g9,h0,g5,J,N,Q,s,I,K,a6,b5,b9];linarith only[e8,e9,f0,g7,g1,g9,h0,g5,ez,J,N,Q,s,K,a6,b5,b9];rcases h.fix with O|⟨O,a6,b5⟩;linarith only[a1,O];rcases h.cash67 with B|⟨B,b7⟩;linarith only[a1,B];linarith only[e8,e9,f0,g7,g4,uk,J,N,Q,s,D,I,K,a1,a9,b7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases h.neg hz with K|⟨K,a1⟩;linarith only[e8,e9,f0,g4,g6,g5,J,N,Q,s,I,a3,c0,ve,K];linarith only[e8,e9,f0,g4,g6,g5,kz,J,N,Q,s,I,c0,ve,a1]
   ·linarith only[e8,e9,f0,g7,g4,g0,g6,ut,uk,ez,kz,kwz,N,F,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hi
  have e9:=h.cz
  have f0:=h.q.hX
  have g0:=h.q.hL
  have g1:=h.b0
  have g2:=h.so
  have g3:=h.pay.pos
  have g4:=h.pay.pole.1
  have g5:=h.q.he.1
  have g6:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,N⟩|⟨J,N⟩|⟨J,N,b1⟩|⟨J,N,b1⟩|⟨J,N⟩
  ·rcases hf with F|F;rcases ucN mix hp with ⟨D,U⟩|⟨D,U,a0⟩|⟨D,U,a0⟩|⟨D,U⟩;linarith only[g0,f0,e8,g1,g2,e9,g3,g4,un,uv,uk,cm,hg,ie,N,F,U];linarith only[g0,f0,e8,g1,g2,e9,g3,g4,ut,uv,cm,hg,ie,N,F,D,a0];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨D,U⟩|⟨D,U,a0⟩|⟨D,U,a0⟩|⟨D,U⟩;linarith only[g0,f0,g5,e8,g6,h.q.ha,g1,g2,e9,g3,g4,av,cm,hg,J,N,F,U];linarith only[g0,f0,g5,e8,g6,h.q.ha,g1,g2,e9,g3,g4,av,cm,hg,J,N,F,a0];linarith only[J,D];linarith only[J,D]
  ·rcases h.far1 hg more J with F|F;rcases ucN mix hp with ⟨D,U⟩|⟨D,U,a0⟩|⟨D,U,a0⟩|⟨D,U⟩;linarith only[J,D];linarith only[g0,e8,g1,g2,e9,g3,um,ut,uv,cm,ie,gr,her,J,N,F,a0];linarith only[J,D];linarith only[J,D];rcases hf with D|D;rcases h.bucket hg with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩;linarith only[F,I];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[g0,f0,h.q.he.2,e8,g1,g2,e9,g3,ut,uv,ie,J,N,F,D,j,a9];linarith only[J,K];linarith only[J,K];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[g0,f0,h.q.he.2,e8,g1,g2,e9,g3,ut,uv,ie,J,N,D,I,j,a9];linarith only[J,K];linarith only[J,K];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[g0,f0,e8,h.q.hv.2,g1,g2,e9,g3,ut,uv,ie,J,N,D,I,j,a9];linarith only[J,K];linarith only[J,K];rcases h.bucket hg with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩;linarith only[F,I];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[g0,f0,g5,e8,g6,h.q.ha,g1,g2,e9,g3,g4,av,J,N,F,D,j,a9];linarith only[J,K];linarith only[J,K];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[g0,f0,g5,e8,g6,h.q.ha,g1,g2,e9,g3,g4,av,J,N,D,I,j,a9];linarith only[J,K];linarith only[J,K];rcases ucN mix hp with ⟨K,a1⟩|⟨K,a1,a9⟩|⟨K,a1,a9⟩|⟨K,a1⟩;linarith only[J,K];linarith only[g0,f0,g5,e8,g6,h.q.ha,g1,g2,e9,g3,g4,av,J,N,D,I,j,a9];linarith only[J,K];linarith only[J,K]
  ·rcases id hp with F|⟨F,Q⟩|F;linarith only[J,F];rcases ucN mix hp with ⟨D,U⟩|⟨D,U,a0⟩|⟨D,U,a0⟩|⟨D,U⟩;linarith only[J,D];linarith only[J,U];rcases hf with I|I;linarith only[f0,e8,g1,g2,e9,g3,g4,ut,uv,cm,hg,ie,J,b1,Q,a0,I];linarith only[f0,g5,e8,g1,g2,e9,g3,g4,un,av,cm,hg,gr,b1,F,Q,a0,I];linarith only[F,D];rcases ucN mix hp with ⟨D,U⟩|⟨D,U,a0⟩|⟨D,U,a0⟩|⟨D,U⟩;linarith only[F,D];linarith only[F,U];linarith only[F,D];linarith only[g0,f0,e8,h.q.hv.2,e9,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,b1,F,U]
  ·rcases ucN mix hp with ⟨F,Q⟩|⟨F,Q,s⟩|⟨F,Q,s⟩|⟨F,Q⟩;linarith only[J,F];linarith only[J,Q];linarith only[J,F];linarith only[g0,f0,h.q.he.2,e8,e9,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,J,b1,Q]
  ·rcases ucN mix hp with ⟨F,Q⟩|⟨F,Q,s⟩|⟨F,Q,s⟩|⟨F,Q⟩;linarith only[J,F];linarith only[J,Q];linarith only[J,F];linarith only[g0,f0,h.q.he.2,e8,e9,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,J,N,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.cz
  have e9:=h.pay.pos
  have f0:=h.q.hi
  have g0:=h.b0
  have g1:=h.so
  have g2:=h.q.he.1
  have g3:=h.q.hc
  have g4:=h.pay.pole.1
  have g5:=h.q.hv.1
  have g6:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain S|S:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) S cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨V,W⟩,mixCell,jetCell⟩|⟨⟨V,W,l,a7⟩,mixCell,jetCell⟩|⟨⟨V,W,l,a7⟩,mixCell,jetCell⟩|⟨⟨V,W,l⟩,mixCell,jetCell⟩
   ·rcases nu with F|F
    ·have D:=F
     obtain ⟨I,j⟩:=mixCell
     linarith only[g3,g2,f0,g5,g6,g0,g1,e8,e9,g4,av,hg,hk,hL,hX,W,F,I,j]
    ·rcases uca nuq with D|⟨D,U⟩
     ·have I:=F
      obtain ⟨K,a1⟩:=mixCell
      linarith only[g3,f0,h.q.hv.2,g0,g1,e8,e9,ut,uv,hg,ie,hk,hL,hX,W,F,K,a1]
     ·have I:=F
      obtain ⟨K,a1⟩:=mixCell
      linarith only[hg,U,K]
   ·rcases nu with F|F
    ·have D:=F
     obtain ⟨I,j,a8,a3⟩:=mixCell
     linarith only[g3,g2,f0,g5,g6,g0,g1,e8,e9,g4,av,hg,hk,W,l,a7,F,I,a3]
    ·rcases uca nuq with D|⟨D,U⟩
     ·have I:=F
      obtain ⟨K,a1,a9,b8⟩:=mixCell
      linarith only[g3,f0,h.q.hv.2,g0,g1,e8,e9,ut,uv,hg,ie,hk,W,l,a7,F,K,b8]
     ·have I:=F
      obtain ⟨K,a1,a9,b8⟩:=mixCell
      linarith only[hg,U,K]
   ·rcases nu with F|F
    ·have D:=F
     obtain ⟨I,j,a8,a3⟩:=mixCell
     linarith only[g3,g2,f0,g5,g6,g0,g1,e8,e9,g4,av,hg,hk,W,l,a7,F,I,a3]
    ·rcases uca nuq with D|⟨D,U⟩
     ·have I:=F
      obtain ⟨K,a1,a9,b8⟩:=mixCell
      obtain O|O:=h.byR74 15
      ·obtain B|B:=step53 k 9;linarith only[g5,h.q.hv.2,g0,g1,hk,F,D,B];linarith only[g3,h.q.he.2,h.q.hv.2,e8,e9,um,ut,hk,S,W,l,a7,F,D,b8,O,B]
      ·obtain B|B:=step53 k 10
       ·linarith only[g3,g5,g0,g1,e8,e9,um,ut,ie,hk,S,W,l,a7,b8,O,B]
       ·rcases h.vCases with a4|⟨a4,d2,d9,e0,d5,d6⟩
        ·rcases h.fix with b2|⟨b2,d8,d1⟩;linarith only[g3,g2,f0,e8,e9,ut,hk,S,W,l,a7,b8,O,B,a4,b2];rcases h.cash67 with b6|⟨b6,e1⟩;linarith only[b2,b6];rcases h.uCases with c9|⟨c9,e5,e2,e6,e7⟩;linarith only[g3,g2,f0,e8,e9,hk,S,W,l,a7,b8,O,B,a4,b2,c9];linarith only[g3,g2,f0,e8,um,hk,S,W,l,a7,b8,O,B,a4,d1,e1,e2]
        ·have vr:=hv a4
         linarith only[g3,f0,g0,g1,e8,e9,g4,ie,hk,S,W,l,a7,b8,O,a4,d6]
     ·have I:=F
      obtain ⟨K,a1,a9,b8⟩:=mixCell
      linarith only[hg,U,K]
   ·rcases nu with F|F
    ·have D:=F
     obtain ⟨I,j,a8⟩:=mixCell
     linarith only[g3,g2,f0,g6,h.q.hs,g0,g1,e8,e9,ut,av,ur,hg,hk,lmu,xmu,l,F,a8]
    ·have D:=F
     obtain ⟨I,j,a8⟩:=mixCell
     linarith only[g3,g2,f0,h.q.hs,g0,g1,e8,e9,g4,ur,hk,rv,S,V,W,l,a8]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain F|F:=nu2;rcases nu with D|D;linarith only[g2,f0,g5,g6,g0,g1,e8,e9,g4,av,cm,hk,hL,lmu2,xmu2,S,y2,y,F,D];linarith only[g2,f0,g5,g6,g0,g1,e8,e9,g4,av,cm,hk,lmu2,xmu2,xmu,S,y2,y,F,D];rcases uca nuq2 with D|⟨D,U⟩;rcases nu with I|I;linarith only[g2,f0,g5,g6,g0,g1,e8,e9,g4,av,cm,hs,xmu2,lmu,xmu,S,y2,y,F,I];linarith only[f0,g0,g1,e8,e9,g4,ut,uv,cm,ie,hk,lmu2,xmu2,S,y2,y,F,D,I];rcases nu with I|I;linarith only[g2,f0,g5,g6,g0,g1,e8,e9,g4,av,cm,hk,lmu,xmu,S,y2,y,F,U,I];rcases h.bucket hg with K|⟨K,a1⟩|⟨K,a1⟩|⟨K,a1⟩;linarith only[S,K];linarith only[g2,f0,h.q.hs,g0,g1,e8,e9,g4,ur,hk,rv,xmu2,S,y2,y,D,U,I,a1];linarith only[g2,f0,h.q.hs,g0,g1,e8,e9,g4,ur,hk,rv,xmu2,y2,y,D,U,I,K,a1];linarith only[g2,f0,g0,g1,e8,e9,g4,ut,ur,cm,hk,rv,xmu,y2,y,F,D,I,a1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.cz
  have e9:=h.q.hc
  have f0:=h.q.hX
  have g0:=h.q.hL
  have g1:=h.q.hi
  have g2:=h.q.hv.1
  have g3:=h.q.he.1
  have g4:=h.b0
  have g5:=h.so
  have g6:=h.pay.pos
  have g7:=h.q.ha
  have g8:=h.pay.pole.1
  have g9:=h.q.he.2
  have h0:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with S|⟨S,a5⟩|⟨S,a5⟩|⟨S,a5⟩
  ·have oneAll:=unV (by decide) (one S) (mainY S) (mainY S)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at oneAll
   rcases oneAll with ⟨⟨V,W,l,a7⟩,mixCell,jetCell⟩|⟨⟨V,W,l⟩,mixCell,jetCell⟩|⟨⟨V,W,l⟩,mixCell,jetCell⟩|⟨⟨V,W⟩,mixCell,jetCell⟩|⟨⟨V,W,l,a7⟩,mixCell,jetCell⟩|⟨⟨V,W,l⟩,mixCell,jetCell⟩|⟨⟨V,W,l,_⟩,mixCell,jetCell⟩|⟨⟨V,W⟩,mixCell,jetCell⟩
   ·linarith only[g2,h0,g7,g4,g5,hg,hw,high.eq,V]
   ·linarith only[g2,h0,g7,g4,g5,hg,hw,high.eq,V]
   ·obtain ⟨F,Q,s⟩:=mixCell
    linarith only[e9,f0,g2,g7,g4,g5,e8,g6,g8,av,hg,ie,hw,high.eq,V,W,l,s]
   ·obtain ⟨F,Q⟩:=mixCell
    obtain D|D:=step53 r 57;linarith only[e9,g0,f0,g2,g4,e8,g6,g8,un,av,hg,ie,la,high.eq,V,W,Q,D];rcases h.vCases with I|⟨I,j,a8,a3,c1,c0⟩;rcases h.uCases with K|⟨K,a1,a9,b8,c2⟩;obtain O|O:=step53 k 35;linarith only[e9,g0,f0,g2,g4,g5,e8,g6,g8,ie,S,V,W,Q,D,K,O];linarith only[e9,g0,f0,g3,g1,e8,g6,g8,S,V,W,Q,D,I,K,O];linarith only[e9,g0,f0,g3,g1,g2,g4,g5,e8,g6,um,hg,high.eq,V,W,Q,a1,a9];linarith only[e9,g0,f0,g1,g4,g5,e8,g6,g8,hg,ie,high.eq,V,W,Q,I,j,c0]
   ·obtain ⟨F,Q,s,a2⟩:=mixCell
    linarith only[e9,g3,g1,g2,g7,g4,g5,e8,g6,g8,av,hg,high.eq,V,W,l,a7,a2]
   ·obtain ⟨F,Q,s⟩:=mixCell
    obtain D|D:=h.byR74 22;obtain I|I:=step53 r 44;linarith only[g2,h0,g7,g4,g5,hg,high.eq,V,I];linarith only[e9,g0,g1,g2,g4,e8,g6,ut,av,hg,la,high.eq,V,W,l,s,D,I];linarith only[e9,g0,g3,g1,g4,g5,e8,g6,ut,av,ie,high.eq,S,V,W,l,s,D]
   ·obtain ⟨F,Q,s,_⟩:=mixCell
    rcases h.ubv high with ⟨D,U⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o,b4⟩|⟨D,U,a0,o,b4⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];linarith only[e9,f0,g3,g1,e8,av,ie,lm,high.eq,high.w2,S,V,W,l,s,U,j];obtain I|I:=h.byR74 21;obtain K|K:=step53 r 42;linarith only[g2,h0,g7,hg,lm,high.eq,U,K];rcases h.vCases with O|⟨O,a6,b5,b9,c6,c8⟩;obtain B|B:=step53 p 158;linarith only[g9,g2,h0,high.eq,S,V,U,o,I,B];obtain a4|a4:=step53 k 53;linarith only[e9,f0,e8,ut,high.eq,S,V,W,l,s,D,a0,I,K,O,B,a4];linarith only[e9,f0,g1,g7,e8,ut,S,W,l,F,s,D,o,I,K,O,a4];linarith only[g9,h0,hg,high.eq,high.w2,I,O,a6];linarith only[e9,f0,g1,e8,ut,ie,high.eq,S,V,W,l,s,D,U,a0,o,I];rcases h.vCases with I|⟨I,j,a8,a3,c1,c0⟩;obtain K|K:=step53 i 0;obtain O|O:=step53 k 53;linarith only[lm,high.eq,S,V,U,I,K,O];linarith only[e9,f0,g9,g1,g7,e8,ut,high.eq,S,V,W,l,s,D,o,I,O];linarith only[g9,U,I,K];linarith only[g9,g1,high.w2,a0,I,j];linarith only[e9,f0,g3,g2,e8,ut,ie,lm,high.eq,S,V,W,l,s,D,U,o];linarith only[e9,f0,g3,g2,e8,ut,ie,lm,high.eq,S,V,W,l,s,D,U,o]
   ·rcases se S V with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2,b3⟩|⟨F,Q,s,a2,b3⟩
     ·rcases h.cash67 with D|⟨D,U⟩
      ·linarith only[F,D]
      ·obtain ⟨I,j⟩:=mixCell
       linarith only[e9,g0,f0,g3,g1,e8,av,ie,lm,high.eq,high.w2,S,V,y7,Q,U,j]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[e9,g0,f0,g1,g2,e8,ut,lm,high.eq,high.w2,S,V,y7,F,Q,a2,U]
     ·rcases h.vCases with D|⟨D,U,a0,o,b4,c4⟩
      ·obtain ⟨I,j⟩:=mixCell
       linarith only[e9,g0,f0,g9,g7,e8,ut,lm,high.eq,S,V,y7,F,Q,a2,D,j]
      ·linarith only[g9,g1,high.w2,s,D,U]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[e9,g0,f0,g3,g2,e8,ut,ie,lm,high.eq,S,V,y7,F,Q,a2,U]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[e9,g0,f0,g3,g2,e8,ut,ie,lm,high.eq,S,V,y7,F,Q,a2,U]
    ·rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2,b3⟩|⟨F,Q,s,a2,b3⟩
     ·rcases h.cash67 with D|⟨D,U⟩
      ·linarith only[F,D]
      ·obtain ⟨I,j⟩:=mixCell
       linarith only[e9,g0,f0,g3,g1,e8,av,ie,lm,high.eq,high.w2,S,W,ge8,Q,U,j]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[e9,g0,f0,g1,g2,e8,ut,lm,high.eq,high.w2,S,W,ge8,F,Q,a2,U]
     ·rcases h.vCases with D|⟨D,U,a0,o,b4,c4⟩
      ·obtain ⟨I,j⟩:=mixCell
       linarith only[e9,g0,f0,g9,g7,e8,ut,lm,high.eq,S,W,ge8,F,Q,a2,D,j]
      ·linarith only[g9,g1,high.w2,s,D,U]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[e9,g0,f0,g3,g2,e8,ut,ie,lm,high.eq,S,W,ge8,F,Q,a2,U]
     ·obtain ⟨D,U⟩:=mixCell
      linarith only[e9,g0,f0,g3,g2,e8,ut,ie,lm,high.eq,S,W,ge8,F,Q,a2,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[g0,f0,g3,g1,g4,g5,e8,g6,g8,av,lm,la,high.eq,high.w2,S,a5,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[g0,f0,g3,g1,g4,g5,e8,g6,g8,av,lm,la,high.eq,high.w2,S,a5,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[g0,f0,g3,g1,g4,g5,e8,g6,g8,av,lm,la,high.eq,high.w2,S,a5,y,y2]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end
section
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
theorem uChL:Rules53 .g 32 ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.cz
  have f0:=h.bi
  have g0:=h.q.hL
  have g1:=h.q.hr
  have g2:=h.q.hv.1
  have g3:=h.q.he.1
  have g4:=h.q.hv.2
  have g5:=h.q.hi
  have g6:=h.pay.pos
  have g7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,N,b1,c3⟩|⟨J,N⟩|⟨J,N⟩|⟨J,N⟩|⟨J,N⟩
  ·linarith only[e8,g5,h.q.hs,f0,e9,g6,g7,un,ue,ezr,erz,J,N,c3]
  ·rcases h.noGPay with F|⟨F,Q⟩|F
   ·rcases h.ucJ with ⟨D,U⟩|⟨D,U⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩
    ·rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];linarith only[e8,g0,g2,f0,e9,g6,un,ezr,erz,az,hz.hw,J,N,F,j]
    ·linarith only[e8,g0,g2,g4,h.so,e9,h.limit,g6,ut,ez,J,N,F,D,U]
    ·rcases h.ucM with I|I|I|I|⟨I,j⟩|I|I|I;linarith only[D,I];linarith only[U,I];linarith only[e8,g0,g3,g2,g1,f0,e9,ut,erz,J,N,F,D,o,I];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,I];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,j];linarith only[e8,g0,g3,g2,g4,g1,f0,e9,ut,erz,J,N,D,a0,I];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,I];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,I]
    ·rcases h.zero66 with I|I|I|I;linarith only[D,I];linarith only[U,I];rcases h.ufO D U with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with O|O;linarith only[e8,g0,g1,f0,e9,ut,ezr,erz,J,N,F,D,o,I,O];linarith only[e8,g0,g3,g4,g1,f0,e9,h.limit,ut,erz,hz.hw,J,N,D,O];rcases alignedPay with O|⟨O,a6⟩;linarith only[e8,g0,g1,f0,e9,ut,ezr,erz,J,N,F,D,o,I,O];linarith only[e8,g0,g2,g4,g1,f0,e9,h.limit,ut,erz,J,N,D,I,a6];linarith only[e8,g0,g2,g1,f0,e9,ut,erz,J,N,F,D,o,I,K];rcases alignedPay with O|O;linarith only[e8,g0,g1,f0,e9,ut,ezr,erz,J,N,F,D,o,I,O];linarith only[e8,g0,g2,g4,g1,f0,e9,h.limit,ut,erz,J,N,D,I,O];rcases alignedPay with O|O;linarith only[e8,g0,g1,f0,e9,ut,ezr,erz,J,N,F,D,o,I,O];linarith only[e8,g0,g3,g2,g4,g1,f0,e9,h.limit,ut,erz,J,N,D,O];linarith only[e8,g0,g4,f0,e9,ut,ez,erz,J,N,F,D,a0,o,I]
    ·linarith only[e8,g0,g2,g1,f0,e9,ut,ez,ezr,erz,J,N,D,a0,o]
    ·rcases h.zero66 with I|I|I|I
     ·linarith only[D,I]
     ·linarith only[U,I]
     ·rcases h.vCases with K|⟨K,a1,a9,b8,c2,c5⟩
      ·rcases h.ufO D U with ⟨O,alignedPay⟩|⟨⟨O,a6⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with B|B;linarith only[e8,g0,g1,f0,e9,ut,erz,J,N,F,D,o,I,K,B];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,B];rcases alignedPay with B|⟨B,b7⟩;linarith only[e8,g0,g1,f0,e9,ut,erz,J,N,F,D,o,I,K,B];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,b7];linarith only[e8,g0,g3,g2,g1,f0,e9,ut,ez,erz,J,N,D,o,O];rcases alignedPay with B|B;linarith only[e8,g0,g1,f0,e9,ut,erz,J,N,F,D,o,I,K,B];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,B];rcases alignedPay with B|B;linarith only[e8,g0,g1,f0,e9,ut,erz,J,N,F,D,o,I,K,B];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,B]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
       linarith only[g3,g4,J,F,a0,K,vr,vw]
     ·linarith only[e8,g0,g4,f0,e9,ut,ez,erz,J,N,F,D,a0,o,I]
    ·rcases h.zero66 with I|I|I|I
     ·linarith only[D,I]
     ·linarith only[U,I]
     ·rcases h.vCases with K|⟨K,a1,a9,b8,c2,c5⟩
      ·rcases h.ufO D U with ⟨O,alignedPay⟩|⟨⟨O,a6⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with B|B;linarith only[e8,g0,g1,f0,e9,ut,erz,J,N,F,D,o,I,K,B];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,B];rcases alignedPay with B|⟨B,b7⟩;linarith only[e8,g0,g1,f0,e9,ut,erz,J,N,F,D,o,I,K,B];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,b7];linarith only[e8,g0,g3,g2,g1,f0,e9,ut,ez,erz,J,N,D,o,O];rcases alignedPay with B|B;linarith only[e8,g0,g1,f0,e9,ut,erz,J,N,F,D,o,I,K,B];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,B];rcases alignedPay with B|B;linarith only[e8,g0,g1,f0,e9,ut,erz,J,N,F,D,o,I,K,B];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,B]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
       linarith only[g3,g4,J,F,a0,K,vr,vw]
     ·linarith only[e8,g0,g4,f0,e9,ut,ez,erz,J,N,F,D,a0,o,I]
   ·rcases h.cash67 with D|⟨D,U⟩;linarith only[F,D];linarith only[e8,g0,g2,f0,e9,g6,h.pay.floor,un,ezr,erz,az,hz.hw,J,N,U]
   ·rcases h.ucJ with ⟨D,U⟩|⟨D,U⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];linarith only[e8,g0,g3,g2,g1,f0,e9,av,ez,ezr,erz,J,N,F,j];linarith only[e8,g0,h.q.he.2,g5,f0,e9,h.limit,g7,un,ez,ezr,J,N,F,U];rcases h.ucM with I|I|I|I|⟨I,j⟩|I|I|I;linarith only[D,I];linarith only[U,I];linarith only[e8,g0,g3,g5,g2,g1,f0,e9,ut,erz,J,N,D,o,I];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,I];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,j];linarith only[e8,g0,g3,g2,g4,g1,f0,e9,ut,erz,J,N,D,a0,I];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,I];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,I];rcases h.zero66 with I|I|I|I;linarith only[D,I];linarith only[U,I];rcases h.ufO D U with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with O|O;linarith only[e8,g0,g3,g5,g1,f0,e9,ut,erz,hz.hw,J,N,D,K,O];linarith only[e8,g0,g3,g2,g4,g1,f0,e9,h.limit,ut,erz,J,N,D,O];rcases alignedPay with O|⟨O,a6⟩;linarith only[e8,g0,g5,g2,g1,f0,e9,ut,erz,J,N,D,I,a1,O];linarith only[e8,g0,g2,g4,g1,f0,e9,h.limit,ut,erz,J,N,D,I,a6];linarith only[e8,g0,g5,g2,g1,f0,e9,ut,erz,J,N,D,o,I,K];rcases alignedPay with O|O;linarith only[e8,g0,g2,g1,f0,e9,ut,erz,J,N,D,o,I,K,O];linarith only[e8,g0,g2,g4,g1,f0,e9,h.limit,ut,erz,J,N,D,I,O];rcases alignedPay with O|O;linarith only[e8,g0,g2,g1,f0,e9,ut,erz,J,N,D,o,I,K,O];linarith only[e8,g0,g3,g2,g4,g1,f0,e9,h.limit,ut,erz,J,N,D,O];rcases h.zero67 with K|K|K|⟨K,a1⟩|K|K|K;linarith only[D,K];linarith only[U,K];linarith only[e8,g0,g3,g5,g2,g1,f0,e9,ut,erz,J,N,D,I,K];linarith only[e8,g0,g3,g5,g2,f0,e9,g7,un,ezr,erz,J,N,I,a1];linarith only[e8,g0,g2,g1,h.q.ha,f0,e9,re,ut,erz,J,N,D,o,K];linarith only[e8,g0,g3,g2,f0,e9,g7,un,ezr,erz,J,N,o,I,K];linarith only[e8,g0,g2,g1,f0,e9,re,ut,erz,J,N,D,a0,I,K];linarith only[e8,g0,g2,g1,f0,e9,re,ut,ez,erz,J,N,D,a0,o];rcases h.ufO D U with ⟨I,alignedPay⟩|⟨⟨I,j⟩,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩;rcases alignedPay with K|K;linarith only[e8,g0,g3,g5,g2,g1,f0,e9,ut,erz,J,N,D,I,K];linarith only[e8,g0,g3,g2,g4,g1,f0,e9,h.limit,ut,erz,J,N,D,K];rcases alignedPay with K|⟨K,a1⟩;linarith only[e8,g0,g2,g1,f0,e9,re,ut,ue,erz,J,N,D,j,K];linarith only[e8,g0,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,K,a1];linarith only[e8,g0,g2,g4,g1,f0,e9,ut,erz,hz.hw,J,N,D,o,I];rcases alignedPay with K|K;linarith only[e8,g0,g2,g1,f0,e9,re,ut,erz,J,N,D,o,I,K];linarith only[e8,g0,g2,g4,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,K];rcases alignedPay with K|K;linarith only[e8,g0,g2,g1,f0,e9,re,ut,erz,J,N,D,o,I,K];linarith only[e8,g0,g3,g2,g4,g1,f0,e9,h.limit,ut,erz,J,N,D,K];rcases h.ufO D U with ⟨I,alignedPay⟩|⟨⟨I,j⟩,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩;rcases alignedPay with K|K;linarith only[e8,g0,g3,g5,g2,g1,f0,e9,ut,erz,J,N,D,I,K];linarith only[e8,g0,g3,g2,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,K];rcases alignedPay with K|⟨K,a1⟩;linarith only[e8,g0,g2,g1,f0,e9,re,ut,ue,erz,J,N,D,j,K];linarith only[e8,g0,g2,g4,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,a1];linarith only[e8,g0,g3,g2,g4,g1,f0,e9,ut,erz,J,N,D,o,I];rcases alignedPay with K|K;linarith only[e8,g0,g2,g1,f0,e9,re,ut,erz,J,N,D,o,I,K];linarith only[e8,g0,g2,g4,g1,f0,e9,h.limit,ut,ez,erz,J,N,D,K];rcases alignedPay with K|K;linarith only[e8,g0,g2,g1,f0,e9,re,ut,erz,J,N,D,o,I,K];linarith only[e8,g0,g3,g2,g4,g1,f0,e9,h.limit,ut,erz,J,N,D,K]
  ·rcases h.fix with F|⟨F,Q,s⟩;rcases h.noGPay with D|⟨D,U⟩|D;linarith only[e8,g0,g3,g2,g4,f0,e9,g6,ut,erz,az,J,N,F,D];linarith only[F,D];linarith only[e8,g0,g2,g4,g1,h.q.ha,f0,e9,ut,ezr,erz,J,N,F,D];rcases h.cash67 with D|⟨D,U⟩;linarith only[F,D];linarith only[e8,g0,g3,g2,g4,g1,h.q.ha,f0,e9,h.pay.floor,ezr,erz,J,N,U]
  ·rcases h.fix with F|⟨F,Q,s⟩;linarith only[e8,g0,g2,g4,g1,f0,e9,ut,rb,ez,erz,J,N,F];linarith only[e8,g0,g3,g2,g4,g1,h.q.ha,f0,e9,h.pay.floor,ezr,erz,J,N,s]
  ·linarith only[e8,g0,g5,f0,e9,g6,ut,uv,uk,ez,kz,kwz,J,N]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.cz
  have e9:=h.q.hL
  have f0:=h.q.hi
  have g0:=h.pay.pole.1
  have g1:=h.bi
  have g3:=h.pay.pos
  have g4:=h.q.he.1
  have g5:=h.q.ha
  have g8:=h.q.hv.2
  have g9:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,N⟩|⟨J,N⟩|⟨J,N,b1⟩|⟨J,N,b1⟩|⟨J,N⟩;rcases hf with F|F;obtain D|D:=h.byR74 31;linarith only[e9,h.q.he.2,g5,g1,e8,g0,h.pay.floor,un,uk,cm,hg,ie,lf,N,F,D];rcases h.bucket hg with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩;obtain K|K:=ubV hb0 (by decide) (-49);rcases h.vCases with O|⟨O,a6,b5,b9,c6,c8⟩;linarith only[h.q.hc,e9,g4,g5,h.q.hK,g1,e8,h.pay.floor,uk,ie,lf,N,D,I,K,O];linarith only[h.q.hc,e9,g8,g1,e8,un,uk,ie,lf,N,D,I,K,O,c6];linarith only[h.q.hc,e9,f0,g8,g1,e8,g0,h.pay.floor,un,av,uk,ie,N,D,I,K];linarith only[e9,h.q.he.2,f0,g1,e8,g0,h.pay.floor,un,av,uk,ie,lf,N,F,I,j];linarith only[e9,f0,g8,h.q.hK,g1,e8,g0,h.pay.floor,av,uk,ie,lf,N,F,I,j];linarith only[e9,h.q.he.2,f0,h.q.hK,g1,e8,g0,h.pay.floor,av,uk,ie,lf,N,F,I,j];linarith only[e9,g4,f0,g9,g5,h.b0,h.so,e8,g3,g0,av,cm,hg,J,N,F];rcases h.far1 hg more J with F|F;rcases hf with D|D;linarith only[e9,g4,f0,g1,h.so,e8,g3,um,ut,cm,hg,ie,J,N,D];obtain I|I:=h.byR74 17;linarith only[e9,h.q.he.2,g9,g5,h.b0,h.so,e8,g3,g0,av,cm,hg,J,N,D,I];rcases h.bucket hg with K|⟨K,a1⟩|⟨K,a1⟩|⟨K,a1⟩;rcases h.uCases with O|⟨O,a6,b5,b9,c6⟩;obtain B|B:=step53 k 14;linarith only[h.q.hc,e9,g9,h.b0,h.so,e8,g3,g0,ie,J,N,I,K,O,B];linarith only[h.q.hc,e9,f0,g1,h.so,e8,g3,g0,ie,J,N,I,K,O,B];linarith only[h.q.hc,e9,g4,f0,h.b0,h.so,e8,g3,um,uv,hg,J,N,D,a6,b5];linarith only[e9,g4,f0,g9,g5,h.b0,h.so,e8,g3,g0,av,J,N,D,K,a1];linarith only[e9,g4,f0,g9,g5,h.b0,h.so,e8,g3,g0,av,J,N,D,K,a1];linarith only[e9,g4,f0,g9,g5,h.b0,h.so,e8,g3,g0,av,J,N,D,K,a1];linarith only[e9,g4,f0,g1,h.so,e8,g3,um,ut,cm,ie,gr,J,N,F];rcases id hp with F|⟨F,Q⟩|F;linarith only[J,F];linarith only[g4,f0,g1,h.so,e8,g3,ut,uv,cm,hg,ie,gr,J,b1,Q];linarith only[e9,f0,g8,g1,e8,g0,h.pay.floor,uv,av,cm,ie,gr,her,hw,b1,F];linarith only[e9,f0,g8,g1,e8,g0,h.pay.floor,uv,av,cm,ie,gr,her,hw,J,b1];linarith only[e9,f0,g8,g1,e8,g0,h.pay.floor,uv,av,cm,ie,gr,her,hw,J,N]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hi
  have f0:=h.pay.pos
  have g0:=h.q.he.1
  have g3:=h.q.hc
  have g4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨V,W⟩|⟨V,W,l,a7⟩|⟨V,W,l,a7⟩|⟨V,W,l⟩;rcases nu with F|F;linarith only[g3,g0,e8,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,f0,g4,av,hg,hs,hL,V,W,F];linarith only[g3,g0,e8,h.bi,h.so,h.cz,f0,um,ut,hg,ie,hs,hL,V,W,F];rcases nu with F|F;linarith only[g3,g0,e8,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,f0,g4,av,hg,hs,V,W,a7,F];linarith only[g3,g0,e8,h.bi,h.so,h.cz,f0,um,ut,hg,ie,hs,V,W,a7,F];rcases nu with F|F;linarith only[g3,g0,e8,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,f0,g4,av,hg,hs,V,W,a7,F];linarith only[g3,g0,e8,h.bi,h.so,h.cz,f0,um,ut,hg,ie,hs,V,W,a7,F];linarith only[g3,e8,h.q.hr,h.q.hs,h.bi,h.cz,f0,g4,un,ue,ie,hs,S,V,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F;linarith only[g0,e8,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,f0,g4,av,cm,hk,hL,lmu,S,y,F];linarith only[g0,e8,h.bi,h.so,h.cz,f0,g4,ur,cm,ie,hs,rv,lmu,S,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.cz
  have e9:=h.bi
  have f0:=h.q.hc
  have g0:=h.q.hi
  have g1:=h.q.hv.1
  have g2:=h.q.he.1
  have g3:=h.q.hL
  have g4:=h.pay.pos
  have g5:=h.so
  have g6:=h.q.ha
  have g7:=h.b0
  have g8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with S|⟨S,a5⟩|⟨S,a5⟩|⟨S,a5⟩
  ·specialize one S
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨V,W,l,a7⟩|⟨V,W,l⟩|⟨V,W,l⟩|⟨V,W⟩|⟨V,W,l,a7⟩|⟨V,W,l⟩|⟨V,W,l,_⟩|⟨V,W⟩
   ·linarith only[g1,h.q.hv.2,g6,g7,g5,hg,hw,high.eq,V]
   ·linarith only[g1,h.q.hv.2,g6,g7,g5,hg,hw,high.eq,V]
   ·linarith only[f0,g1,g6,g7,g5,e8,g4,g8,av,hg,ie,hw,high.eq,V,W,l]
   ·obtain F|F:=h.byR74 14;obtain D|D:=step53 r 28;linarith only[g1,h.q.hv.2,g6,g7,g5,hg,high.eq,V,D];linarith only[f0,g3,g1,g7,g5,e8,g4,ut,av,hg,la,high.eq,V,W,F,D];rcases h.uCases with D|⟨D,U,a0,o,b4⟩;linarith only[f0,g3,g2,g0,e9,g5,e8,g4,g8,ie,S,V,W,F,D];obtain I|I:=step53 r 30;linarith only[g1,g7,g5,hg,ie,high.eq,V,F,a0,I];linarith only[f0,g3,g2,g0,e9,g5,e8,g4,uv,S,V,W,D,U,I]
   ·linarith only[f0,g2,g0,g1,g6,g7,g5,e8,g4,g8,av,hg,high.eq,V,W,a7]
   ·obtain F|F:=step53 r 22;obtain D|D:=h.byR74 10;linarith only[h.q.he.2,g1,h.q.hv.2,g6,g7,g5,hg,high.eq,V,D];linarith only[g1,g6,g7,g5,hg,ie,high.eq,V,F,D];rcases h.uCases with D|⟨D,U,a0,o,b4⟩;obtain I|I:=h.byR74 11;rcases h.vCases with K|⟨K,a1,a9,b8,c2,c5⟩;linarith only[f0,g3,g0,g7,e8,g4,g8,hg,la,high.eq,V,l,F,D,I,K];linarith only[h.q.he.2,hg,high.eq,V,I,a1,b8];linarith only[f0,g3,g2,g0,e9,g5,e8,g4,g8,ie,S,V,l,D,I];obtain I|I:=step53 k 21;linarith only[f0,g3,g1,g7,g5,e8,g4,um,hg,ie,high.eq,V,l,U,a0,I];linarith only[f0,g3,g2,g0,e9,e8,g4,uv,hg,high.eq,V,l,D,U,a0,I]
   ·rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2,b3⟩|⟨F,Q,s,a2,b3⟩;rcases h.cash67 with D|⟨D,U⟩;linarith only[F,D];obtain I|I:=h.byR74 10;linarith only[f0,h.q.he.2,g1,g6,e9,e8,g4,av,hg,lm,high.w2,V,W,l,U,I];rcases h.uCases with K|⟨K,a1,a9,b8,c2⟩;obtain O|O:=h.byT74 10;obtain B|B:=step53 p 18;obtain a4|a4:=step53 a 1;linarith only[g2,g0,un,high.eq,S,V,U,I,O,B,a4];obtain b2|b2:=ubS (ubj a) (by decide) 0;linarith only[ay,a4,b2];obtain b6|b6:=step53 k 26;linarith only[g1,un,ie,lm,high.eq,high.w5,S,V,U,O,B,b6];linarith only[f0,g0,e9,e8,ie,high.eq,high.w5,S,V,W,l,U,K,O,B,b6];obtain a4|a4:=step53 k 26;linarith only[f0,g1,e9,e8,ie,high.eq,high.w5,S,V,W,l,U,I,K,O,a4];linarith only[f0,g0,e9,e8,ie,high.eq,high.w2,S,V,W,l,U,I,K,O,a4];obtain B|B:=step53 k 26;linarith only[f0,g1,e9,e8,g4,ie,high.eq,high.w5,S,V,W,l,U,I,K,B];rcases h.vCases with a4|⟨a4,d2,d9,e0,d5,d6⟩;obtain b2|b2:=step53 T 46;obtain b6|b6:=h.byT74 11;linarith only[f0,g2,g0,e9,e8,high.eq,S,V,W,l,U,I,K,B,a4,b6];linarith only[un,b2,b6];obtain b6|b6:=h.byT74 11;linarith only[K,b2,b6];linarith only[f0,g2,g0,e9,e8,h.pay.floor,high.eq,S,V,W,l,I,K,B,a4,b6];linarith only[un,O,d5];obtain O|O:=h.byR74 11;linarith only[f0,e9,e8,g4,uv,ie,lm,high.eq,S,V,W,l,U,K,a9,O];linarith only[f0,g2,g0,e9,e8,h.pay.floor,uv,high.eq,high.w5,S,V,W,l,U,K,O];obtain D|D:=h.byR74 10;linarith only[f0,g1,g6,e9,e8,ut,high.eq,high.w2,S,V,W,l,F,Q,a2,D];rcases h.vCases with I|⟨I,j,a8,a3,c1,c0⟩;obtain K|K:=step53 p 79;linarith only[f0,e9,e8,ut,ie,high.eq,S,V,W,l,F,Q,a2,D,I,K];linarith only[f0,g2,g0,e9,e8,ut,high.eq,S,V,W,l,F,Q,D,I,K];linarith only[f0,g0,e9,e8,g8,ie,high.eq,S,V,W,l,a2,D,I,j,c0];rcases h.vCases with D|⟨D,U,a0,o,b4,c4⟩;linarith only[f0,g0,g6,e9,e8,ut,lm,high.eq,S,V,W,l,F,Q,a2,D];linarith only[h.q.he.2,g0,high.w2,s,D,U];linarith only[f0,g2,g1,e9,e8,ut,ie,lm,high.eq,S,V,W,l,F,Q,a2];linarith only[f0,g2,g1,e9,e8,ut,ie,lm,high.eq,S,V,W,l,F,Q,a2]
   ·rcases se S V with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2,b3⟩|⟨F,Q,s,a2,b3⟩;rcases h.cash67 with D|⟨D,U⟩;linarith only[F,D];linarith only[f0,g3,g2,g0,e9,e8,h.pay.floor,av,ie,lm,high.eq,high.w2,S,V,y7,U];linarith only[f0,g3,g2,g0,g1,e9,e8,ut,high.eq,high.w2,S,V,y7,F,Q,a2];linarith only[f0,g3,g0,e9,e8,ut,ie,lm,high.w2,high.w5,S,V,y7,F,Q,a2];linarith only[f0,g3,g2,g1,e9,e8,ut,ie,lm,high.eq,S,V,y7,F,Q,a2];linarith only[f0,g3,g2,g1,e9,e8,ut,ie,lm,high.eq,S,V,y7,F,Q,a2]
    ·rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2⟩|⟨F,Q,s,a2,b3⟩|⟨F,Q,s,a2,b3⟩;rcases h.cash67 with D|⟨D,U⟩;linarith only[F,D];linarith only[f0,g3,g2,g0,e9,e8,h.pay.floor,av,ie,lm,high.eq,high.w2,S,W,ge8,U];linarith only[f0,g3,g2,g0,g1,e9,e8,ut,high.eq,high.w2,S,W,ge8,F,Q,a2];linarith only[f0,g3,g0,e9,e8,ut,ie,lm,high.w2,high.w5,S,W,ge8,F,Q,a2];linarith only[f0,g3,g2,g1,e9,e8,ut,ie,lm,high.eq,S,W,ge8,F,Q,a2];linarith only[f0,g3,g2,g1,e9,e8,ut,ie,lm,high.eq,S,W,ge8,F,Q,a2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 S with F|⟨F,Q⟩|F;linarith only[g3,g2,g0,g1,g6,g7,g5,e8,g4,g8,av,high.eq,S,a5,y,F];linarith only[g2,g0,g1,g6,g7,g5,e8,g4,g8,av,high.eq,S,a5,y,F,Q];rcases h.ubv high with ⟨D,U⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o⟩|⟨D,U,a0,o,b4⟩|⟨D,U,a0,o,b4⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];linarith only[g3,g2,g0,e9,e8,g4,av,ie,lm,high.eq,high.w2,S,a5,y,F,j];linarith only[g3,g2,g0,g1,e9,e8,ut,high.eq,high.w2,S,a5,y,F,D,U,o];linarith only[g3,g0,e9,e8,g4,ut,lm,high.eq,high.w2,S,a5,y,F,D,U,o];linarith only[g3,g2,g1,e9,e8,ut,ie,lm,high.eq,S,a5,y,F,D,U,o];linarith only[g3,g2,g1,e9,e8,ut,ie,lm,high.eq,S,a5,y,F,D,U,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 S with F|⟨F,Q,s⟩|F;linarith only[g3,g2,g0,g1,g6,g7,g5,e8,g4,g8,av,high.eq,S,a5,y,F];linarith only[g2,g0,g6,e9,g5,e8,g4,g8,av,lm,high.eq,high.w2,S,a5,y,Q];linarith only[g3,g2,g0,e9,e8,g8,h.pay.floor,av,ie,lm,high.eq,high.w2,S,a5,y,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g3,g2,g0,g1,g6,e9,g5,e8,g4,g8,av,cm,high.eq,high.w2,a5,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end
