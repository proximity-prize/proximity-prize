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
theorem uChI:MixRules62 .psi 32 ⟨40000003000,28980354650,-39999997000,12708981370,19810349184,-32519330154,-7298116980,0,49389897,120,289459795,370338461,-10822990459,10,1160958962,0,29907432⟩ 984997987:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hc
  have e6:=h.bi
  have e7:=h.q.hL
  have e8:=h.cz
  have e9:=h.q.hr
  have f0:=h.q.hv.1
  have g0:=h.q.hv.2
  have g1:=h.q.he.1
  have g2:=h.q.hi
  have g3:=h.pay.pos
  have g4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,S,b8,c7⟩|⟨J,S⟩|⟨J,S⟩|⟨J,S⟩|⟨J,S⟩
  ·have mixZ:=uo5 (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K,l,a9⟩|⟨N,K,l,a9,b6⟩;linarith only[e5,f0,h.q.hs,e6,e8,g3,g4,re,ue,ezr,erz,J,S,c7,a9];linarith only[e5,f0,h.q.hs,e6,g3,g4,re,ue,ezr,erz,J,S,c7,a9,b6]
  ·have mixZ:=ukU (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K⟩|⟨N,K,l⟩
   ·rcases h.noGPay with I|⟨I,W⟩|I
    ·rcases h.ucJ with ⟨F,U⟩|⟨F,U⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩
     ·rcases h.cash67 with D|⟨D,B⟩;linarith only[F,D];obtain O|O:=h.byT74 17;linarith only[e5,e7,g1,f0,e9,h.q.ha,e6,e8,ezr,erz,J,S,K,I,B,O];obtain Q|Q:=step53 w 0;linarith only[e5,e7,e9,h.q.ha,e6,e8,g3,un,ez,ezr,J,S,K,I,B,Q];linarith only[e5,e7,g1,f0,e6,e8,g3,ezr,erz,az,J,S,K,I,O,Q]
     ·linarith only[e5,e7,f0,g0,h.so,e8,h.limit,g3,ut,ez,J,S,K,I,F,U]
     ·rcases h.ucM with D|D|D|D|⟨D,B⟩|D|D|D;linarith only[F,D];linarith only[U,D];linarith only[e5,e7,f0,e9,e6,e8,re,ut,erz,J,S,K,I,F,j,D];linarith only[e5,e7,g1,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D];linarith only[e5,e7,f0,e9,e6,e8,h.limit,re,ut,erz,J,S,K,F,D,B];linarith only[e5,e7,f0,g0,e9,e6,e8,re,ut,erz,J,S,K,F,a1,D];linarith only[e5,e7,f0,e9,e6,e8,h.limit,ut,ez,ezr,erz,J,S,K,F,D];linarith only[e5,e7,f0,e9,e6,e8,h.limit,ut,ez,ezr,erz,J,S,K,F,D]
     ·rcases h.zero66 with D|D|D|D;linarith only[F,D];linarith only[U,D];rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,g0,e6,e8,h.limit,g4,un,ezr,erz,hz.hw,J,S,K,D,Q];rcases alignedPay with Q|⟨Q,b3⟩;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D,b3];linarith only[e5,e7,e9,e6,e8,ut,erz,hz.hw,J,S,K,I,F,j,D,O];rcases alignedPay with Q|Q;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D,Q];rcases alignedPay with Q|Q;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D,Q];linarith only[e5,e7,f0,e6,e8,ut,ez,erz,J,S,K,I,F,a1,j,D]
     ·linarith only[e5,e7,f0,e9,e6,e8,re,ut,ez,erz,J,S,K,F,a1,j]
     ·rcases h.zero66 with D|D|D|D;linarith only[F,D];linarith only[U,D];rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,g1,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,Q];rcases alignedPay with Q|⟨Q,b3⟩;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,e9,e6,e8,h.limit,ut,erz,hz.hw,J,S,K,F,D,Q,b3];linarith only[e5,e7,f0,g0,e9,e6,e8,ut,erz,J,S,K,F,j,D,O];rcases alignedPay with Q|Q;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D,Q];rcases alignedPay with Q|Q;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D,Q];linarith only[e5,e7,f0,e6,e8,ut,ez,erz,J,S,K,I,F,a1,j,D]
     ·rcases h.zero66 with D|D|D|D;linarith only[F,D];linarith only[U,D];rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,g1,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,Q];rcases alignedPay with Q|⟨Q,b3⟩;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D,b3];linarith only[e5,e7,f0,g0,e9,e6,e8,ut,erz,J,S,K,F,j,D,O];rcases alignedPay with Q|Q;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D,Q];rcases alignedPay with Q|Q;linarith only[e5,e7,e9,e6,e8,ut,ezr,erz,J,S,K,I,F,j,D,Q];linarith only[e5,e7,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D,Q];linarith only[e5,e7,f0,e6,e8,ut,ez,erz,J,S,K,I,F,a1,j,D]
    ·rcases h.cash67 with F|⟨F,U⟩;linarith only[I,F];obtain D|D:=h.byT74 17;obtain O|O:=step53 w 0;obtain Q|Q:=step53 T 65;obtain s|s:=h.byT74 16;linarith only[e5,e7,g1,e9,h.q.ha,e6,e8,un,ue,erz,J,S,K,U,O,s];linarith only[un,Q,s];obtain s|s:=h.byT74 16;linarith only[e5,e7,g1,g2,f0,e6,e8,av,ezr,J,S,K,U,O,Q,s];linarith only[e5,e7,e9,h.q.ha,e6,e8,h.pay.floor,re,ue,ezr,erz,J,S,K,O,s];linarith only[e5,e7,g1,f0,e6,e8,h.pay.floor,ezr,erz,az,J,S,K,U,D,O];obtain O|O:=step53 w 0;linarith only[e5,e7,e9,e6,e8,h.pay.floor,re,av,ue,ezr,erz,J,S,K,D,O];linarith only[e5,e7,g1,f0,e6,e8,g3,h.pay.floor,ezr,erz,az,J,S,K,D,O]
    ·rcases h.ucJ with ⟨F,U⟩|⟨F,U⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩;rcases h.cash67 with D|⟨D,B⟩;linarith only[F,D];linarith only[e5,e7,g1,f0,e9,e6,e8,av,ez,ezr,erz,J,S,K,I,B];linarith only[e5,e7,h.q.he.2,g2,e6,e8,h.limit,g4,un,ez,ezr,J,S,K,I,U];rcases h.ucM with D|D|D|D|⟨D,B⟩|D|D|D;linarith only[F,D];linarith only[U,D];linarith only[e5,e7,g2,f0,e9,e6,e8,re,ut,erz,J,S,K,F,j,D];linarith only[e5,e7,g1,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D];linarith only[e5,e7,f0,e9,e6,e8,h.limit,re,ut,erz,J,S,K,F,D,B];linarith only[e5,e7,f0,g0,e9,e6,e8,re,ut,erz,J,S,K,F,a1,D];linarith only[e5,e7,f0,e9,e6,e8,h.limit,re,ut,ez,erz,J,S,K,F,D];linarith only[e5,e7,f0,e9,e6,e8,h.limit,re,ut,ez,erz,J,S,K,F,D];rcases h.zero66 with D|D|D|D;linarith only[F,D];linarith only[U,D];rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;linarith only[e5,e7,g2,e9,e6,e8,ut,erz,hz.hw,J,S,K,F,D,O,Q];linarith only[e5,e7,g0,e6,e8,h.limit,g4,un,ezr,erz,hz.hw,J,S,K,D,Q];rcases alignedPay with Q|⟨Q,b3⟩;linarith only[e5,e7,g2,f0,e9,e6,e8,ut,erz,J,S,K,F,D,b1,Q];linarith only[e5,e7,f0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D,Q,b3];linarith only[e5,e7,g2,f0,e9,e6,e8,ut,erz,J,S,K,F,j,D,O];rcases alignedPay with Q|Q;linarith only[e5,e7,f0,e9,e6,e8,ut,erz,J,S,K,F,j,D,O,Q];linarith only[e5,e7,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D,Q];rcases alignedPay with Q|Q;linarith only[e5,e7,f0,e9,e6,e8,ut,erz,J,S,K,F,j,D,O,Q];linarith only[e5,e7,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,D,Q];rcases h.zero67 with O|O|O|⟨O,b1⟩|O|O|O;linarith only[F,O];linarith only[U,O];linarith only[e5,e7,g1,g2,f0,e9,e6,e8,ut,erz,J,S,K,F,D,O];linarith only[e5,e7,f0,e9,e6,e8,re,ut,ue,erz,J,S,K,F,D,b1];linarith only[e5,e7,f0,e9,h.q.ha,e6,e8,re,ut,erz,J,S,K,F,j,O];linarith only[e5,e7,f0,e9,e6,e8,re,ut,erz,J,S,K,F,a1,D,O];linarith only[e5,e7,f0,e9,e6,e8,re,ut,erz,J,S,K,F,a1,D,O];linarith only[e5,e7,f0,e9,e6,e8,re,ut,ez,erz,J,S,K,F,a1,j];rcases h.ufO F U with ⟨D,alignedPay⟩|⟨⟨D,B⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with O|O;linarith only[e5,e7,g1,g2,f0,e9,e6,e8,ut,erz,J,S,K,F,D,O];linarith only[e5,e7,g1,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,O];rcases alignedPay with O|⟨O,b1⟩;linarith only[e5,e7,f0,e9,e6,e8,re,ut,ue,erz,J,S,K,F,B,O];linarith only[e5,e7,f0,e9,e6,e8,h.limit,re,ut,ez,erz,J,S,K,F,b1];linarith only[e5,e7,f0,e9,e6,e8,ut,ez,ezr,erz,J,S,K,F,j,D];rcases alignedPay with O|O;linarith only[e5,e7,f0,e9,e6,e8,re,ut,erz,J,S,K,F,j,D,O];linarith only[e5,e7,f0,e9,e6,e8,h.limit,ut,ez,ezr,erz,J,S,K,F,O];rcases alignedPay with O|O;linarith only[e5,e7,f0,e9,e6,e8,re,ut,erz,J,S,K,F,j,D,O];linarith only[e5,e7,f0,e9,e6,e8,h.limit,ut,ez,ezr,erz,J,S,K,F,O];rcases h.ufO F U with ⟨D,alignedPay⟩|⟨⟨D,B⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with O|O;linarith only[e5,e7,g1,g2,f0,e9,e6,e8,ut,erz,J,S,K,F,D,O];linarith only[e5,e7,g1,f0,g0,e9,e6,e8,h.limit,ut,erz,J,S,K,F,O];rcases alignedPay with O|⟨O,b1⟩;linarith only[e5,e7,f0,e9,e6,e8,re,ut,ue,erz,J,S,K,F,B,O];linarith only[e5,e7,f0,e9,e6,e8,h.limit,re,ut,ez,erz,J,S,K,F,b1];linarith only[e5,e7,f0,e9,e6,e8,ut,ez,ezr,erz,J,S,K,F,j,D];rcases alignedPay with O|O;linarith only[e5,e7,f0,e9,e6,e8,re,ut,erz,J,S,K,F,j,D,O];linarith only[e5,e7,f0,e9,e6,e8,h.limit,ut,ez,ezr,erz,J,S,K,F,O];rcases alignedPay with O|O;linarith only[e5,e7,f0,e9,e6,e8,re,ut,erz,J,S,K,F,j,D,O];linarith only[e5,e7,f0,e9,e6,e8,h.limit,ut,ez,ezr,erz,J,S,K,F,O]
   ·linarith only[e5,e7,f0,e9,e6,g3,g4,h.pay.floor,re,yn,ya,ezr,erz,J,S,K,l]
  ·have mixZ:=uih (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K⟩
   ·rcases h.fix with I|⟨I,W,a3⟩;linarith only[e5,e7,f0,g0,e9,e6,e8,ut,rb,ez,erz,J,S,K,I];linarith only[e5,e7,f0,g0,e9,h.q.ha,e6,e8,h.pay.floor,ez,ezr,erz,J,S,K,a3]
  ·rcases h.fix with N|⟨N,K,l⟩
   ·have mixZ:=uiS (by decide) J mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨I,W⟩
    ·linarith only[e5,e7,f0,g0,e9,e6,e8,ut,rb,ez,erz,J,S,N,W]
   ·rcases h.cash67 with I|⟨I,W⟩
    ·linarith only[N,I]
    ·have mixZ:=uiS (by decide) J mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨F,U⟩
     ·linarith only[e5,e7,g1,f0,g0,e9,e6,e8,h.pay.floor,av,ezr,erz,J,S,W,U]
  ·have mixZ:=ums (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;linarith only[e5,e7,h.q.he.2,g2,e6,e8,g3,g4,uk,ez,kz,kwz,J,S,l];linarith only[e5,e7,h.q.he.2,g2,e6,g3,g4,uk,ez,kz,kwz,J,S,K,l];obtain I|I:=h.byR74 7;linarith only[f0,ez,kwz,N,I];linarith only[e5,e7,g2,e6,e8,g3,ut,uv,uk,ez,kz,S,N,K,I]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.bi
  have e7:=h.cz
  have e8:=h.q.hL
  have e9:=h.so
  have f0:=h.pay.pos
  have g0:=h.q.hi
  have g1:=h.pay.pole.1
  have g2:=h.q.hv.2
  have g3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,S⟩|⟨J,S⟩|⟨J,S,b8⟩|⟨J,S,b8⟩|⟨J,S⟩;rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;rcases hf with I|I;linarith only[e8,e5,g0,g2,h.q.hK,e6,e9,e7,f0,g1,uv,cm,hg,S,K,I];linarith only[e8,e5,g0,g3,h.q.ha,e6,e9,e7,f0,g1,av,cm,hg,J,S,K,I];rcases hf with I|I;linarith only[e8,e5,e6,e9,e7,f0,um,ut,uv,cm,hg,ie,J,S,l,I];linarith only[e8,e5,g0,g3,h.q.ha,e6,e9,e7,f0,g1,av,cm,hg,J,S,l,I];linarith only[J,N];linarith only[J,N];rcases h.far1 hg more J with N|N;rcases ucN mix hp with ⟨I,W⟩|⟨I,W,a3⟩|⟨I,W,a3⟩|⟨I,W⟩;linarith only[J,I];rcases hf with F|F;linarith only[e8,e5,e6,e9,e7,f0,um,ut,uv,cm,hg,ie,J,S,a3,F];linarith only[e8,e5,g0,g3,h.q.ha,e6,e9,e7,f0,g1,av,cm,hg,J,S,a3,F];linarith only[J,I];linarith only[J,I];rcases hf with I|I;rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩;linarith only[N,F];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e8,e5,g2,e6,e9,e7,f0,um,ut,uv,J,S,N,I,U,a2];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e8,e5,g2,e6,e9,e7,f0,um,ut,uv,J,S,I,F,U,a2];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e8,e5,e6,e9,e7,f0,um,ut,uv,ie,J,S,I,F,U,a2];linarith only[J,D];linarith only[J,D];rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩;linarith only[N,F];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e8,e5,g0,g3,h.q.ha,e6,e9,e7,f0,g1,av,J,S,N,I,U,a2];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e8,e5,g0,g3,h.q.ha,e6,e9,e7,f0,g1,av,J,S,I,F,U,a2];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e8,e5,g0,g3,h.q.ha,e6,e9,e7,f0,g1,av,J,S,I,F,U,a2];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;linarith only[J,N];linarith only[J,K];linarith only[e5,g0,g2,e6,e9,e7,f0,g1,uv,cm,gr,her,b8,N,K,l];linarith only[e8,e5,g0,g2,e6,e7,g1,h.pay.floor,uv,av,cm,gr,her,hw,b8,N,K];rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;linarith only[J,N];linarith only[J,K];linarith only[J,N];linarith only[e8,e5,g0,g2,e6,e7,g1,h.pay.floor,uv,av,cm,gr,her,hw,J,b8,K];rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;linarith only[J,N];linarith only[J,K];linarith only[J,N];linarith only[e8,e5,g0,g2,e6,e7,g1,h.pay.floor,uv,av,cm,gr,her,hw,J,S,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.cz
  have e7:=h.bi
  have e8:=h.pay.pos
  have e9:=h.q.hc
  have f0:=h.so
  have g0:=h.pay.pole.1
  have g1:=h.q.hi
  have g2:=h.q.hv.1
  have g4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain V|V:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) V cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨o,a0⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U⟩:=mixCell
     linarith only[e9,e5,g1,g2,h.q.ha,e7,f0,e6,e8,g0,av,hg,hs,hL,a0,N,F,U]
    ·have I:=N
     obtain ⟨F,U⟩:=mixCell
     linarith only[e9,e5,e7,f0,e6,e8,um,ut,uv,hg,ie,hk,hL,a0,N,F,U]
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     linarith only[e9,e5,g1,g2,h.q.ha,e7,f0,e6,e8,g0,av,hg,hs,a0,b4,N,F,j]
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     linarith only[e9,e5,e7,f0,e6,e8,um,ut,uv,hg,ie,hk,a0,b4,N,F,j]
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     linarith only[e9,e5,g1,g2,h.q.ha,e7,f0,e6,e8,g0,av,hg,hs,a0,b4,N,F,j]
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     rcases h.cash67 with D|⟨D,B⟩
     ·obtain O|O:=h.byR74 7;linarith only[e9,e5,g4,e7,f0,e6,e8,ut,hg,hk,a0,b4,N,F,j,D,O];linarith only[e9,e5,g1,e7,f0,e6,e8,g0,un,uv,hs,V,a0,b4,j,O]
     ·obtain O|O:=step53 T 2
      ·obtain Q|Q:=step53 w 10;linarith only[e9,e5,e7,f0,e6,uv,av,hg,ie,hk,a0,b4,N,F,j,B,O,Q];linarith only[e9,e5,g2,f0,e6,e8,um,hg,ie,hk,a0,b4,N,F,j,D,Q]
      ·obtain Q|Q:=step53 w 10
       ·rcases h.vCases with s|⟨s,c3,d8,d9,d2,e0⟩
        ·linarith only[e9,e5,g4,e7,e6,e8,um,av,hg,hk,a0,b4,N,F,j,B,Q,s]
        ·have vr:=hv s
         linarith only[O,d2]
       ·linarith only[e9,e5,g2,f0,e6,e8,um,ie,hk,hs,V,a0,b4,j,O,Q]
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1⟩:=mixCell
     linarith only[e9,e5,g1,e7,f0,e6,e8,g0,un,av,ue,hs,rv,lmu,V,a5,N,a1]
    ·have I:=N
     obtain ⟨F,U,a1⟩:=mixCell
     rcases h.vCases with D|⟨D,B,a2,a6,c4,c0⟩
     ·obtain O|O:=step53 w 0;linarith only[e9,e7,e6,e8,g0,h.oddLimit,re,un,ue,yn,hk,V,o,a5,a1,D,O];rcases h.uCases with Q|⟨Q,b3,b9,c1,d1⟩;obtain s|s:=step53 i 0;rcases uca nuq with a7|⟨a7,c9⟩;linarith only[e9,e5,e7,f0,e6,e8,g0,hs,V,o,a5,N,a1,D,Q,s,a7];obtain b2|b2:=step53 k 0;linarith only[g2,h.b0,f0,O,s,b2];linarith only[e9,e5,g1,e7,e6,e8,g0,hk,V,o,a5,a1,D,O,Q,b2];linarith only[e9,e5,e7,f0,e6,e8,g0,re,hk,V,o,a5,a1,D,Q,s];rcases h.cash67 with s|⟨s,c3⟩;linarith only[b3,s];obtain a7|a7:=step53 T 7;obtain b2|b2:=h.byT74 1;linarith only[e9,e5,g4,e7,e6,uk,ue,hk,V,o,a5,a1,D,Q,b9,c3,b2];linarith only[Q,a7,b2];obtain b2|b2:=h.byT74 1;linarith only[um,a7,b2];linarith only[e9,e5,g4,e7,e6,e8,uk,ue,hk,V,o,a5,a1,D,Q,b2]
     ·have vr:=hv D
      rcases uca nuq with O|⟨O,b1⟩;linarith only[e9,e5,g4,e7,f0,e6,e8,g0,hs,V,o,a5,N,a1,D,c0,O];obtain Q|Q:=h.byR74 0;linarith only[e5,vr,Q];linarith only[e9,e5,g1,e7,f0,e6,e8,g0,hs,V,o,a5,a1,D,c0,Q]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain N|N:=nu2;rcases nu with I|I;linarith only[e5,g1,g2,h.q.ha,e7,f0,e6,e8,g0,av,cm,hs,hL,lmu2,V,y2,y,N,I];linarith only[e5,g1,g2,h.q.ha,e7,f0,e6,e8,g0,av,cm,hs,lmu2,lmu,V,y2,y,N,I];rcases nu with I|I;linarith only[e5,g1,e7,f0,e6,e8,g0,un,av,ue,cm,hs,rv,lmu,V,y2,y,N,I];linarith only[e5,e7,f0,e6,e8,ut,uv,ue,cm,hk,hs,rv,lmu2,V,y2,y,N,I]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.cz
  have e6:=h.q.he.2
  have e7:=h.bi
  have e8:=h.q.hL
  have e9:=h.q.hi
  have f0:=h.pay.pos
  have g0:=h.q.hv.2
  have g1:=h.q.hc
  have g2:=h.q.hv.1
  have g3:=h.q.ha
  have g4:=h.so
  have g5:=h.pay.pole.1
  have g6:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,a4⟩|⟨V,a4⟩|⟨V,a4⟩
  ·have oneAll:=unV (by decide) (one V) (mainY V) (mainY V)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at oneAll
   rcases oneAll with ⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,_⟩,mixCell,jetCell⟩|⟨⟨o,a0⟩,mixCell,jetCell⟩
   ·linarith only[g2,g0,g3,g6,g4,hg,hw,high.eq,o]
   ·linarith only[g2,g0,g3,g6,g4,hg,hw,high.eq,o]
   ·obtain ⟨N,K,l⟩:=mixCell
    linarith only[g1,e6,g2,g6,g4,e5,f0,ut,av,hg,la,hw,high.eq,o,a0,a5,l]
   ·obtain ⟨N,K⟩:=mixCell
    rcases h.uCases with I|⟨I,W,a3,a8,b5⟩;obtain F|F:=h.byR74 13;linarith only[e6,g2,g0,g3,g6,g4,hg,high.eq,o,F];obtain D|D:=step53 i 0;linarith only[g1,e8,e6,g2,g3,g6,e5,f0,g5,hg,la,high.eq,o,a0,K,I,D];linarith only[g1,e8,e6,g0,e7,g4,e5,f0,g5,V,o,a0,K,I,F,D];linarith only[g1,e8,e6,e9,g2,e7,g4,e5,f0,um,hg,high.eq,o,a0,K,W,a3]
   ·obtain ⟨N,K,l,a9⟩:=mixCell
    linarith only[g1,e6,e9,g2,g6,g4,e5,f0,ut,av,hg,la,high.eq,o,a0,b4,a9]
   ·obtain ⟨N,K,l⟩:=mixCell
    rcases h.uCases with I|⟨I,W,a3,a8,b5⟩;obtain F|F:=h.byR74 10;linarith only[e6,g2,g0,g3,g6,g4,hg,high.eq,o,F];linarith only[g1,e8,e6,e9,g6,g4,e5,f0,g5,hg,la,high.eq,o,a5,l,I,F];linarith only[g1,e8,e6,e9,g2,e7,g4,e5,f0,um,hg,high.eq,o,a5,l,W,a3]
   ·obtain ⟨N,K,l,_⟩:=mixCell
    rcases h.vCases with I|⟨I,W,a3,a8,b5,c8⟩;rcases h.ubv high with ⟨F,U⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j,c2⟩|⟨F,U,a1,j,c2⟩;rcases h.cash67 with D|⟨D,B⟩;linarith only[F,D];linarith only[g1,e6,g3,e7,e5,f0,h.pay.floor,av,lm,high.eq,V,o,a0,a5,l,I,B];obtain D|D:=step53 p 53;linarith only[g1,e6,g2,g0,e7,e5,ut,high.eq,V,o,a0,a5,l,F,U,j,D];linarith only[g1,e6,g3,e7,e5,ut,high.eq,high.w2,V,o,a0,a5,l,I,F,a1,D];linarith only[g1,e6,g3,e7,e5,ut,lm,high.eq,V,o,a0,a5,l,I,F,U,j];linarith only[g1,g0,e7,e5,ut,ie,lm,high.eq,V,o,a0,a5,l,I,F,U,j];linarith only[g1,g0,e7,e5,ut,ie,lm,high.eq,V,o,a0,a5,l,I,F,U,j];linarith only[g1,e6,e9,e7,e5,g5,h.pay.floor,high.eq,high.w2,V,o,a0,a5,l,I,W,c8]
   ·rcases se V o with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨N,K⟩:=mixCell
     rcases h.ubv high with ⟨I,W⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8,b5⟩|⟨I,W,a3,a8,b5⟩;rcases h.cash67 with F|⟨F,U⟩;linarith only[I,F];linarith only[g1,e8,e6,e7,e5,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,V,o,y7,K,U];linarith only[g1,e8,e6,g2,g0,e7,e5,ut,high.eq,high.w2,V,o,y7,K,I,a3,a8];linarith only[g1,e8,e6,g0,e7,e5,ut,lm,high.eq,high.w2,high.w5,V,o,y7,K,I,a8];linarith only[g1,e8,g0,e7,e5,ut,ie,lm,high.eq,V,o,y7,K,I,W,a3,a8];linarith only[g1,e8,e6,e7,e5,ut,ie,lm,high.eq,V,o,y7,K,I,W,a3,a8]
    ·rcases h.ubv high with ⟨N,K⟩|⟨N,K,l,a9⟩|⟨N,K,l,a9⟩|⟨N,K,l,a9,b6⟩|⟨N,K,l,a9,b6⟩
     ·rcases h.cash67 with I|⟨I,W⟩
      ·linarith only[N,I]
      ·obtain ⟨F,U⟩:=mixCell
       linarith only[g1,e8,e6,e7,e5,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,V,a0,ge8,W,U]
     ·obtain ⟨I,W⟩:=mixCell
      linarith only[g1,e8,e6,g2,g0,e7,e5,ut,high.eq,high.w2,V,a0,ge8,N,l,a9,W]
     ·obtain ⟨I,W⟩:=mixCell
      linarith only[g1,e8,e6,e7,e5,ut,ie,lm,high.eq,high.w2,high.w5,V,a0,ge8,N,a9,W]
     ·obtain ⟨I,W⟩:=mixCell
      linarith only[g1,e8,g0,e7,e5,ut,ie,lm,high.eq,V,a0,ge8,N,K,l,a9,W]
     ·obtain ⟨I,W⟩:=mixCell
      linarith only[g1,e8,g0,e7,e5,ut,ie,lm,high.eq,V,a0,ge8,N,K,l,a9,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with N|⟨N,K,l,a9,b6,c5⟩
   ·rcases h.uCases with I|⟨I,W,a3,a8,b5⟩
    ·rcases hb2 V with F|⟨F,U⟩|F;linarith only[e8,e6,g2,g3,g6,g4,e5,f0,g5,la,high.eq,V,a4,y,y2,I,F];linarith only[e6,g2,g3,g6,g4,e5,f0,g5,la,high.eq,V,a4,y,y2,I,F,U];rcases h.ubv high with ⟨D,B⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6,c4⟩|⟨D,B,a2,a6,c4⟩;rcases h.cash67 with O|⟨O,b1⟩;linarith only[D,O];obtain Q|Q:=step53 k 45;obtain s|s:=step53 r 42;linarith only[g2,g0,g3,ie,lm,V,s];obtain a7|a7:=step53 T 23;obtain b2|b2:=step53 b 0;linarith only[e8,e6,e5,lm,high.eq,V,a4,y,y2,N,I,F,b1,Q,s,a7,b2];linarith only[e8,e6,e7,e5,f0,lm,high.eq,V,a4,y,y2,N,I,F,b1,s,b2];obtain b2|b2:=step53 b 0;linarith only[e8,e6,e5,f0,lm,high.eq,V,a4,y,y2,N,I,F,Q,s,a7,b2];linarith only[e8,e6,e7,e5,f0,lm,high.eq,V,a4,y,y2,N,I,F,s,a7,b2];obtain s|s:=step53 T 28;obtain a7|a7:=step53 p 1;obtain b2|b2:=step53 w 85;linarith only[e8,e9,g3,e7,e5,un,high.eq,V,a4,y,y2,N,F,b1,s,a7,b2];linarith only[e8,e6,e9,e7,e5,f0,lm,high.eq,V,a4,y,y2,N,I,b1,Q,b2];obtain b2|b2:=step53 r 42;linarith only[g2,g0,g3,ie,lm,V,b2];obtain b7|b7:=step53 T 27;obtain c6|c6:=step53 w 85;linarith only[e8,e6,e9,g3,e7,e5,V,a4,y,y2,N,I,b1,Q,b2,b7,c6];linarith only[e8,e6,e9,e7,e5,lm,high.eq,V,a4,y,y2,N,I,b1,Q,a7,c6];obtain c6|c6:=step53 w 85;linarith only[e8,e6,e9,g3,e7,e5,V,a4,y,y2,N,I,b1,Q,s,b2,c6];linarith only[e8,e6,e9,e7,e5,lm,high.eq,V,a4,y,y2,N,I,Q,a7,b7,c6];obtain a7|a7:=h.byT74 7;linarith only[I,s,a7];obtain b2|b2:=step53 r 42;linarith only[g2,g0,g3,ie,lm,V,b2];linarith only[e8,e6,e9,e7,e5,f0,lm,high.eq,V,a4,y,y2,N,I,Q,a7,b2];obtain O|O:=h.byR74 20;linarith only[e6,g2,g0,g3,lm,V,O];obtain Q|Q:=step53 a 0;obtain s|s:=step53 k 45;obtain a7|a7:=step53 r 42;linarith only[g3,high.eq,V,B,O,a7];linarith only[high.eq,V,F,Q,s,a7];linarith only[e8,e6,e9,g3,e7,e5,g5,high.eq,V,a4,y,y2,N,I,a2,a6,s];linarith only[e8,g0,e7,e5,f0,g5,high.eq,V,a4,y,y2,N,I,F,B,a2,Q];obtain O|O:=step53 b 0;obtain Q|Q:=step53 k 45;linarith only[e6,lm,high.eq,V,N,F,B,Q];obtain s|s:=step53 p 32;obtain a7|a7:=step53 w 85;linarith only[e6,high.eq,V,N,F,a2,a6,Q,s,a7];linarith only[e8,e6,e9,e5,g5,lm,high.eq,V,a4,y,y2,N,I,a6,O,Q,a7];obtain a7|a7:=step53 r 42;linarith only[e6,g3,lm,high.eq,high.w2,V,B,a7];obtain b2|b2:=step53 w 85;linarith only[e8,e6,e9,e5,g5,high.eq,V,a4,y,y2,N,I,a6,O,Q,a7,b2];linarith only[e8,e6,e9,e5,g5,lm,high.eq,V,a4,y,y2,N,I,O,Q,s,b2];linarith only[e6,e7,N,B,O];linarith only[e8,g0,e7,e5,g5,ie,lm,high.eq,V,a4,y,y2,N,I,F,B,a6];linarith only[e8,g0,e7,e5,g5,ie,lm,high.eq,V,a4,y,y2,N,I,F,B,a6]
    ·rcases hb2 V with F|⟨F,U⟩|F;linarith only[e8,e6,e9,g2,e7,g4,e5,f0,um,high.eq,V,a4,y,y2,W,a3,F];linarith only[e6,e9,g2,e7,g4,e5,f0,um,high.eq,V,a4,y,y2,W,a3,F,U];rcases h.fix with D|⟨D,B,a2⟩;linarith only[W,D];rcases h.cash67 with O|⟨O,b1⟩;linarith only[W,O];obtain Q|Q:=h.byT74 5;obtain s|s:=h.byR74 21;linarith only[e6,g2,g0,lm,V,a3,s];linarith only[e8,e9,e7,e5,f0,um,high.eq,high.w5,V,a4,y,y2,N,F,b1,Q,s];obtain s|s:=h.byR74 21;linarith only[e6,g2,g0,lm,V,a3,s];linarith only[e8,e6,e9,e7,e5,f0,um,high.w5,V,a4,y,y2,N,F,Q,s]
   ·rcases hb2 V with I|⟨I,W⟩|I;linarith only[e8,e6,e9,e7,g4,e5,f0,g5,high.eq,V,a4,y,y2,N,K,c5,I];linarith only[e6,e9,e7,g4,e5,f0,g5,high.eq,V,a4,y,y2,N,K,c5,I,W];linarith only[e8,e6,e9,e7,e5,g5,h.pay.floor,high.eq,high.w2,V,a4,y,y2,N,K,c5,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 V with N|⟨N,K,l⟩|N;linarith only[e8,e6,e9,g2,g6,g4,e5,f0,ut,av,la,high.eq,V,a4,y,y2,N];linarith only[e6,e9,g6,g4,e5,f0,ut,av,lm,la,high.eq,V,a4,y,y2,N,K];linarith only[e8,e6,g0,e7,e5,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,V,a4,y,y2,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[e8,e6,e9,e7,g4,e5,f0,ut,av,lm,la,high.eq,high.w2,V,a4,y,y2]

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
theorem uChH:MixRules62 .psi 32 ⟨30438450427,30438450427,-32104143378,7166552869,19053318788,-26219871258,-5273189846,0,1453037005,40000000120,689006442,990446953,-10741994980,10,1165195095,0,0⟩ 1013535800:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hc
  have e6:=h.q.hL
  have e7:=h.cz
  have e8:=h.q.hr
  have e9:=h.q.hv.1
  have f0:=h.q.he.1
  have g0:=h.q.hv.2
  have g1:=h.pay.pole.1
  have g2:=h.q.hi
  have g3:=h.pay.pos
  have g4:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,S,b8,c7⟩|⟨J,S⟩|⟨J,S⟩|⟨J,S⟩|⟨J,S⟩
  ·have mixZ:=uo5 (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K,l,a9⟩|⟨N,K,l,a9,b6⟩;linarith only[e5,g2,h.q.hs,e7,g3,g1,un,ue,ezr,erz,J,S,a9];linarith only[e5,g2,h.q.hs,g3,g1,un,ue,ezr,erz,J,S,a9,b6]
  ·have mixZ:=ukU (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K⟩|⟨N,K,l⟩
   ·rcases h.noGPay with I|⟨I,W⟩|I
    ·rcases h.ucJ with ⟨F,U⟩|⟨F,U⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩
     ·rcases h.cash67 with D|⟨D,B⟩;linarith only[F,D];linarith only[e5,e6,f0,e9,e8,h.q.ha,e7,g3,ezr,erz,J,K,I,B]
     ·linarith only[e5,e6,e9,g0,e7,h.limit,g3,ut,ez,J,K,I,F,U]
     ·rcases h.ucM with D|D|D|D|⟨D,B⟩|D|D|D;linarith only[F,D];linarith only[U,D];linarith only[e5,e6,f0,e9,g0,e8,e7,ut,erz,J,K,F,j,D];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,D];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,B];linarith only[e5,e6,f0,e9,g0,e8,e7,ut,erz,J,K,F,a1,D];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,D];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,D]
     ·rcases h.zero66 with D|D|D|D;linarith only[F,D];linarith only[U,D];rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;linarith only[e5,e6,e8,e7,g1,un,ezr,erz,J,K,I,j,D,Q];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,Q];rcases alignedPay with Q|⟨Q,b3⟩;linarith only[e5,e6,e8,e7,g1,un,ezr,erz,J,K,I,j,D,Q];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,b3];linarith only[e5,e6,f0,e9,g0,e8,e7,ut,erz,J,K,F,j,O];rcases alignedPay with Q|Q;linarith only[e5,e6,e8,e7,g1,un,ezr,erz,J,K,I,j,D,Q];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,Q];rcases alignedPay with Q|Q;linarith only[e5,e6,e8,e7,g1,un,ezr,erz,J,K,I,j,D,Q];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,Q];linarith only[e5,e6,g0,e7,ut,ez,erz,J,K,I,F,a1,j,D]
     ·linarith only[e5,e6,f0,e9,e8,e7,ut,ez,erz,J,K,F,a1,j]
     ·rcases h.ufO F U with ⟨D,alignedPay⟩|⟨⟨D,B⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with O|O;linarith only[e5,e6,e8,e7,g1,re,un,ezr,J,K,I,j,D,O];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,O];rcases alignedPay with O|⟨O,b1⟩;linarith only[e5,e6,e8,e7,g1,re,un,ezr,J,K,I,j,D,O];linarith only[e5,e6,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,O,b1];linarith only[e5,e6,e9,g0,e8,e7,ut,erz,hz.hw,J,K,F,j,D];rcases alignedPay with O|O;linarith only[e5,e6,e8,e7,g1,re,un,ezr,J,K,I,j,D,O];linarith only[e5,e6,e9,g0,e8,e7,h.limit,ut,erz,hz.hw,J,K,F,O];rcases alignedPay with O|O;linarith only[e5,e6,e8,e7,g1,re,un,ezr,J,K,I,j,D,O];linarith only[e5,e6,e9,g0,e8,e7,h.limit,ut,erz,hz.hw,J,K,F,O]
     ·rcases h.zero66 with D|D|D|D
      ·linarith only[F,D]
      ·linarith only[U,D]
      ·rcases h.vCases with O|⟨O,b1,d0,d3,d4,e1⟩
       ·rcases h.ufO F U with ⟨Q,alignedPay⟩|⟨⟨Q,b3⟩,alignedPay⟩|⟨Q,alignedPay⟩|⟨Q,alignedPay⟩|⟨Q,alignedPay⟩;rcases alignedPay with s|s;linarith only[e5,e6,e8,e7,ut,erz,J,K,I,F,j,D,O,s];linarith only[e5,e6,f0,e9,e8,e7,h.limit,ut,ez,erz,J,K,F,s];rcases alignedPay with s|⟨s,c3⟩;linarith only[e5,e6,e8,e7,ut,erz,J,K,I,F,j,D,O,s];linarith only[e5,e6,f0,e9,e8,e7,h.limit,ut,ez,erz,J,K,F,c3];linarith only[e5,e6,f0,e9,e8,e7,ut,ez,erz,J,K,F,j,Q];rcases alignedPay with s|s;linarith only[e5,e6,e8,e7,ut,erz,J,K,I,F,j,D,O,s];linarith only[e5,e6,f0,e9,e8,e7,h.limit,ut,ez,erz,J,K,F,s];rcases alignedPay with s|s;linarith only[e5,e6,e8,e7,ut,erz,J,K,I,F,j,D,O,s];linarith only[e5,e6,f0,e9,e8,e7,h.limit,ut,ez,erz,J,K,F,s]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
        linarith only[f0,g0,J,I,a1,O,vr,vw]
      ·linarith only[e5,e6,g0,e7,ut,ez,erz,J,K,I,F,a1,j,D]
    ·rcases h.cash67 with F|⟨F,U⟩;linarith only[I,F];linarith only[e5,e6,f0,e9,e8,h.q.ha,e7,g3,h.pay.floor,ezr,erz,J,K,U]
    ·rcases h.ucJ with ⟨F,U⟩|⟨F,U⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩;rcases h.cash67 with D|⟨D,B⟩;linarith only[F,D];linarith only[e5,e6,f0,e9,e7,av,ez,ezr,erz,az,J,K,I,B];linarith only[e5,e6,g2,e7,h.limit,g1,un,uv,ez,ezr,J,K,I,U];rcases h.ucM with D|D|D|D|⟨D,B⟩|D|D|D;linarith only[F,D];linarith only[U,D];linarith only[e5,e6,f0,e9,g0,e8,e7,ut,erz,J,K,F,j,D];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,D];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,B];linarith only[e5,e6,f0,e9,g0,e8,e7,ut,erz,J,K,F,a1,D];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,D];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,D];rcases h.zero66 with D|D|D|D;linarith only[F,D];linarith only[U,D];rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;linarith only[e5,e6,f0,e8,e7,ut,erz,hz.hw,J,K,F,j,O,Q];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,Q];rcases alignedPay with Q|⟨Q,b3⟩;linarith only[e5,e6,e8,e7,ut,ezr,erz,J,K,F,j,D,b1,Q];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,b3];linarith only[e5,e6,f0,e9,g0,e8,e7,ut,erz,J,K,F,j,O];rcases alignedPay with Q|Q;linarith only[e5,e6,e8,e7,ut,ezr,erz,J,K,F,j,D,O,Q];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,Q];rcases alignedPay with Q|Q;linarith only[e5,e6,e8,e7,ut,ezr,erz,J,K,F,j,D,O,Q];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,Q];linarith only[e5,e6,g4,g2,e9,e7,g1,un,ezr,erz,J,K,j,D];linarith only[e5,e6,f0,e9,e8,e7,ut,ez,erz,J,K,F,a1,j];rcases h.ufO F U with ⟨D,alignedPay⟩|⟨⟨D,B⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with O|O;linarith only[e5,e6,f0,e9,e8,e7,ut,erz,J,K,F,j,D,O];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,O];rcases alignedPay with O|⟨O,b1⟩;linarith only[e5,e6,f0,e8,e7,ut,ezr,erz,J,K,F,D,B,O];linarith only[e5,e6,f0,e8,e7,h.limit,ut,ez,erz,J,K,F,O,b1];linarith only[e5,e6,e9,g0,e8,e7,ut,erz,hz.hw,J,K,F,j,D];rcases alignedPay with O|O;linarith only[e5,e6,e8,e7,re,ut,ezr,erz,J,K,F,j,D,O];linarith only[e5,e6,e9,g0,e8,e7,h.limit,ut,erz,hz.hw,J,K,F,O];rcases alignedPay with O|O;linarith only[e5,e6,e8,e7,re,ut,ezr,erz,J,K,F,j,D,O];linarith only[e5,e6,e9,g0,e8,e7,h.limit,ut,erz,hz.hw,J,K,F,O];rcases h.ufO F U with ⟨D,alignedPay⟩|⟨⟨D,B⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with O|O;linarith only[e5,e6,f0,e9,e8,e7,ut,erz,J,K,F,j,D,O];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,O];rcases alignedPay with O|⟨O,b1⟩;linarith only[e5,e6,e8,e7,re,ut,ezr,erz,J,K,F,j,B,O];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,b1];linarith only[e5,e6,e9,g0,e8,e7,ut,erz,hz.hw,J,K,F,j,D];rcases alignedPay with O|O;linarith only[e5,e6,e8,e7,re,ut,ezr,erz,J,K,F,j,D,O];linarith only[e5,e6,e9,g0,e8,e7,h.limit,ut,erz,hz.hw,J,K,F,O];rcases alignedPay with O|O;linarith only[e5,e6,e8,e7,re,ut,ezr,erz,J,K,F,j,D,O];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,F,O]
   ·linarith only[e5,e6,e9,e8,h.q.ha,g3,g1,h.pay.floor,re,ezr,erz,J,K,l]
  ·have mixZ:=uih (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K⟩
   ·rcases h.fix with I|⟨I,W,a3⟩;rcases h.noGPay with F|⟨F,U⟩|F;linarith only[e5,e6,f0,e9,g0,e7,g3,ut,erz,az,J,K,I,F];linarith only[I,F];rcases h.ucJ with ⟨D,B⟩|⟨D,B⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6⟩;linarith only[I,D];linarith only[e5,e6,g2,e7,h.limit,g1,un,uv,ez,ezr,J,K,F,B];linarith only[e5,e6,f0,e9,g0,e8,e7,h.limit,ut,erz,J,K,I,a6];linarith only[e5,e6,g4,g2,e9,e7,h.limit,g1,un,ezr,erz,J,K,a6];linarith only[e5,e6,e9,g0,e8,e7,ut,ez,erz,J,K,I,a2,a6];linarith only[e5,e6,g2,e7,h.limit,g1,un,ez,ezr,erz,J,K,F,a6];linarith only[e5,e6,g2,e7,h.limit,g1,un,uv,ez,ezr,J,K,F,a6];rcases h.cash67 with F|⟨F,U⟩;linarith only[I,F];linarith only[e5,e6,f0,e9,g0,e8,e7,h.pay.floor,av,ezr,erz,J,K,U]
  ·rcases h.fix with N|⟨N,K,l⟩
   ·have mixZ:=uiS (by decide) J mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨I,W⟩
    ·linarith only[e5,e6,e9,g0,e7,re,ut,rb,erz,hz.hw,J,N,W]
   ·rcases h.cash67 with I|⟨I,W⟩
    ·linarith only[N,I]
    ·have mixZ:=uiS (by decide) J mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨F,U⟩
     ·linarith only[e5,e6,e9,h.q.ha,e7,h.pay.floor,un,ez,ezr,erz,hz.hw,J,W,U]
  ·have mixZ:=ums (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩
   ·linarith only[e5,e6,g2,e7,g3,ut,uv,uk,ez,kz,kwz,J,l]
   ·linarith only[e5,e6,g2,g3,ut,uv,uk,ez,kz,kwz,J,K,l]
   ·rcases h.vCases with I|⟨I,W,a3,a8,b5,c8⟩
    ·obtain F|F:=h.byR74 7;linarith only[e9,ez,kwz,N,F];rcases h.uCases with D|⟨D,B,a2,a6,c4⟩;obtain O|O:=ubV hb0 (by decide) (-3);linarith only[e5,e6,g4,g2,h.b0,h.so,e7,g3,g1,kwz,K,I,D,O];rcases h.ucJ with ⟨Q,b3⟩|⟨Q,b3⟩|⟨Q,b3,b9,c1⟩|⟨Q,b3,b9,c1⟩|⟨Q,b3,b9,c1⟩|⟨Q,b3,b9,c1⟩|⟨Q,b3,b9,c1⟩;linarith only[e5,e6,g4,g2,h.b0,h.so,e7,g3,K,I,F,D,O,Q];obtain s|s:=ubS (ubj a) (by decide) 0;linarith only[e5,e6,g2,h.b0,h.so,e7,g3,g1,ay,K,I,F,D,O,b3,s];obtain a7|a7:=step53 w 0;linarith only[e5,e6,g2,h.q.hK,e7,g3,g1,K,I,F,D,O,a7];linarith only[e5,e6,g4,e9,h.b0,h.so,e7,g3,g1,ez,N,K,D,a7];linarith only[e5,e6,g4,g2,h.b0,h.so,e7,g3,g1,N,K,I,D,b3,b9];linarith only[e5,e6,g4,g2,h.b0,h.so,e7,g1,N,K,I,D,b3,b9,c1];linarith only[e5,e6,g4,g2,h.b0,h.so,e7,g3,g1,N,K,I,D,b3,b9];linarith only[e5,e6,g4,h.b0,h.so,e7,g1,ez,N,K,I,D,b3,b9,c1];linarith only[e5,e6,g4,e9,h.b0,h.so,e7,g1,ez,N,K,D,b3,b9,c1];rcases h.fix with O|⟨O,b1,d0⟩;linarith only[B,O];rcases h.cash67 with Q|⟨Q,b3⟩;linarith only[B,Q];linarith only[e5,e6,g4,g2,e7,g3,uk,N,K,I,F,D,a2,b3]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
     linarith only[e5,e6,g2,e7,g3,g1,kz,kwz,N,K,I,c8,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hi
  have e6:=h.cz
  have e7:=h.q.hL
  have e8:=h.b0
  have e9:=h.pay.pos
  have f0:=h.so
  have g0:=h.q.he.1
  have g1:=h.q.hv.1
  have g3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,S⟩|⟨J,S⟩|⟨J,S,b8⟩|⟨J,S,b8⟩|⟨J,S⟩;rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;rcases hf with I|I;linarith only[e7,e5,h.q.hv.2,e8,f0,e6,e9,ut,uv,uk,cm,hg,ie,K,I];linarith only[e7,g0,e5,g1,h.q.ha,e8,f0,e6,e9,g3,av,cm,hg,J,K,I];rcases hf with I|I;linarith only[e7,e5,e8,f0,e6,e9,um,ut,uv,cm,hg,ie,J,l,I];linarith only[e7,g0,e5,g1,h.q.ha,e8,f0,e6,e9,g3,av,cm,hg,J,l,I];linarith only[J,N];linarith only[J,N];rcases h.far1 hg more J with N|N;rcases ucN mix hp with ⟨I,W⟩|⟨I,W,a3⟩|⟨I,W,a3⟩|⟨I,W⟩;linarith only[J,I];rcases hf with F|F;linarith only[e7,e5,e8,f0,e6,e9,um,ut,uv,cm,hg,ie,J,a3,F];linarith only[e7,g0,e5,g1,h.q.ha,e8,f0,e6,e9,g3,av,cm,hg,J,a3,F];linarith only[J,I];linarith only[J,I];rcases hf with I|I;rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩;linarith only[N,F];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e7,e5,e8,f0,e6,e9,um,ut,uv,ie,J,N,I,U,a2];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e7,e5,e8,f0,e6,e9,um,ut,uv,ie,J,I,F,U,a2];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e7,e5,e8,f0,e6,e9,um,ut,uv,ie,J,I,F,U,a2];linarith only[J,D];linarith only[J,D];rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩;linarith only[N,F];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e7,g0,e5,g1,h.q.ha,e8,f0,e6,e9,g3,av,J,N,I,U,a2];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e7,g0,e5,g1,h.q.ha,e8,f0,e6,e9,g3,av,J,I,F,U,a2];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;linarith only[J,D];linarith only[e7,g0,e5,g1,h.q.ha,e8,f0,e6,e9,g3,av,J,I,F,U,a2];linarith only[J,D];linarith only[J,D];rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;linarith only[J,N];linarith only[J,K];linarith only[e5,e8,e6,e9,um,ut,cm,hg,ie,ef,gr,her,J,K,l];linarith only[e7,h.q.he.2,e5,e6,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,N,K];rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;linarith only[J,N];linarith only[J,K];linarith only[J,N];linarith only[e7,h.q.he.2,e5,e6,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,J,K];rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;linarith only[J,N];linarith only[J,K];linarith only[J,N];linarith only[e7,h.q.he.2,e5,e6,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,J,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hi
  have e9:=h.pay.pos
  have f0:=h.q.hc
  have g0:=h.q.he.1
  have g1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain V|V:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) V cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨o,a0⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U⟩:=mixCell
     linarith only[f0,g0,e5,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,e9,g1,av,hg,hs,hL,N,F,U]
    ·have I:=N
     obtain ⟨F,U⟩:=mixCell
     linarith only[f0,e5,h.b0,h.so,h.cz,e9,um,ut,uv,hg,ie,hs,hL,N,F,U]
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     linarith only[f0,g0,e5,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,e9,g1,av,hg,hs,a0,N,F,j]
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     linarith only[f0,e5,h.b0,h.so,h.cz,e9,um,ut,uv,hg,ie,hs,a0,N,F,j]
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     linarith only[f0,g0,e5,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,e9,g1,av,hg,hs,a0,N,F,j]
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     linarith only[f0,e5,h.b0,h.so,h.cz,e9,um,ut,uv,hg,ie,hs,a0,N,F,j]
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1⟩:=mixCell
     linarith only[f0,g0,e5,h.b0,h.so,h.cz,e9,g1,un,av,ue,hs,rv,lmu,V,N,a1]
    ·have I:=N
     obtain ⟨F,U,a1⟩:=mixCell
     linarith only[f0,g0,e5,h.q.hr,h.b0,h.so,h.cz,e9,g1,ue,ie,hs,V,o,a1]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain N|N:=nu2;linarith only[g0,e5,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,e9,g1,av,cm,hs,hL,lmu2,V,y2,N];linarith only[g0,e5,h.b0,h.so,h.cz,e9,g1,ur,cm,ie,hs,rv,lmu2,V,y2,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.cz
  have e6:=h.q.hc
  have e7:=h.q.hv.1
  have e8:=h.q.hi
  have e9:=h.q.he.1
  have f0:=h.q.hL
  have g0:=h.b0
  have g1:=h.so
  have g2:=h.pay.pos
  have g3:=h.pay.pole.1
  have g4:=h.q.ha
  have g5:=h.q.he.2
  have g6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,a4⟩|⟨V,a4⟩|⟨V,a4⟩
  ·have oneAll:=unV (by decide) (one V) (mainY V) (mainY V)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at oneAll
   rcases oneAll with ⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,_⟩,mixCell,jetCell⟩|⟨⟨o,a0⟩,mixCell,jetCell⟩
   ·linarith only[e7,g6,g4,g0,g1,hg,hw,high.eq,o]
   ·linarith only[e7,g6,g4,g0,g1,hg,hw,high.eq,o]
   ·obtain ⟨N,K,l⟩:=mixCell
    linarith only[e6,e7,g0,g1,e5,g2,g3,un,av,hg,ie,hw,high.eq,o,a0,l]
   ·obtain ⟨N,K⟩:=mixCell
    obtain I|I:=h.byR74 14;obtain F|F:=step53 r 28;linarith only[e7,g6,g4,g0,g1,hg,high.eq,o,F];rcases h.uCases with D|⟨D,B,a2,a6,c4⟩;linarith only[e6,f0,g4,g0,e5,g2,g3,av,hg,la,high.eq,o,K,I,F,D];linarith only[g5,e7,g6,g0,g1,hg,high.eq,o,I,a2];rcases h.uCases with F|⟨F,U,a1,j,c2⟩;linarith only[e6,f0,e9,e8,g0,g1,e5,g2,g3,ie,V,o,K,I,F];obtain D|D:=step53 r 30;linarith only[e7,g0,g1,hg,ie,high.eq,o,I,a1,D];linarith only[e6,f0,e9,e8,g0,g1,e5,g2,uv,V,o,K,F,U,D]
   ·obtain ⟨N,K,l,a9⟩:=mixCell
    linarith only[e6,e9,e8,e7,g0,g1,e5,g2,g3,av,hg,la,high.eq,o,a0,a9]
   ·obtain ⟨N,K,l⟩:=mixCell
    obtain I|I:=step53 r 22;obtain F|F:=h.byR74 10;linarith only[g5,e7,g6,g4,g0,g1,hg,high.eq,o,F];linarith only[e7,g4,g0,g1,hg,ie,high.eq,o,I,F];rcases h.uCases with F|⟨F,U,a1,j,c2⟩;rcases h.vCases with D|⟨D,B,a2,a6,c4,c0⟩;obtain O|O:=h.byR74 11;linarith only[e6,f0,e8,g0,g1,e5,g2,g3,V,o,l,I,F,D,O];linarith only[e6,f0,e9,e8,g0,g1,e5,g2,g3,V,o,l,F,D,O];obtain O|O:=h.byR74 11;linarith only[g5,hg,high.eq,o,B,a6,O];linarith only[e6,f0,e8,e5,g3,h.pay.floor,ie,high.eq,V,o,l,F,D,B,O];obtain D|D:=step53 k 21;linarith only[e6,f0,e7,g0,g1,e5,g2,um,hg,ie,high.eq,o,l,U,a1,D];linarith only[e6,f0,e9,e8,e5,g2,uv,hg,high.eq,o,l,F,U,a1,D]
   ·obtain ⟨N,K,l,_⟩:=mixCell
    rcases h.ubv high with ⟨I,W⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8,b5⟩|⟨I,W,a3,a8,b5⟩;rcases h.cash67 with F|⟨F,U⟩;linarith only[I,F];obtain D|D:=h.byR74 10;linarith only[e6,g5,e7,g4,e5,g2,av,hg,lm,high.w2,o,a0,l,U,D];rcases h.uCases with O|⟨O,b1,d0,d3,d4⟩;obtain Q|Q:=h.byT74 10;obtain s|s:=step53 p 18;obtain a7|a7:=step53 a 1;linarith only[e9,e8,un,high.eq,V,o,U,D,Q,s,a7];obtain b2|b2:=ubS (ubj a) (by decide) 0;linarith only[ay,a7,b2];obtain b7|b7:=step53 k 26;linarith only[e7,un,ie,lm,high.eq,high.w5,V,o,U,Q,s,b7];linarith only[e6,e8,e5,ie,high.eq,high.w5,V,o,a0,l,U,O,Q,s,b7];obtain a7|a7:=step53 k 26;linarith only[e6,e7,e5,ie,high.eq,high.w5,V,o,a0,l,U,D,O,Q,a7];linarith only[e6,e8,e5,ie,high.eq,high.w2,V,o,a0,l,U,D,O,Q,a7];obtain s|s:=step53 k 26;linarith only[e6,e7,e5,g2,ie,high.eq,high.w5,V,o,a0,l,U,D,O,s];rcases h.vCases with a7|⟨a7,c9,e2,e3,d5,e4⟩;obtain b2|b2:=step53 T 46;obtain b7|b7:=h.byT74 11;linarith only[e6,e9,e8,e5,high.eq,V,o,a0,l,U,D,O,s,a7,b7];linarith only[un,b2,b7];obtain b7|b7:=h.byT74 11;linarith only[O,b2,b7];linarith only[e6,e9,e8,e5,h.pay.floor,high.eq,V,o,a0,l,D,O,s,a7,b7];linarith only[un,Q,d5];obtain Q|Q:=h.byR74 11;linarith only[e6,e5,g2,uv,ie,lm,high.eq,V,o,a0,l,U,O,d0,Q];linarith only[e6,e9,e5,h.pay.floor,uv,ie,high.eq,high.w5,V,o,a0,l,U,O,Q];obtain F|F:=h.byR74 10;obtain D|D:=step53 p 53;linarith only[g5,e7,g6,high.eq,V,o,W,a8,F,D];linarith only[e6,e7,g4,e5,ut,hg,lm,high.w2,o,a0,l,I,a3,F,D];rcases h.vCases with D|⟨D,B,a2,a6,c4,c0⟩;obtain O|O:=step53 p 79;linarith only[e6,e5,ut,ie,high.eq,V,o,a0,l,I,W,a8,F,D,O];linarith only[e6,e9,e8,e5,ut,high.eq,V,o,a0,l,I,W,F,D,O];linarith only[e6,e8,e5,g3,ie,high.eq,V,o,a0,l,a8,F,D,B,c0];rcases h.vCases with F|⟨F,U,a1,j,c2,d6⟩;linarith only[e6,e8,g4,e5,ut,lm,high.eq,V,o,a0,l,I,W,a8,F];linarith only[g5,e8,high.w2,a3,F,U];linarith only[e6,e9,e7,e5,ut,ie,lm,high.eq,V,o,a0,l,I,W,a8];linarith only[e6,e9,e7,e5,ut,ie,lm,high.eq,V,o,a0,l,I,W,a8]
   ·rcases se V o with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨N,K⟩:=mixCell
     rcases h.ubv high with ⟨I,W⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8,b5⟩|⟨I,W,a3,a8,b5⟩;rcases h.cash67 with F|⟨F,U⟩;linarith only[I,F];linarith only[e6,f0,e9,e8,e5,h.pay.floor,av,ie,lm,high.eq,high.w2,V,o,K,U];linarith only[e6,f0,e9,e8,e7,e5,ut,high.eq,high.w2,V,o,K,I,W,a8];linarith only[e6,f0,e8,e5,ut,uv,ie,high.eq,high.w2,high.w5,V,o,K,I,a8];linarith only[e6,f0,e9,e7,e5,ut,ie,lm,high.eq,V,o,K,I,W,a8];linarith only[e6,f0,e9,e7,e5,ut,ie,lm,high.eq,V,o,K,I,W,a8]
    ·rcases h.ubv high with ⟨N,K⟩|⟨N,K,l,a9⟩|⟨N,K,l,a9⟩|⟨N,K,l,a9,b6⟩|⟨N,K,l,a9,b6⟩
     ·rcases h.cash67 with I|⟨I,W⟩
      ·linarith only[N,I]
      ·obtain ⟨F,U⟩:=mixCell
       linarith only[e6,f0,e9,e8,e5,h.pay.floor,av,ie,lm,high.eq,high.w2,V,ge8,W,U]
     ·obtain ⟨I,W⟩:=mixCell
      linarith only[e6,f0,e9,e8,e7,e5,ut,high.eq,high.w2,V,ge8,N,K,a9,W]
     ·rcases h.vCases with I|⟨I,W,a3,a8,b5,c8⟩
      ·obtain ⟨F,U⟩:=mixCell
       linarith only[e6,f0,e8,g4,e5,ut,lm,high.eq,V,ge8,N,K,a9,I,U]
      ·linarith only[g5,e8,high.w2,l,I,W]
     ·obtain ⟨I,W⟩:=mixCell
      linarith only[e6,f0,e9,e7,e5,ut,ie,lm,high.eq,V,ge8,N,K,a9,W]
     ·obtain ⟨I,W⟩:=mixCell
      linarith only[e6,f0,e9,e7,e5,ut,ie,lm,high.eq,V,ge8,N,K,a9,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 V with N|⟨N,K⟩|N;linarith only[f0,e9,e8,e7,g0,g1,e5,g2,g3,av,la,high.eq,V,a4,y2,N];linarith only[e9,e8,e7,g0,g1,e5,g2,g3,av,la,high.eq,V,a4,y2,N,K];rcases h.ubv high with ⟨I,W⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8,b5⟩|⟨I,W,a3,a8,b5⟩;rcases h.cash67 with F|⟨F,U⟩;linarith only[I,F];linarith only[f0,e9,e8,e5,g2,av,ie,lm,high.eq,high.w2,V,a4,y2,N,U];linarith only[f0,e9,e8,e7,e5,ut,high.eq,high.w2,V,a4,y2,N,I,W,a8];linarith only[f0,e8,e5,g2,ut,lm,high.eq,high.w2,V,a4,y2,N,I,W,a8];linarith only[f0,e9,e7,e5,ut,ie,lm,high.eq,V,a4,y2,N,I,W,a8];linarith only[f0,e9,e7,e5,ut,ie,lm,high.eq,V,a4,y2,N,I,W,a8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 V with N|⟨N,K,l⟩|N;linarith only[f0,e9,e8,e7,g0,g1,e5,g2,g3,av,la,high.eq,V,a4,y2,N];linarith only[e9,e8,g0,g1,e5,g2,g3,un,av,lm,high.w2,V,a4,y2,N,K];linarith only[f0,e9,e5,g3,h.pay.floor,un,av,ie,lm,high.eq,high.w2,V,a4,y2,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[f0,e9,e8,e7,g0,g1,e5,g2,g3,av,cm,la,high.eq,high.w2,a4,y2]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end
