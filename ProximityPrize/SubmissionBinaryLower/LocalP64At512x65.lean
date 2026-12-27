import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
open ProximityPrize.SubmissionBinaryLower.JCells73
set_option linter.all false
set_option Elab.async false
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
section UnitLocalE32At32x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalE32At32x65_1:EvenRules53 32 ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with D|D|D;rcases h.zeros60 with ⟨I,l⟩|⟨I,l⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,D,I];rcases step53 w (0) with F|F;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ezr,kz,D,F];rcases splitGap53 h.q.hp (by decide) (0) with J|J;linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,l,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,D,l,J];rcases splitGap53 (remAeps73 a) (by decide) (1) with F|F;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,D,l,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,D,F];rcases splitGap53 (remAeps73 a) (by decide) (1) with F|F;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,D,l,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,D,l,F];rcases splitGap53 (remAeps73 a) (by decide) (1) with F|F;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,D,l,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,D,F];rcases splitGap53 (remAeps73 a) (by decide) (1) with F|F;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,l,a3,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,l,F];linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,D,l,a3];linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,erz,az,hz.hw,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,kwz,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with D|D
  ·rcases step53 w (38) with I|I;rcases splitMultiple53 hb0 (by decide) (1) with F|F;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,ie,hw,high.eq,F];linarith only[h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,I,F];rcases h.highCash64 high.toHigh53 with ⟨F,a7⟩|F|⟨F,a7,c3,c1⟩|⟨F,a7,c3,c1⟩;rcases splitGap53 h.modT (by decide) (0) with J|J;linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,cm,hg,high.eq,D,F,J];linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ay,cm,hg,ie,high.eq,D,I,J];rcases h.bucket hg with J|⟨J,a0⟩|⟨J,a0⟩|⟨J,a0⟩;rcases step53 e (0) with N|N;linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,D,I,F,J,N];linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,high.eq,D,I,N];linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,hw,high.eq,D,J,a0];linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,D,J];linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,D,J];rcases splitGap53 (remAeps73 a) (by decide) (0) with J|J;linarith only[ay,a7,J];rcases splitGap53 h.q.hp (by decide) (13) with N|N;linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,high.eq,D,a7,J,N];rcases splitGap53 (remAeps73 a) (by decide) (1) with V|V;linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,D,N,V];linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,D,N,V];linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,cm,hg,high.eq,D,c3]
  ·rcases h.bucket hg with I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩
   ·rcases h.vCases with F|⟨F,a7,c3,c1,c9,d0⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨J,a0⟩|J|⟨J,a0,b3,b7⟩|⟨J,a0,b3,b7⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) (1) with N|N;rcases splitGap53 h.q.hp (by decide) (11) with V|V;rcases step53 k (26) with W|W;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,D,I,a0,N,W];rcases step53 w (43) with a1|a1;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,I,F,a0,W,a1];linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,I,F,a0,V,W,a1];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,D,I,F,a0,N,V];rcases step53 T (10) with V|V;rcases splitGap53 h.modT (by decide) (2) with W|W;rcases splitGap53 h.q.hp (by decide) (11) with a1|a1;linarith only[h.q.hc,h.bi,h.pay.pos,ya,ie,lm,high.w5,D,I,F,a0,N,W,a1];rcases step53 k (26) with a5|a5;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,D,I,a1,a5];linarith only[h.q.hc,h.q.he.1,h.bi,um,ay,ie,high.eq,high.w5,D,I,F,a0,W,a5];linarith only[un,V,W];rcases splitGap53 h.q.hp (by decide) (11) with W|W;linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,un,ya,lm,high.w5,D,I,F,N,V,W];rcases splitGap53 h.modT (by decide) (2) with a1|a1;linarith only[um,V,a1];rcases step53 p (4) with a5|a5;rcases step53 a (5) with a6|a6;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,D,I,a0,N,W,a5,a6];rcases splitGap53 (remAeps73 a) (by decide) (2) with b4|b4;linarith only[ay,a6,b4];rcases step53 r (24) with b2|b2;linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,W,a6,b2];rcases splitGap53 h.q.hp (by decide) (12) with b5|b5;linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,high.eq,high.w5,D,I,F,a1,b4,b2,b5];linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,D,I,a1,a5,b5];rcases step53 k (26) with a6|a6;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,D,I,W,a6];rcases step53 p (6) with b4|b4;rcases step53 w (45) with b2|b2;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,D,I,W,a1,b4,b2];rcases splitGap53 h.q.hp (by decide) (12) with b5|b5;linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,I,F,a1,a5,a6,b2,b5];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,D,I,F,a1,b5];rcases step53 w (45) with b2|b2;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,F,N,W,a1,a6,b4,b2];rcases splitGap53 h.q.hp (by decide) (12) with b5|b5;linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,I,F,a1,a6,b4,b2,b5];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,D,I,F,a1,b4,b5]
     ·rcases h.mains60 high.toHigh53 with ⟨N,a2⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6,d3⟩|⟨N,a2,b9,b6,d3⟩;rcases step53 p (7) with V|V;rcases step53 k (26) with W|W;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,yn,ie,lm,high.eq,D,I,J,a2,W];linarith only[h.q.hc,h.bi,h.pay.floor,un,yn,ie,lm,high.eq,I,F,J,a2,V,W];rcases step53 k (26) with W|W;linarith only[h.q.hc,h.q.hv.1,h.bi,un,yn,ie,lm,high.eq,D,I,J,a2,V,W];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,I,F,J,a2,W];rcases splitGap53 h.q.hp (by decide) (10) with V|V;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,D,I,b6,V];rcases step53 p (79) with W|W;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,D,I,J,b6,V,W];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,D,I,F,a2,V,W];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,D,I,F,J,a2,b6];linarith only[h.q.hv.1,ie,lm,high.eq,J,a2];linarith only[h.q.hv.1,ie,lm,high.eq,J,a2]
     ·rcases h.mains60 high.toHigh53 with ⟨N,a2⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6,d3⟩|⟨N,a2,b9,b6,d3⟩;linarith only[J,N];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,a0,b3,b7,a2];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,a0,b3,b7,a2];linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,D,I,a0,b3,b6];linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,D,I,a0,b3,b6]
     ·rcases h.mains60 high.toHigh53 with ⟨N,a2⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6,d3⟩|⟨N,a2,b9,b6,d3⟩;linarith only[J,N];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,a0,b7,a2,b9];rcases splitGap53 (remAeps73 a) (by decide) (4) with V|V;rcases step53 k (27) with W|W;rcases splitGap53 (remAeps73 a) (by decide) (3) with a1|a1;rcases step53 b (0) with a5|a5;rcases step53 i (0) with a6|a6;rcases splitGap53 h.q.hp (by decide) (11) with b4|b4;rcases step53 a (2) with b2|b2;rcases splitGap53 (remAeps73 a) (by decide) (0) with b5|b5;linarith only[ay,a0,b5];rcases step53 r (22) with d1|d1;linarith only[hg,lm,F,a0,a2,a6,d1];linarith only[high.eq,D,I,W,b2,d1];rcases step53 p (54) with b5|b5;linarith only[h.q.he.2,lm,high.w5,D,I,F,b7,a6,b4,b5];linarith only[h.q.hc,h.pay.pole.1,un,ay,lm,high.w5,D,I,F,a5,a6,b4,b2,b5];linarith only[high.w5,D,I,F,a2,W,a6,b4];linarith only[h.q.he.2,F,a2,a6];linarith only[h.q.he.2,h.bi,F,a2,a5];rcases step53 b (0) with a5|a5;rcases step53 i (0) with a6|a6;linarith only[ya,high.eq,high.w5,D,I,F,a2,W,a1,a6];linarith only[h.q.he.2,F,a2,a6];linarith only[h.q.he.2,h.bi,F,a2,a5];rcases step53 e (0) with a1|a1;linarith only[h.q.hi,F,a2,a1];rcases splitGap53 h.q.hp (by decide) (12) with a5|a5;linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,I,F,b7,W,a1,a5];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,b7,V,a1,a5];rcases step53 k (27) with W|W;linarith only[h.q.he.2,ya,high.eq,high.w5,D,I,F,a2,V,W];rcases step53 e (0) with a1|a1;linarith only[h.q.hi,F,a2,a1];rcases step53 p (12) with a5|a5;rcases step53 w (47) with a6|a6;linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,F,V,W,a1,a5,a6];rcases splitGap53 (remAeps73 a) (by decide) (5) with b4|b4;linarith only[h.q.he.2,ay,high.eq,high.w5,I,F,a2,a6,b4];rcases splitGap53 h.q.hp (by decide) (13) with b2|b2;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,F,a2,b4,b2];rcases splitGap53 (remAeps73 a) (by decide) (6) with b5|b5;linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,D,I,F,a1,a5,b2,b5];rcases step53 b (0) with d1|d1;rcases step53 i (0) with d7|d7;linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,D,I,F,a1,b5,d1,d7];linarith only[h.q.he.2,F,a2,d7];linarith only[h.q.he.2,h.bi,F,a2,d1];rcases step53 r (26) with a6|a6;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,F,a2,V,a6];rcases step53 w (47) with b4|b4;linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,F,V,W,a1,a5,a6,b4];rcases splitGap53 (remAeps73 a) (by decide) (5) with b2|b2;linarith only[h.q.he.2,ay,high.eq,high.w5,I,F,a2,b4,b2];rcases splitGap53 h.q.hp (by decide) (13) with b5|b5;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,F,a2,b2,b5];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,D,I,F,a1,a5,b5];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,D,I,F,b6];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,D,I,F,b6]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,yn,ie,high.eq,high.w2,D,I,F,a7]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,I,l]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,I,l]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,high.eq,high.w2,l]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalE32At32x65

section UnitLocalP64At1024x65
namespace ProximityPrize.SubmissionBinaryLower
private def Yd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17952226 WN) (.mul 17713731 QI)) (.mul (-16638065) QJ)) (.mul 4236130 QH)) (.mul 9511250 WD)) (.mul (-13746780) QF)) (.mul (-3593074) WO)) (.mul 912448 QQ)) (.mul 250106 Q8)) (.mul 1679983 Q4)) (.mul 1075819 QS)) (.mul 176268 QP)) (.mul 368158 QK)) (.mul 457494 QT)) Qn
private def JH:FQ.R:=.eq QtR Qdv
private def Yg:FQ.R:=.le Zxz QT
private def YN:FQ.R:=.le Q8 (.k 5019)
private def J9:FQ.R:=.le (.add (.k 5019) Q1) Q8
private def Ba:FQ.R:=.le Qvl QtR
private def YO:FQ.R:=.eq ZU Wyw
private def Bb:FQ.R:=.le ZU W2p
private def Bc:FQ.R:=.le (.add Wx7 QLQ) QT
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17952226 WN) (.mul 17713731 QI)) (.mul (-16638065) QJ)) (.mul 4236130 QH)) (.mul 9511250 WD)) (.mul (-13746780) QF)) (.mul (-3593074) WO)) (.mul 912448 QQ)) QgU) (.mul 250106 Q8)) (.mul 1679983 Q4)) (.mul (-4554459) QS)) (.mul 1075819 QP)) (.mul 176268 QK)) (.mul 368158 QT)) (.mul 457494 Q0)) Qn
private def YP:FQ.R:=.le (.add Wx7 QLQ) Q0
private def Bd:FQ.R:=.le ZU Qdv
private def Y5:FQ.R:=.eq QiB Qvl
private def Y6:FQ.R:=.le QI (.k 1025)
private def Y7:FQ.R:=.le (.add (.k 1025) Q1) Q5
private def Y8:FQ.R:=.le WN QGL
private def Y9:FQ.R:=.le (.mul 2 (.add Qdf Q1)) Qaq
private def Yz:FQ.R:=.le ZxA Q0
private def YA:FQ.R:=.le (.mul 1 Qdv) Q0
private def Ja:FQ.R:=.le (.add W2p Qcd) Q0
private def Jb:FQ.R:=.le (.add W2p Qao) Q0
private def Jc:FQ.R:=.eq Qqq XhN
private def Jd:FQ.R:=.eq Qqq (.mul 1 Qdv)
private def YB:FQ.R:=.eq Qqq Qvl
private def Je:FQ.R:=.le QW (.k 1023)
private def Jf:FQ.R:=.le (.add (.k 1023) Q1) Q5
private def Jg:FQ.R:=.le WN (.mul 2 (.k 511))
private def Jh:FQ.R:=.eq QtR Qvl
private def Ji:FQ.R:=.le (.mul 2 (.add (.k 511) Q1)) WD
private def Ym:FQ.R:=.eq Qqq Wln
private def YC:FQ.R:=.le QW (.k 819)
private def Jj:FQ.R:=.le QW (.k 818)
private def YD:FQ.R:=.le (.add (.k 818) Q1) QW
private def Jk:FQ.R:=.le QH (.k 613)
private def Jl:FQ.R:=.le (.add (.k 613) Q1) QH
private def Jm:FQ.R:=.le (.add (.k 819) Q1) Q5
private def Jo:FQ.R:=.le WN (.mul 2 (.k 409))
private def YE:FQ.R:=.le (.mul 2 (.add (.k 409) Q1)) Qaq
private def Jp:FQ.R:=.le QW (.k 820)
private def Jq:FQ.R:=.eq QiB Wln
private def Jr:FQ.R:=.le QI (.k 820)
private def Js:FQ.R:=.le Qid Xim
private def Jt:FQ.R:=.eq Q8 Qdv
private def Ju:FQ.R:=.le Wge (.mul 4 (.add Qid QF))
private def Jv:FQ.R:=.le XKq QL1
private def Jw:FQ.R:=.le QQ (.k 760)
private def Jx:FQ.R:=.le Q9 (.k 3351)
private def Yu:FQ.R:=.le Wge QpY
private def YF:FQ.R:=.le QJ (.k 1108)
private def Yo:FQ.R:=.le Q4 (.k 760)
private def Jy:FQ.R:=.le Q8 (.k 3351)
private def Jz:FQ.R:=.le XKq QjD
private def JA:FQ.R:=.le Q3 (.k 1366)
private def YG:FQ.R:=.eq Q3 Qdv
private def YH:FQ.R:=.le Wge WRg
private def JB:FQ.R:=.le QI (.k 1109)
private def JC:FQ.R:=.eq QW (.sub WQs QI)
private def JD:FQ.R:=.eq Q9 Qdv
private def JE:FQ.R:=.eq (.mul 4 XIR) Wge
private def JF:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 Q5) Qcr) QQ) QH)) (.mul 18 QF)) WQP) Q3
private def JG:FQ.R:=.le QF (.k 760)
private def JI:FQ.R:=.le QW (.k 1366)
private def JJ:FQ.R:=.le Q3 (.k 3406)
private def JK:FQ.R:=.le (.add (.k 1109) Q1) Q5
private def YI:FQ.R:=.le Q9 (.k 1366)
private def JL:FQ.R:=.le (.add (.k 1366) Q1) QW
private def JM:FQ.R:=.le (.add (.k 3351) Q1) Q8
private def JN:FQ.R:=.le (.add (.k 1108) Q1) QI
private def JO:FQ.R:=.le Q3 (.k 3355)
private def YJ:FQ.R:=.le (.add (.k 760) Q1) QI
private def JP:FQ.R:=.le QoZ (.mul 4 (.k 190))
private def Yk:FQ.R:=.le (.mul 4 (.add (.k 190) Q1)) QgA
private def YK:FQ.R:=.le (.add (.k 3355) Q1) Q8
private def JQ:FQ.R:=.le QgA (.mul 4 (.k 189))
private def JR:FQ.R:=.le QI (.k 760)
private def JS:FQ.R:=.le (.mul 4 (.add (.k 189) Q1)) QoZ
private def JT:FQ.R:=.le QoZ (.mul 4 (.k 189))
private def JU:FQ.R:=.le (.mul 4 (.add (.k 189) Q1)) QgA
private def JV:FQ.R:=.le QH (.k 1109)
private def JW:FQ.R:=.le QJ (.k 1109)
private def YL:FQ.R:=.eq QW QW6
private def JX:FQ.R:=.le Qid (.mul 2 (.k 1023))
private def JY:FQ.R:=.le QW QGI
private def JZ:FQ.R:=.le (.add QGI Q1) QW
private def J0:FQ.R:=.le Q9 WbF
private def J1:FQ.R:=.eq Q9 QW6
private def J2:FQ.R:=.eq QtR (.mul 16 Qdv)
private def J3:FQ.R:=.le (.mul 2 (.add (.k 1023) Q1)) WD
private def J4:FQ.R:=.le (.add WbF Q1) QF
private def J5:FQ.R:=.eq QF QW6
private def J6:FQ.R:=.eq Qqq (.mul 16 Qdv)
private def J7:FQ.R:=.le QH QGI
private def J8:FQ.R:=.le (.add QGI Q1) QH
private def YM:FQ.R:=.le Qid Qvl
private abbrev UD:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem UR:FQ.allOk 1 UD=true:=by decide +kernel
private abbrev UE:List FQ.C:=[⟨[QbV,Y7,Y8],[1,1,1]⟩,⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QbV,Jf,Jg],[1,1,1]⟩,⟨[QbV,Jm,Jo],[1,1,1]⟩,⟨[Qjd,Vi,Qgx],[1,1,1]⟩,⟨[Qjd,QZe,Qgx],[1,1,1]⟩,⟨[Zh,YJ,JP],[2,1,1]⟩,⟨[WO0,JR,JS],[2,1,1]⟩,⟨[W9,YJ,JT],[2,1,1]⟩,⟨[Zh,Qtw,QGC],[2,1,1]⟩]
private theorem Ul:FQ.allOk 2 UE=true:=by decide +kernel
private abbrev UJ:List FQ.C:=[⟨[ZdR,Y5,Vm7,ZH,QmO,Y6],[12,1,6,(-6),2,10]⟩,⟨[ZdR,WER,Jq,ZH,QmO,Jr],[12,(-6),1,(-6),2,10]⟩]
private theorem UA:FQ.allOk 5 UJ=true:=by decide +kernel
private abbrev UK:List FQ.C:=[⟨[Qj,Qp,Qk,Qb8,Ym,YD,Jk],[28,12,4,4,(-1),4,12]⟩,⟨[Xo,Qk,Xe,Qi,Xej,QK8,Js],[5,3,3,3,4,1,6]⟩,⟨[Xo,Qk,Xe,Xej,QK8,QDL,ZSx],[5,3,3,4,1,3,6]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Xo,Qk,Xe,Qi,QK8,YL,JX],[5,3,3,3,1,(-4),6]⟩,⟨[Xo,Qk,Xe,QK8,YL,QDL,YM],[5,3,3,1,(-4),3,6]⟩]
private theorem Ur:FQ.allOk 6 UK=true:=by decide +kernel
private abbrev UL:List FQ.C:=[⟨[Qj,Qp,Qk,QcZ,Qnk,Wj5,Jh,Ji],[14,4,2,2,2,6,1,2]⟩,⟨[Wz,WwW,Qoq,YG,YH,Zh,JB],[4,4,12,8,3,12,12]⟩,⟨[Xo,Qk,Xe,WwW,Qoq,YG,JL,ZSx],[2,3,3,1,3,2,3,3]⟩,⟨[Qk,Qew,WwW,Qoq,Qh,Zvz],[3,3,1,2,1,2]⟩,⟨[Xo,Xe,Qoq,Qdm,XEr,Qax,QA6,YM],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem Up:FQ.allOk 7 UL=true:=by decide +kernel
private abbrev UM:List FQ.C:=[⟨[Qi,Qj,Qp,Qk,QcZ,WPx,WF2,JH,WOB],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[Qi,Qj,Qp,Qk,QcZ,WPx,WF2,Ba,WOB],[1,51,43,2,2,1,4,1,1]⟩,⟨[Qj,Qp,QM,Qk,Qb8,QZv,Qf9,Qo7,Jc],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,QM,Qk,Qb8,QZv,Qf9,Qo7,Jd],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,QM,Qk,Qb8,QZv,Qo7,YB,Je],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qp,Qk,Qb8,QZv,Qf9,Qo7,YB,QpJ],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[Qj,QM,Qk,Qb8,QZv,Qo7,Ym,YC,Zh],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[Qj,Qp,QM,Qk,Qb8,QZv,Qo7,Ym,Jj],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qk,Xe,Qgw,WE4,QMW,W0v,Yu,YF],[12,8,4,4,12,8,3,12]⟩,⟨[Qk,Qgw,WE4,QMW,W0v,Yu,Jz,JA,YF],[12,12,4,12,8,5,8,8,20]⟩,⟨[Wz,XEH,QGc,Q2O,W0v,YH,JN,JO,Zh],[20,4,4,8,40,7,4,4,164]⟩,⟨[Qd4,WE4,QMW,W0v,Yu,QhH,WP,JW],[14,4,12,8,3,6,6,12]⟩,⟨[Qj,Qk,Qb8,Qo7,J5,J6,Wfg,J7,Zh],[32,8,8,(-4),(-8),(-1),4,20,24]⟩]
private theorem Um:FQ.allOk 8 UM=true:=by decide +kernel
private abbrev UN:List FQ.C:=[⟨[Qj,Qp,Qk,Qb8,ZvV,QZv,Qo7,Ym,YC,Zvf],[14,6,2,2,6,12,(-6),1,10,6]⟩,⟨[Wz,Qj,JC,JD,JE,JF,JG,JI,JJ,JK],[20,40,20,40,5,4,72,40,4,180]⟩,⟨[Qj,Qk,QcZ,WaD,J1,J2,J3,Qcu,QH0,J4],[5,2,2,13,26,1,9,13,3,19]⟩]
private theorem Uy:FQ.allOk 9 UN=true:=by decide +kernel
private abbrev UO:List FQ.C:=[⟨[Qk,Qw,Xd1,Vm8,XEt,Jt,Ju,XE5,Jv,Jw,Jx,QCA],[315,80,315,105,480,540,80,8,170,144,8,125]⟩]
private theorem US:FQ.allOk 11 UO=true:=by decide +kernel
private abbrev UP:List FQ.C:=[⟨[Yd,Qc,Qa,Qb,Qf,Qd,Qg,Qe,Qi,Wm,Qz,Qu,Wr,Ql,Qv,QB],[2,QzB,8912959,476390,600,QKq,500212,Q85,980857,10856695,980257,15656608,(-8471060),352536,736316,914988]⟩,⟨[Yd,Qc,Qa,Qb,Qf,Qg,Qe,Qi,Wm,Qz,Qu,Wr,Ql,Qv,Qpa,Zvc],[2,QzB,8912959,476390,600,500212,Q85,980857,10856695,980257,15656608,(-8471060),352536,736316,QKq,914988]⟩,⟨[Yd,Qc,QgL,Qh,Qa,Qk,Qf,Qd,Qg,Qm,WK,QC,WQ,YO,Qi2,QfL],[2,QzB,352536,8273414,24115842,3037006,3513996,QKq,500212,Q85,5116420,19220146,15350348,4755625,736316,914988]⟩,⟨[Yd,Qc,QgL,QfB,Qh,Qa,Qk,Qf,Qg,Qm,WK,QC,WQ,YO,Qpa,Zvc],[2,QzB,352536,736316,8273414,24115842,3037006,3513996,500212,Q85,5116420,19220146,15350348,4755625,QKq,914988]⟩,⟨[Yd,Qc,QgL,QfB,Qh,Qa,Qk,Qf,Qd,Qg,Qm,WK,QC,WQ,Bb,Bc],[2,QzB,352536,736316,8273414,24115842,3037006,3513996,QKq,500212,Q85,5116420,19220146,15350348,3840637,914988]⟩]
private theorem Ut:FQ.allOk 15 UP=true:=by decide +kernel
private abbrev UQ:List FQ.C:=[⟨[Yd,Qc,QgL,QfB,Qj,Qw,Qb,Qd,Zy,QC,Qz,Qu,Qck,WJ,QnA,Yg,Qbr],[18,16424064,3172824,6626844,128734961,39219819,4292910,19364742,2821925,44220269,44863669,147136262,11221840,106007810,(-41506265),8234892,ZkL]⟩,⟨[Yd,Qc,QgL,QfB,Qj,Qb,Qd,Qi,QC,Qz,Qu,Qck,WJ,QnA,Yg,Vw,Qbr],[54,49272192,9518472,19880532,307190983,12878730,58094226,99866514,200387007,184524264,318105479,67528620,441326737,(-135806495),24704676,2821925,5039949]⟩,⟨[Yd,Qc,QgL,QfB,Qh,Qa,Qb,Qd,Wh,Qe,Qi,QC,Qz,QnA,Yg,Vw,Qcy],[6,Za3,Q3J,Q4t,653926,49100904,W49,Q5u,69484764,WlQ,5496336,58822998,20502696,(-30603301),Q4D,500212,76987944]⟩,⟨[Yd,Qc,QgL,QfB,Qo,Qa,Qj,Qw,Qb,Qd,Wh,Qm,Qu,QnA,Yg,Qx,QeG],[2,QzB,352536,736316,4421738,1761422,23051286,1832112,476990,QKq,2501060,5918176,30664768,(-4619125),914988,2558210,250106]⟩,⟨[Yd,Qc,QgL,QfB,Qh,Qa,Qj,Qb,Qd,Wh,Qe,Qi,Qz,Qu,QnA,Yg,VJ],[2,QzB,352536,736316,3750390,6763542,11709150,476990,QKq,WNw,Q85,WSQ,WSQ,10656288,(-4619125),914988,250106]⟩,⟨[Yd,Qc,QgL,QfB,Qj,QR,Qb,Qd,Q6,Qm,Wm,Qu,QnA,Yg,Qx,X0,QeF],[2,QzB,352536,736316,13051846,2400,476990,QKq,1320020,5038665,1759022,23163988,(-4619125),914988,1678699,3750390,250106]⟩,⟨[Yd,Qc,QgL,QfB,Qb,Qd,Wh,Qm,QC,QnA,Yg,Qx,ZW,YN,Qr,QM,Zew],[58,52921984,10223544,21353164,13832710,62397502,1054322580,171627104,715357170,(-225336025),26534652,74188090,16391214,18276280,249650600,529379008,256974540]⟩,⟨[Yd,Qc,QgL,QfB,Qh,Qa,Qb,Qd,Wh,Qm,Qu,QnA,Yg,Qx,ZW,Qr,Zdy],[2,QzB,352536,736316,25590982,845366,476990,QKq,23425596,5918176,652048,(-4619125),914988,2558210,250106,31972034,3417116]⟩,⟨[Yd,Qc,QgL,QfB,Qh,Qb,Qd,Wh,Qe,Qm,Wm,QC,QnA,Yg,ZW,Qr,V6],[2,QzB,352536,736316,16185000,476990,QKq,20008480,1184930,2175036,7486280,2571750,(-4619125),914988,250106,30704380,652048]⟩,⟨[Yd,Qc,QgL,QfB,Qa,Qb,Qd,Qe,QnA,Yg,ZW,YN,QY,X4,QD,VU,QaB],[30,27373440,WYe,WSA,366998646,7154850,WWk,WX2,(-70916995),WTh,3914602,326024,499141950,313168160,177545280,392830390,725589560]⟩,⟨[Yd,Qc,QgL,QfB,Qa,Qj,Qb,Qd,Wh,Qe,Qi,Qz,Qu,QnA,Yg,ZW,J9],[2,QzB,352536,736316,19768062,21710830,476990,QKq,1280,Q85,11835712,11836032,15657448,(-2118225),914988,16,500180]⟩,⟨[Yd,Qc,QgL,QfB,Qj,Qb,Zy,We,QaR,QC,Qz,Qu,Qck,WJ,QnA,Qpa,Zvc],[24,21898752,4230432,8835792,93247408,5723880,962595,83571912,ZkL,165359282,39312054,124288789,962595,174037037,(-44141800),25819656,10979856]⟩,⟨[Yd,Qc,QgL,QfB,Qj,Qw,Qb,Qd,Zy,QC,Qz,Qu,Qck,WJ,WPc,Qvb,Qbr],[18,16424064,3172824,6626844,128734961,39219819,4292910,19364742,2821925,44220269,44863669,147136262,11221840,106007810,41506265,8234892,ZkL]⟩,⟨[Yd,Qc,QgL,QfB,Qj,Qb,Qd,Qe,Qi,QC,Qz,Qu,Qck,WJ,WPc,Qvb,Vw],[6,Za3,Q3J,Q4t,42905576,W49,Q5u,WlQ,5496336,17225274,20502696,42251650,WNw,19729934,11356315,Q4D,500212]⟩,⟨[Ya,Qi2,QfL,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qi,Qt,WK,QPA,Qpa,YP,Xi],[1,176268,368158,13746730,2441748,1524603,1763098,Zin,250106,ZkL,6207407,9585673,2539910,912448,11720537,457494,7681274]⟩,⟨[Ya,Qi2,QfL,Qh,Qa,Qk,Qf,Ql,Qg,Qm,Qt,QPA,Qq,VW,WaL,Bd,Qk7],[6,Q3J,Q4t,75010480,82583630,ZZW,WmH,Q5u,Wg3,WlQ,15349260,Za3,21845498,21852066,29315398,WIT,Q4D]⟩,⟨[Ya,QfL,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qi,Qt,QPA,Qpa,QK2,Qv,Qk7,Xi],[6,Q4t,82480380,9570668,ZZW,WmH,Q5u,Wg3,WlQ,1685702,Xwt,Za3,80482862,WIT,Q3J,Q4D,ZqJ]⟩,⟨[Ya,Qc,QfL,Qj,Qk,Qf,Ql,Qg,Qe,XY,WaL,QK2,Qv,Qk7,Qjw,QD,Vuv],[1,912448,368158,3609279,4823341,2295118,Zin,250106,ZkL,2766718,10980012,(-1058870),176268,457494,4554459,5918176,10123022]⟩,⟨[Ya,Qc,QfL,Qh,Qa,Qb,Ql,Qg,Qe,WaL,QK2,Qv,Qk7,Qr,Qjw,QD,VmK],[2,QzB,736316,15657108,35427462,476990,QKq,500212,Q85,WSQ,1796537,352536,914988,ZIx,9108918,WSQ,WmH]⟩,⟨[Ya,Qc,QfL,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QK2,Qv,Qk7,QY,QD,Qjw,Y9],[6,Za3,Q4t,31312916,Xao,ZZW,WmH,Q5u,Wg3,WlQ,WIT,Q3J,Q4D,Xwt,ZoF,27326754,ZqJ]⟩,⟨[Ya,Qc,Qj,Qk,Qf,Ql,Qg,Qe,Qi,Wm,Qy,Qjw,Wxi,Wqf,Wkl,Qb2,Zh],[1,912448,14676151,7590059,7828554,Zin,250106,ZkL,7828554,13746730,(-4235480),4554459,176268,368158,457494,15656458,19280166]⟩,⟨[Ya,Qc,Qh,Qk,Qf,Ql,Qg,Qe,Q6,Qy,Qjw,Wxi,Wqf,Wkl,Qr,QD,XM],[3,2737344,15656458,7113719,7829204,3227457,750318,5039949,25583732,2950018,13663377,528804,1104474,1372482,18597379,17754528,30369066]⟩,⟨[Ya,Qc,Qh,Qb,Ql,Qg,WK,Qy,Qjw,Wxi,Wqf,Wkl,Qr,Qb2,Qaj,W8,WFl],[1,912448,13746730,238495,Zin,250106,11795555,3593074,4554459,176268,368158,457494,16638065,3966351,5877379,ZkL,5918176]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Ql,Qg,Qe,Wm,Qy,Qjw,Wxi,Wqf,Wkl,Qr,Qe0],[1,912448,7828554,11795555,238495,Zin,250106,ZkL,5918176,3593074,4554459,176268,368158,457494,16638065,7829204]⟩,⟨[Ya,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QU,Qjw,Wxi,Wqf,Wkl,QY,QD,VZ],[3,2737344,15656458,30369066,5638710,6354195,3227457,750318,5039949,WIT,13663377,528804,1104474,1372482,18597379,17754528,25583732]⟩,⟨[Ya,Qc,Qh,Qp,Qb,Ql,Qg,Qe,Qjw,Way,Qv,QrV,Qpc,QD,XM,YD,Jl],[2,QzB,27493460,ZIx,476990,QKq,500212,Q85,9108918,1796537,352536,736316,914988,WSQ,68703592,WSQ,WmH]⟩,⟨[Ya,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qjw,Way,Qv,QrV,Qpc,QD,Qr,W8,YE],[6,Za3,31312916,Xao,ZZW,WmH,Q5u,Wg3,27326754,WIT,Q3J,Q4t,Q4D,ZoF,Xwt,WlQ,ZqJ]⟩,⟨[Ya,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qjw,Way,Qv,QrV,Qpc,QD,Qr,VmP],[6,Za3,82480380,Xao,ZZW,WmH,Q5u,Wg3,WlQ,27326754,WIT,Q3J,Q4t,Q4D,ZoF,Xwt,ZqJ]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Ql,Qjw,Qk7,QWe,Qr,QWz,QD,WjX,YK,WP,XM,Yk],[2,QzB,352536,736316,15657108,QKq,9108918,914988,1796537,ZIx,WSQ,5116420,WmH,500212,476990,35904452,Q85]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qb,Ql,Qjw,Qk7,QWe,Qr,QWz,QD,WjX,YK,Qa3,Yk],[2,QzB,352536,736316,15657108,35904452,QKq,9108918,914988,1796537,ZIx,WSQ,5116420,WmH,500212,35427462,Q85]⟩,⟨[Ya,Qh,Qa,Qk,Qf,Ql,Qg,QyV,Xl,Qpc,QMU,Qv,QrV,QD,Zd0,Qr,Qki],[6,31312916,Xao,ZZW,WmH,Q5u,Wg3,23676962,QzB,Q4D,WIT,Q3J,Q4t,15349260,ZqJ,Xwt,WlQ]⟩,⟨[Ya,Qa,Qj,Qb,Ql,Qg,Qe,QA,QyV,Xl,Qpc,QMU,Qv,QrV,QD,Zd0,JY],[6,59307162,88072506,W49,Q5u,Wg3,WlQ,46975224,23676962,QzB,Q4D,(-6354195),Q3J,Q4t,ZoF,82480380,93946548]⟩]
private theorem Ui:FQ.allOk 16 UQ=true:=by decide +kernel
private abbrev UF:List FQ.C:=[⟨[Ya,Qh,Qk,Qf,Ql,Qg,Qe,QyV,Xl,Qpc,QMU,Qv,QrV,QD,Zd0,Qr,XM],[6,31312916,ZZW,WmH,Q5u,Wg3,WlQ,23676962,QzB,Q4D,WIT,Q3J,Q4t,ZoF,ZqJ,Xwt,Xao]⟩,⟨[Ya,Qh,Qa,Qk,Qf,Ql,Qg,Qt,QyV,Xl,Qpc,QMU,Qv,QrV,Qaj,W8,VbC],[6,31312916,Xao,ZZW,WmH,Q5u,Wg3,Xwt,23676962,QzB,Q4D,WIT,Q3J,Q4t,1685702,WlQ,ZqJ]⟩]
private theorem Uz:FQ.allOk 16 UF=true:=by decide +kernel
private abbrev UG:List FQ.C:=[⟨[Yd,Qc,QgL,QfB,Qh,Qb,Qd,Wh,Qe,QcJ,Qi,QbJ,QC,Qz,Qu,QnA,Yg,XR],[2,QzB,352536,736316,5455300,476990,QKq,7446668,Q85,10060752,1832112,10060752,8299330,6834232,5654168,(-4619125),914988,250106]⟩,⟨[Ya,Qi2,QfL,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,QPA,Qpa,V9,YP,QaI],[30,WYe,WSA,X2Q,150188268,77877826,94320632,122304654,XRm,WWk,WNw,WX2,59181760,27373440,197744454,19233957,WTh,153502392]⟩,⟨[Ya,Qc,QfL,Qh,Qa,Qk,Ql,Qg,We,Qpa,XY,QK2,Qv,Qk7,QaI,Qr,W8,Qfr],[14,12774272,5154212,149301052,78718492,39814238,15061466,3501484,82854464,62245206,43153168,6750129,2467752,6404916,63003816,60320238,23519762,63003816]⟩,⟨[Ya,QfL,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qm,QL,QK2,Qv,Qk7,QaI,W0t,Zj],[30,WSA,X2Q,150188268,Z8e,ZY7,122304654,XRm,WWk,WNw,WX2,Z4x,WLo,WYe,WTh,153502392,(-197744454),(-27373440)]⟩,⟨[Ya,QfL,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qm,QL,QK2,Qv,Qk7,QaI,QyV,Xl],[30,WSA,X2Q,150188268,Z8e,ZY7,122304654,XRm,WWk,WNw,WX2,Z4x,WLo,WYe,WTh,153502392,(-188619974),9124480]⟩,⟨[Ya,QfL,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qm,QL,QK2,Qv,Qk7,QaI,WPl,W1k],[30,WSA,X2Q,150188268,Z8e,ZY7,122304654,XRm,WWk,WNw,WX2,Z4x,WLo,WYe,WTh,153502392,170371014,27373440]⟩,⟨[Ya,QfL,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QK2,Qv,Qk7,QaI,QY,VF,QD,W0t,Zj],[10,3681580,137467300,50062756,40768218,43153168,10758190,2501060,16799830,10986259,1762680,4574940,ZqJ,(-6232022),(-51167464),59181760,(-65914818),(-9124480)]⟩,⟨[Ya,QfL,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QK2,Qv,Qk7,QaI,QY,VF,QD,QyV,Xl],[30,WSA,X2Q,150188268,122304654,XRm,WWk,WNw,WX2,WLo,WYe,WTh,153502392,(-18696066),(XNm),177545280,(-188619974),9124480]⟩,⟨[Ya,QfL,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QK2,Qv,Qk7,QaI,QY,VF,QD,WPl,W1k],[10,3681580,137467300,50062756,40768218,43153168,10758190,2501060,16799830,10986259,1762680,4574940,ZqJ,(-6232022),(-51167464),59181760,56790338,9124480]⟩,⟨[Ya,Qi2,QfL,Qh,Qa,Qb,Ql,WS,Qm,Qt,QL,QPA,Qq,VW,WaL,ZJ,XFK,Qk7],[2,352536,736316,53601900,49081024,476990,QKq,500212,Q85,3615784,500212,QzB,29160134,7284022,2551482,21660952,3118489,914988]⟩,⟨[Ya,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qi,Qt,Qpa,QU,Qv,QrV,VoN,Yz,Vr],[3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,WIT,528804,1104474,12791866,1372482,12791866]⟩,⟨[Ya,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qi,Qt,Qpa,QU,VoO,WPd,QB,YA,Vr],[3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,WIT,12791866,528804,1104474,1372482,12791866]⟩,⟨[Ya,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qi,Qt,Qpa,QU,VoP,WPd,XFj,Wkl,Vr],[3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,WIT,12791866,528804,1104474,1372482,12791866]⟩,⟨[Ya,Qh,Qa,Qk,Qf,Ql,Qg,Qm,Qt,Wm,QPA,QU,Ww,VtO,ZvN,W1c,Jb,Vr],[3,33662941,14035333,5638710,6354195,3227457,750318,5039949,97381,7577249,2737344,WIT,9249999,528804,1104474,6586935,1372482,4378242]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qa,Qj,Qk,Qf,Ql,Qg,Qm,QL,Qpa,Zr,QN,ZQs,VsV],[30,27373440,WYe,WSA,284481608,22267976,Z8e,250224946,1539212,WWk,WNw,WX2,Z4x,170371014,ZY7,(XNm),WLo,WTh]⟩,⟨[Ya,Qc,Qo,Qa,Qb,Ql,Qg,Qe,QN,Qjw,Way,Qv,QrV,Qpc,QD,Qr,Qdu,YE],[2,QzB,15659708,35427462,476990,QKq,500212,Q85,WmH,40425734,(-2118065),352536,736316,914988,WSQ,ZIx,WmH,43153168]⟩,⟨[Ya,Qc,Qh,Qj,Qp,Qk,Qf,Ql,Qe,WS,Qpa,QN,Way,Qv,QrV,Qpc,QD,Qyr],[2,QzB,134330296,85148590,762860,42355606,42832596,QKq,Q85,500212,97227706,(-53168312),18297809,352536,736316,914988,WSQ,53668524]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Ql,Qg,Qe,QN,Qjw,Way,Qv,QrV,Qpc,QD,QY,VF,VmP],[2,QzB,27493460,35427462,476990,QKq,500212,Q85,WmH,40425734,(-2118065),352536,736316,914988,WSQ,ZIx,WmH,43153168]⟩,⟨[Ya,Qc,Qh,Qa,Qj,Qk,Qf,Ql,Qg,We,Qpa,QN,Way,Qv,QrV,Qpc,W8,Qfr],[10,9124480,137467300,50062756,6232022,40768218,43153168,10758190,2501060,59181760,56790338,(-51167464),10986259,1762680,3681580,4574940,16799830,ZqJ]⟩,⟨[Ya,Qc,Qi2,Qh,Qa,Qj,Qk,Qf,Ql,Qg,Qm,QL,Qpa,Zr,QN,Zc9,QB,XFr],[30,27373440,WYe,284481608,22267976,Z8e,250224946,1539212,WWk,WNw,WX2,Z4x,170371014,ZY7,(XNm),WLo,WSA,WTh]⟩,⟨[Ya,Qc,QfL,Qh,Qb,Ql,Qe,WS,Qm,QL,Qq,Qrv,QN,QA,Qjw,QPc,Qv,XFr],[2,QzB,736316,24791494,476990,QKq,268648,500212,3091318,1884572,3124422,5326176,14594168,7066784,16992550,(-3118489),352536,914988]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qb,Ql,Qi,QN,VI,Qjw,Qk7,QWe,Qdo,Qr,Yo,Jy,WjX],[200,182489600,35253600,73631600,386155300,47699000,215163800,708549240,946092220,708549240,5637273200,91498800,3536315,189218444,3327613000,3069935392,139197244,8430109020]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qa,QO,Ql,Qjw,Qk7,QWe,Qdo,Qr,QWz,QD,Yo,WP,ZQQ],[2,QzB,352536,736316,23160288,35904452,2501060,QKq,9108918,914988,4297597,500212,ZIx,1832112,6834232,5643850,476990,45671128]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Ql,QN,Qjw,Qk7,Qdo,Qr,QWz,QD,Yo,YI,WjX,WP,XM],[1,912448,176268,368158,1734420,Zin,1250530,7055519,457494,250106,16638065,10761780,3417116,2821925,7344664,14240370,238495,17952226]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qb,Ql,QN,Qjw,Qk7,Qdo,Qr,QWz,QD,Yo,YI,WjX,Qa3],[1,912448,176268,368158,1734420,17952226,Zin,1250530,7055519,457494,250106,16638065,10761780,3417116,2821925,7344664,14240370,17713731]⟩,⟨[Ya,Qc,Qi2,QfL,Qb,Ql,WS,Qq,QN,VI,Qjw,QNk,Qk7,Qdo,Qr,QD,JM,QZC],[468,427025664,82493424,172297944,111615660,503483292,54430983,62518340,272828773,1333036795,8009291538,1041284756,214107192,43679558,7724096080,2332910788,18939067,3557085617]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Ql,WS,QN,Qjw,Qk7,QWe,Qr,QWz,QD,WjX,WP,XM,Yk],[1,912448,176268,368158,8078660,Zin,250106,250106,5054671,457494,1085848,16638065,5417964,2558210,10580370,238495,10198940,ZkL]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qb,Ql,WS,QN,Qjw,Qk7,QWe,Qr,QWz,QD,WjX,Qa3,Yk],[1,912448,176268,368158,8078660,10198940,Zin,250106,250106,5054671,457494,1085848,16638065,5417964,2558210,10580370,9960445,ZkL]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qa,QO,Ql,WS,Qpa,QN,Qk7,QWe,Qr,QD,WP,Yk,ZQQ],[2,QzB,352536,736316,26993248,20397880,5417964,QKq,500212,726586,(-4917752),914988,3526187,ZIx,5116420,476990,Q85,26578704]⟩,⟨[Ya,Qc,Qi2,QfL,Qb,Ql,We,Qq,Qrv,QN,VI,Qjw,QNk,Qk7,Qdo,Qr,QZC,JQ],[4,3649792,705072,1472632,953980,4303276,36243864,15485212,3167,5011621,17266127,97292918,14240370,1829976,1000424,51067048,30934591,11287700]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qp,Qb,Ql,WS,We,QN,VI,Qjw,QNk,Qk7,Qr,QZC,JU],[2,QzB,352536,736316,3460876,1239850,476990,QKq,500212,5116420,500212,4232148,27037934,3118489,914988,32036280,15068076,Q85]⟩,⟨[Ya,Qc,Qi2,QfL,Qb,Ql,Qm,Qrv,QN,Qjw,QNk,Qk7,Qx,VN,QWz,Qr,JV,QwN],[8,7299584,1410144,2945264,1907960,8606552,23672704,33230680,134399396,172311744,26413701,3659952,10232840,1000424,76743160,133104520,31748804,24703116]⟩]
private theorem Uh:FQ.allOk 17 UG=true:=by decide +kernel
private abbrev UH:List FQ.C:=[⟨[Ya,Qc,Qi2,QfL,Qp,Qb,Ql,Qm,QN,Qjw,QNk,Qk7,Qx,Qbo,QcD,VN,Qr,Qxk],[6,Za3,Q3J,Q4t,15656162,W49,Q5u,17754528,23830536,74987826,13857375,Q4D,7674630,7944812,45212596,750318,38959632,36830052]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qa,QO,Qb,Ql,Qm,QN,Qjw,Qk7,QWe,Qx,VN,Qr,ZQQ],[2,QzB,352536,736316,27493460,24923010,3417116,476990,QKq,5918176,(-916056),7276806,914988,2025551,2558210,250106,ZIx,26578704]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qa,Qb,Ql,Qe,QN,QA,Qjw,QNk,Qk7,VN,QY,VF,QD],[2,QzB,352536,736316,27493460,7203874,476990,QKq,Q85,7943512,17719136,24995942,4619125,914988,250106,(-37600414),5442452,WSQ]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qa,QO,Qb,Ql,Qm,QN,Qjw,Qk7,QWe,Qx,Qcf,Qr,ZQQ],[1,912448,176268,368158,18748850,17463625,458028,238495,Zin,2959088,(-1708558),1137343,457494,1950673,1279105,125053,19139125,17040942]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qb,Ql,Qm,Qq,Qrv,QN,Qjw,QNk,Qk7,Qx,Qbt,Qbm,Qb7],[6,Za3,Q3J,Q4t,39499670,W49,Q5u,17754528,98467782,56838532,157516080,115004786,21360555,Q4D,7674630,20502696,1360608,Wg3]⟩,⟨[Ya,Qc,Qi2,QfL,Qp,Qb,Ql,Qm,Qq,Qrv,QN,Qjw,QNk,Qk7,Qx,Qbt,Qbm,Qb7],[6,Za3,Q3J,Q4t,39499670,W49,Q5u,17754528,58968112,56838532,157516080,115004786,21360555,Q4D,7674630,20502696,1360608,Wg3]⟩,⟨[Ya,Qc,Qi2,QfL,Qh,Qp,Qb,Ql,Qe,WS,Qm,QL,Qrv,QN,QA,Qjw,Qk7,ZSg],[2,QzB,352536,736316,21667072,3124422,476990,QKq,268648,500212,3091318,1884572,5326176,14594168,7066784,16992550,914988,3118489]⟩,⟨[Ya,Qi2,QfL,Qh,Qa,Qj,Qk,Qf,Ql,Qg,Qm,QL,Zr,QN,W0t,Zj,Qpc,VnS],[30,WYe,WSA,284481608,22267976,Z8e,250224946,1539212,WWk,WNw,WX2,Z4x,ZY7,(XNm),(-197744454),(-27373440),WTh,WLo]⟩,⟨[Ya,QfL,Qh,Qa,Qj,Qk,Qf,Ql,Qg,Qm,QL,Zr,QN,W0t,Zj,Qpc,VlU,Qv],[30,WSA,284481608,22267976,Z8e,250224946,1539212,WWk,WNw,WX2,Z4x,ZY7,(XNm),(-197744454),(-27373440),WTh,WLo,WYe]⟩,⟨[Ya,Qi2,QfL,Qh,Qp,Qb,Ql,Qe,WS,Qm,QL,Qrv,QN,QA,W0t,Zj,Qpc,WFm],[2,352536,736316,21667072,3124422,476990,QKq,268648,500212,3091318,1884572,5326176,14594168,7066784,15167654,(-1824896),914988,3118489]⟩,⟨[Ya,Qi2,QfL,Qh,Qa,Qj,Qk,Qf,Ql,Qg,Qm,QL,Zr,QN,QyV,Xl,Qpc,VnQ],[30,WYe,WSA,284481608,22267976,Z8e,250224946,1539212,WWk,WNw,WX2,Z4x,ZY7,(XNm),(-188619974),9124480,WTh,WLo]⟩,⟨[Ya,Qa,Qk,Qf,Ql,Qg,QN,QyV,Xl,Qpc,QMU,Qv,QrV,QD,Zd0,Qr,Qdu,W8],[30,397629408,39824274,46979124,WWk,WNw,93938748,306262306,9124480,WTh,(-8281413),WYe,WSA,177545280,X2Q,311225454,93938748,WX2]⟩,⟨[Ya,Qh,Qa,Qb,Ql,Qg,Qe,QN,QyV,Xl,Qpc,QMU,Qv,QrV,QD,Qr,Qdu,JZ],[6,82480380,106282386,W49,Q5u,Wg3,WlQ,46975224,117627410,QzB,Q4D,(-6354195),Q3J,Q4t,ZoF,99828390,46975224,XRm]⟩,⟨[Ya,Qa,Qb,Ql,Qg,Qe,QN,QyV,Xl,Qpc,QMU,Qv,QrV,QD,Zd0,Qr,Qyr,J0],[6,106290186,W49,Q5u,Wg3,WlQ,(-3900),23669162,QzB,Q4D,(-6354195),Q3J,Q4t,ZoF,82488180,99832290,3900,46983024]⟩,⟨[Ya,Qa,Qb,Qf,Ql,Qg,Qe,QN,QyV,Xl,Qpc,QMU,Qv,QrV,QD,Qr,QmN,QcD],[15,53766081,707958,2869467,16137285,3751590,25199745,5729184,70650773,4562240,6862410,(-14450754),2644020,5522370,88772640,134992632,97371291,103100475]⟩,⟨[Ya,Qh,Qa,Qb,Ql,Qg,Qe,QN,QyV,Xl,Qpc,QMU,Qv,QrV,QD,Qr,QmN,J8],[6,82480380,106282386,W49,Q5u,Wg3,WlQ,(-17754528),(-11832094),QzB,Q4D,9828243,Q3J,Q4t,ZoF,99828390,17754528,64729752]⟩,⟨[Ya,Qa,Qb,Ql,Qe,WS,Qq,QN,QyV,Xl,Qpc,QMU,Qv,QrV,QD,QY,VF,VbC],[6,138255150,W49,Q5u,WlQ,Wg3,78492480,64982856,153642674,QzB,Q4D,(-9355467),Q3J,Q4t,ZoF,21335910,63482220,159472224]⟩,⟨[Ya,Qi2,QfL,Qh,Qp,Qb,Ql,Qe,WS,Qm,QL,Qrv,QN,QA,QyV,Xl,Qpc,Vny],[6,Q3J,Q4t,65001216,9373266,W49,Q5u,805944,Wg3,9273954,5653716,15978528,43782504,21200352,47327858,QzB,Q4D,9355467]⟩,⟨[Ya,Qi2,QfL,Qh,Qa,Qk,Ql,Qg,Qe,Qm,QL,QPA,Qrv,Zr,QN,QA,W1k,Qpc],[42,7403256,15462636,449094614,205041630,167900670,45184398,10504452,9589341,60969945,42207834,7572782,39309316,88958730,(-13238616),75188994,30750034,19214748]⟩]
private theorem Uk:FQ.allOk 17 UH=true:=by decide +kernel
private abbrev UI:List FQ.C:=[⟨[Ya,Qc,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,Qpa,QU,Qv,QrV,VoQ,Yz,XX],[15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,WLo,2644020,5522370,Xq6,6862410,Xq6]⟩,⟨[Ya,Qc,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,Qpa,QU,VoR,WPd,QB,YA,XX],[15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,WLo,Xq6,2644020,5522370,6862410,Xq6]⟩,⟨[Ya,Qc,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,Qpa,QU,VoS,WPd,XFj,Wkl,XX],[15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,WLo,Xq6,2644020,5522370,6862410,Xq6]⟩,⟨[Ya,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,QPA,QU,Qv,QrV,VtP,W1c,Ja,XX],[15,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,13686720,WLo,2644020,59391,5462979,98872227,6862410,Xq6]⟩,⟨[Ya,Qc,Qh,Qj,Qk,Qf,Ql,Qg,Qe,QdH,Qpa,QN,Way,Qv,QrV,Qpc,QD,Q6o,Jp],[6,Za3,82480380,43789418,34473482,35904452,Q5u,Wg3,WlQ,Xao,94149510,(-60738132),11598031,Q3J,Q4t,Q4D,ZoF,Xao,50062756]⟩]
private theorem Us:FQ.allOk 18 UI=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At1024x65_0:Rules53 .p 1024 ⟨17952226,17713731,-16638065,4236130,9511250,-13746780,-3593074,0,912448,50,250106,1679983,-4554459,1075819,176268,368158,457494⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.hc
  have d9:=h.q.hL
  have e0:=h.bi
  have e1:=h.cz
  have e2:=h.q.hX
  have e3:=h.q.hi
  have e4:=h.q.hv.1
  have e5:=h.pay.pole.1
  have e6:=h.q.he.2
  have e8:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨Q,S,o,c6⟩|⟨Q,S,o,c6,d4⟩|⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S,o⟩|⟨Q,S⟩
  ·exact jnp15 Ut 0 d8 e3 e0 h.so e1 e8 e5 un ue ezr erz Q S o c6
  ·exact jnp15 Ut 1 d8 e3 e0 h.so e8 e5 un ue ezr erz Q S o c6 d4
  ·rcases h.noGPay with D|⟨D,B⟩|D
   ·exact jLb fun A=>FQ.f8 Um 0 h.q.he.1 e4 h.q.hv.2 h.b0 h.so az hz.hw Q D
   ·exact jnp16 Ui 0 d8 d9 e2 e4 h.q.hr e0 e1 h.pay.floor ez ezr erz az hz.hw Q S B
   ·rcases h.zeros60 with ⟨I,l⟩|⟨I,l⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩
    ·exact jnp16 Ui 1 d8 d9 e2 e4 e0 e1 un ez ezr erz az hz.hw Q S D l
    ·exact jnp16 Ui 2 d8 d9 e2 e6 e3 e0 e1 h.limit e5 un ez ezr Q S D l
    ·exact jnp16 Ui 3 d8 d9 e2 h.q.he.1 e3 e4 h.q.hr e0 e1 h.limit ut erz Q S I a3
    ·exact jnp16 Ui 4 d8 d9 e2 e6 e3 e4 e0 e1 h.limit e5 un ezr erz Q S a3
    ·exact jnp16 Ui 5 d8 d9 e2 e4 h.q.ha e0 e1 re ut ue erz Q S I a9 a3
    ·rcases step53 p (5019) with F|F
     ·rcases h.vCases with J|⟨J,a0,b3,b7,c7,d2⟩
      ·rcases h.neg hz with N|⟨N,a2⟩;rcases step53 a (3) with V|V;exact jnp16 Ui 6 d8 d9 e2 e0 e1 h.limit ut ez Q S I a3 F J N V;exact jnp16 Ui 7 d8 d9 e2 e6 e3 e0 e1 h.limit ut erz Q S I a3 J V;exact jnp16 Ui 8 d8 d9 e2 e6 e0 e1 h.limit e5 ut ue ez Q S a3 J N
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
       exact jnp16 Ui 9 d8 d9 e2 e3 e0 e1 e5 Q S a3 F J a0 d2 ve vr
     ·exact jnp16 Ui 10 d8 d9 e2 e3 e4 e0 e1 h.limit e5 un ezr erz Q S a3 F
    ·exact jnp17 Uh 0 d8 d9 e2 e6 e0 e1 h.limit e5 h.oddLimit un ay ez ezr erz Q S a3
  ·exact jnp16 Ui 11 d8 d9 e2 e4 e0 h.pay.floor um rb ez ezr erz az hz.hw Q S o
  ·rcases h.noGPay with D|⟨D,B⟩|D;exact jLb fun A=>FQ.f8 Um 1 h.q.he.1 e4 h.q.hv.2 h.b0 h.so az hz.hw Q D;exact jnp16 Ui 12 d8 d9 e2 e4 h.q.hr e0 e1 h.pay.floor ez ezr erz az hz.hw Q S B;exact jnp16 Ui 13 d8 d9 e2 e4 e0 e1 e5 un ez ezr erz az hz.hw Q S D
  ·exact jnp15 Ut 2 d8 d9 e6 e3 h.b0 h.so e1 e8 ut uk ez kwz Q S o
  ·exact jnp15 Ut 3 d8 d9 e2 e6 e3 h.b0 h.so e8 ut uk ez kwz Q S o
  ·exact jnp15 Ut 4 d8 d9 e2 e6 e3 h.b0 h.so e1 e8 ut uk ez kwz Q S
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.hX
  have d9:=h.q.he.2
  have e0:=h.cz
  have e1:=h.q.hi
  have e2:=h.pay.pos
  have e3:=h.b0
  have e4:=h.so
  have e5:=h.pay.pole.1
  have e6:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S,o⟩|⟨Q,S⟩;rcases hf with D|D;exact jnp16 Ui 14 h.q.hL d8 d9 e1 e3 e4 e0 e2 e5 un uv uk cm hg S D;exact jnp17 Uh 1 h.q.hL d8 d9 e1 e6 h.q.ha e3 e4 e0 e2 e5 av cm hg Q S D;exact jnp16 Ui 15 h.q.hL d8 d9 e1 e3 e4 e0 e2 ut uv cm ie gr her S o;rcases hf with D|D;exact jnp16 Ui 16 d8 d9 e1 e3 e4 e0 e2 e5 un uv cm hg Q S o D;rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;rcases h.bucket hg with F|⟨F,a7⟩|⟨F,a7⟩|⟨F,a7⟩;rcases h.uCases with J|⟨J,a0,b3,b7,c7⟩;rcases step53 k (512) with N|N;exact jnp16 Ui 17 h.q.hc d8 e6 e3 e4 e0 e2 e5 ef her Q S o F J N;exact jnp16 Ui 18 h.q.hc d8 d9 e1 h.bi e0 e2 e5 her Q S o I F J N;exact jnp17 Uh 2 h.q.hc d8 d9 e1 e3 e0 e2 um hg ef Q S o D I a0 b3;exact jnp17 Uh 3 d8 d9 e1 e6 h.q.ha e3 e4 e0 e2 ut av Q S o D F a7;exact jnp17 Uh 4 d8 d9 e1 e6 h.q.ha e3 e4 e0 e2 ut av Q S o D F a7;exact jnp17 Uh 5 d8 d9 e1 e6 h.q.ha e3 e4 e0 e2 ut av Q S o D F a7;rcases step53 r (1025) with F|F;exact jLb fun A=>FQ.f5 UA 0 hg Q D l a3 F;rcases h.bucket hg with J|⟨J,a0⟩|⟨J,a0⟩|⟨J,a0⟩;rcases splitGap53 h.q.hp (by decide) (512) with N|N;exact jLb fun A=>FQ.f2 Ul 0 d9 F N;exact jnp16 Ui 19 h.q.hc d8 d9 e1 e3 e4 e0 e2 e5 Q S o I c0 J N;exact jnp17 Uh 6 d8 d9 e1 e3 e4 e0 e2 e5 Q S o D I l c0 J a0;exact jnp17 Uh 7 d8 d9 e1 e3 e4 e0 e2 e5 Q S o D I l c0 J a0;exact jnp17 Uh 8 d8 d9 e1 e3 e4 e0 e2 e5 Q S o D I l c0 J a0;exact jnp17 Uh 9 h.q.hL d8 d9 e1 h.bi e0 h.pay.floor ut uv av cm ie gr her hw Q S
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.he.2
  have d9:=h.cz
  have e0:=h.pay.pos
  have e1:=h.q.hc
  have e4:=h.pay.pole.1
  have e5:=h.q.hi
  have e6:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with K|K
  ·specialize eqn K
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨O,U⟩|⟨O,U,j,b1⟩|⟨O,U,j,b1⟩|⟨O,U,j⟩
   ·rcases nu with D|D;exact jnp18 Us 0 e1 d8 e5 e6 h.q.ha h.b0 h.so d9 e0 e4 av hg hs hL hX O U D;exact jnp17 Uh 10 e1 d8 e5 h.b0 h.so d9 e0 e4 un uv hg hs hL hX O U D
   ·rcases nu with D|D;exact jnp18 Us 1 e1 d8 e5 e6 h.q.ha h.b0 h.so d9 e0 e4 av hg hs O U j b1 D;exact jnp17 Uh 11 e1 d8 e5 h.b0 h.so d9 e0 e4 un uv hg hs O U j b1 D
   ·rcases nu with D|D;exact jnp18 Us 2 e1 d8 e5 e6 h.q.ha h.b0 h.so d9 e0 e4 av hg hs O U j b1 D;exact jnp17 Uh 12 e1 d8 e5 h.b0 h.so d9 e0 e4 un uv hg hs O U j b1 D
   ·rcases h.vCases with D|⟨D,B,s,a8,c2,d5⟩
    ·rcases step53 k (0) with I|I;rcases h.uCases with F|⟨F,a7,c3,c1,c9⟩;rcases step53 i (0) with J|J;exact jnp16 Ui 20 e1 e6 h.b0 h.so d9 e0 e4 un ue hk K O U j I J;exact jnp16 Ui 21 e1 d8 h.b0 h.so d9 e0 e4 re hk K O U j D F J;exact jnp16 Ui 22 e1 d8 h.bi d9 e0 uk hk K O U j D I F a7 c1;exact jnp16 Ui 23 e1 d8 e5 h.bi d9 e0 e4 ue hk K O U j D I
    ·have vr:=hv D
     rcases splitGap53 h.q.hp (by decide) (0) with I|I;exact jLb fun A=>FQ.f2 Ul 1 d8 vr I;exact jnp16 Ui 24 e1 d8 e5 h.b0 h.so d9 e0 e4 hs K O U j D d5 I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with D|D;exact jnp18 Us 3 d8 e5 e6 h.q.ha h.b0 h.so d9 e0 e4 av cm hs hL hX xmu K y D;exact jnp17 Uh 13 d8 e5 h.b0 h.so d9 e0 ut uv ue cm hs rv lmu xmu K y D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.he.2
  have d9:=h.cz
  have e0:=h.q.hv.1
  have e1:=h.q.hc
  have e2:=h.q.hX
  have e3:=h.q.hL
  have e4:=h.bi
  have e5:=h.b0
  have e6:=h.so
  have e7:=h.q.hi
  have e8:=h.q.hv.2
  have e9:=h.pay.pos
  have f0:=h.pay.pole.1
  have f3:=h.q.ha
  have f4:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨O,U,j,b1⟩|⟨O,U,j⟩|⟨O,U,j⟩|⟨O,U⟩|⟨O,U,j,b1⟩|⟨O,U,j⟩|⟨O,U,j,_⟩|⟨O,U⟩
   ·exact jLb fun A=>FQ.f8 Um 2 e0 e8 f3 e5 e6 hg hw high.eq O
   ·exact jLb fun A=>FQ.f8 Um 3 e0 e8 f3 e5 e6 hg hw high.eq O
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;rcases step53 r (1023) with I|I;exact jLb fun A=>FQ.f8 Um 4 e0 e8 f3 e5 e6 hg high.eq O I;rcases splitGap53 h.q.hp (by decide) (511) with F|F;exact jLb fun A=>FQ.f2 Ul 2 d8 I F;exact jLb fun A=>FQ.f7 Up 0 e0 e8 e5 e6 ie hw O F;exact jLb fun A=>FQ.f8 Um 5 e0 e8 e5 e6 hg hw high.eq O s
   ·exact jnp17 Uh 14 e1 e3 e2 d8 e7 e0 e5 e6 d9 e9 ut av hg la high.eq O U
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;rcases step53 r (819) with I|I;rcases step53 i (0) with F|F;exact jLb fun A=>FQ.f8 Um 6 e0 f3 e5 e6 hg high.eq O I F;rcases step53 r (818) with J|J;exact jLb fun A=>FQ.f8 Um 7 e0 e8 f3 e5 e6 hg high.eq O J;rcases splitGap53 (remAeps73 a) (by decide) (0) with N|N;rcases step53 k (613) with V|V;exact jLb fun A=>FQ.f6 Ur 0 e0 e8 e5 e6 O J V;exact jnp16 Ui 25 e1 d8 e8 e4 d9 e9 f0 K O U j b1 D F J V;exact jLb fun A=>FQ.f9 Uy 0 e0 e8 e5 e6 ya hg high.eq O I N;rcases h.vCases with F|⟨F,a7,c3,c1,c9,d0⟩;rcases h.highCash64 high with ⟨J,a0⟩|J|⟨J,a0,b3,b7⟩|⟨J,a0,b3,b7⟩;rcases splitGap53 h.q.hp (by decide) (409) with N|N;exact jLb fun A=>FQ.f2 Ul 3 d8 I N;exact jnp16 Ui 26 e1 d8 e7 e5 e6 d9 e9 K O U j b1 D F J N;rcases splitGap53 h.q.hp (by decide) (409) with N|N;exact jLb fun A=>FQ.f2 Ul 3 d8 I N;exact jnp17 Uh 15 e1 f4 e7 e4 d9 e9 f0 high.eq K O U j b1 D F J N;rcases splitGap53 (remAeps73 a) (by decide) (0) with N|N;exact jLb fun A=>FQ.f2 Ul 4 ay a0 N;rcases step53 r (820) with V|V;exact jnp18 Us 4 e1 d8 e0 e5 e6 d9 e9 f0 ya hg high.eq O U j b1 D N V;exact jnp16 Ui 27 e1 d8 e7 e5 e6 d9 e9 f0 K O U j b1 D F V;exact jnp17 Uh 16 e1 d8 e0 e8 e5 e6 d9 f0 h.pay.floor hg high.eq O U j b1 D b3;rcases step53 r (820) with J|J;exact jLb fun A=>FQ.f5 UA 1 hg high.eq O a7 c1 J;exact jnp17 Uh 17 e1 d8 e7 e4 d9 e9 f0 high.eq K O U j b1 D F a7 J;exact jnp17 Uh 18 e1 d8 e7 e0 e5 e6 d9 e9 um hg high.eq O U j b1 B s
   ·exact jnp17 Uh 19 e1 e3 d8 e7 e0 e5 e6 d9 e9 ut av hg la high.eq O U j
   ·exact jnp17 Uh 20 e1 e2 d8 e4 d9 f0 h.pay.floor ut av ie lm high.eq high.w2 K O U j
   ·rcases se K O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨D,B⟩|⟨D,B,s,a8⟩|⟨D,B,s,a8⟩|⟨D,B,s,a8,c2⟩|⟨D,B,s,a8,c2⟩
     ·rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;rcases splitGap53 h.q.hp (by decide) (340) with F|F;exact jLb fun A=>FQ.f6 Ur 1 d8 e0 e8 f3 hg lm F;rcases h.uCases with J|⟨J,a0,b3,b7,c7⟩;rcases step53 T (760) with N|N;rcases step53 p (3351) with V|V;rcases step53 a (1) with W|W;exact jLb fun A=>FQ.f11 US 0 e0 un ie lm high.eq K O B F N V W;rcases splitGap53 (remAeps73 a) (by decide) (0) with a1|a1;exact jLb fun A=>FQ.f2 Ul 5 ay W a1;rcases step53 k (1108) with a5|a5;exact jLb fun A=>FQ.f8 Um 8 e0 e8 ie lm high.eq K O a5;exact jnp17 Uh 21 e1 e3 e2 d8 e4 d9 un high.eq high.w5 K U eq7 B I N V a5;rcases step53 w (1366) with W|W;rcases step53 k (1108) with a1|a1;exact jLb fun A=>FQ.f8 Um 9 e0 ie lm high.eq K O F W a1;rcases step53 b (0) with a5|a5;rcases step53 i (0) with a6|a6;rcases step53 p (3406) with b4|b4;rcases step53 k (1109) with b2|b2;exact jLb fun A=>FQ.f7 Up 1 f4 lm high.eq K O a6 b2;exact jLb fun A=>FQ.f9 Uy 1 f4 un high.eq K eq7 B N W b4 b2;rcases step53 k (1109) with b2|b2;exact jLb fun A=>FQ.f7 Up 1 f4 lm high.eq K O a6 b2;exact jnp17 Uh 22 e1 e3 e2 d8 e7 f3 d9 K U eq7 B I F J N a5 b2;exact jnp17 Uh 23 e1 e3 e2 d8 d9 high.eq K U B I F J N W a1 a5 a6;exact jnp17 Uh 24 e1 e3 e2 d8 e4 d9 high.eq K U B I F J N W a1 a5;rcases splitGap53 h.q.hp (by decide) (341) with a1|a1;exact jLb fun A=>FQ.f7 Up 2 d8 e0 e8 lm high.eq K W a1;exact jnp17 Uh 25 e1 e3 e2 e4 d9 h.pay.floor ie high.eq high.w5 K O U B I J V a1;rcases step53 k (1108) with V|V;exact jLb fun A=>FQ.f8 Um 8 e0 e8 ie lm high.eq K O V;rcases step53 p (3355) with W|W;rcases step53 b (0) with a1|a1;rcases step53 i (0) with a5|a5;exact jLb fun A=>FQ.f8 Um 10 f4 h.pay.floor high.eq high.w5 K O V W a5;rcases splitGap53 h.modT (by decide) (190) with a6|a6;exact jLb fun A=>FQ.f2 Ul 6 J N a6;exact jnp17 Uh 26 e1 e3 e2 d8 d9 h.pay.floor high.eq K U eq7 I F J V a1 a5 a6;rcases splitGap53 h.modT (by decide) (190) with a5|a5;exact jLb fun A=>FQ.f2 Ul 6 J N a5;exact jnp17 Uh 27 e1 e3 e2 d8 e4 d9 h.pay.floor high.eq K U eq7 I F J V a1 a5;rcases step53 b (0) with a1|a1;rcases step53 i (0) with a5|a5;rcases splitGap53 h.modT (by decide) (190) with a6|a6;exact jLb fun A=>FQ.f2 Ul 6 J N a6;rcases step53 k (1109) with b4|b4;exact jLb fun A=>FQ.f7 Up 1 f4 lm high.eq K O a5 b4;exact jnp17 Uh 28 e1 e3 e2 d8 e7 f3 d9 h.pay.floor hg high.eq U eq7 I J a1 a6 b4;rcases splitGap53 h.modT (by decide) (190) with a6|a6;exact jLb fun A=>FQ.f2 Ul 6 J N a6;exact jnp16 Ui 28 e1 e3 e2 d8 d9 K U eq7 I F J V W a1 a5 a6;rcases splitGap53 h.modT (by decide) (190) with a5|a5;exact jLb fun A=>FQ.f2 Ul 6 J N a5;exact jnp16 Ui 29 e1 e3 e2 d8 e4 d9 K U eq7 I F J V W a1 a5;rcases splitGap53 h.q.hp (by decide) (341) with N|N;exact jLb fun A=>FQ.f6 Ur 2 d8 e0 e8 hg lm b3 N;rcases step53 T (760) with V|V;rcases splitGap53 h.modT (by decide) (189) with W|W;exact jnp17 Uh 29 e1 e3 e2 e4 d9 um ie lm high.eq high.w5 K O U B I N W;exact jLb fun A=>FQ.f2 Ul 7 J V W;rcases splitGap53 h.modT (by decide) (189) with W|W;exact jLb fun A=>FQ.f2 Ul 8 um V W;exact jnp17 Uh 30 e1 e3 e2 d8 e8 e4 d9 h.pay.floor um high.eq high.w5 K O U I N W;exact jLb fun A=>FQ.f1 UR 0 D c5
     ·rcases splitGap53 h.q.hp (by decide) (340) with I|I;exact jLb fun A=>FQ.f6 Ur 1 d8 e0 e8 f3 hg lm I;rcases h.vCases with F|⟨F,a7,c3,c1,c9,d0⟩;rcases step53 k (1109) with J|J;rcases step53 a (0) with N|N;exact jnp17 Uh 31 e1 e3 e2 e4 d9 ut lm high.eq K O U D a8 I F J N;exact jnp17 Uk 0 e1 e3 e2 e8 e4 d9 ut high.eq K O U D B s a8 F N;exact jnp17 Uk 1 e1 e3 e2 d8 e7 f3 e4 d9 ut high.eq K U eq7 D a8 F J;exact jnp17 Uk 2 e1 e3 e2 d8 e7 e4 d9 f0 high.eq high.w2 K O U a8 F a7 d0
     ·rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;rcases step53 k (1109) with F|F;exact jLb fun A=>FQ.f8 Um 11 d8 lm high.eq K O B I F;exact jnp17 Uk 3 e1 e3 e2 d8 e7 f3 e4 d9 ut high.eq K U eq7 D a8 I F;exact jLb fun A=>FQ.f6 Ur 3 d8 e7 high.w2 s I l
     ·exact jnp17 Uk 4 e1 e3 e2 d8 e4 d9 ut ie lm high.eq K O U D B s a8
     ·exact jnp17 Uk 5 e1 e3 e2 e8 e4 d9 ut ie lm high.eq K O U D B s a8
    ·exact jnp17 Uk 6 e1 e3 e2 d8 e8 e4 d9 f0 h.pay.floor ut av lm high.eq high.w2 K U ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 K with D|⟨D,B⟩|D;exact jnp17 Uk 7 e3 e2 d8 e7 e0 e5 e6 d9 e9 ut av la high.eq K a4 y D;exact jnp17 Uk 8 e2 d8 e7 e0 e5 e6 d9 e9 ut av la high.eq K a4 y D B;exact jnp17 Uk 9 e3 e2 d8 e8 e4 d9 f0 h.pay.floor ut av lm high.eq high.w2 K a4 y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 K with D|⟨D,B,s⟩|D;exact jnp17 Uk 10 e3 e2 d8 e7 e0 e5 e6 d9 e9 ut av la high.eq K a4 y D;rcases h.uCases with I|⟨I,l,a9,a3,c5⟩;rcases splitGap53 h.q.hp (by decide) (1023) with F|F;exact jLb fun A=>FQ.f6 Ur 4 d8 e0 e8 f3 lm K F;rcases h.vCases with J|⟨J,a0,b3,b7,c7,d2⟩;rcases h.highCash64 high with ⟨N,a2⟩|N|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩;rcases splitGap53 h.modT (by decide) (0) with V|V;exact jLb fun A=>FQ.f2 Ul 9 I N V;exact jnp16 Ui 30 d8 e7 e5 e6 d9 e9 K a4 y D B s I F J V;rcases h.mains60 high with ⟨V,b8⟩|⟨V,b8,c4,c8⟩|⟨V,b8,c4,c8⟩|⟨V,b8,c4,c8,d6⟩|⟨V,b8,c4,c8,d6⟩;exact jnp17 Uk 11 e7 e5 e6 d9 e9 high.eq K a4 y D B s I F J N V;rcases step53 r (2048) with W|W;exact jnp16 Ui 31 e7 e0 e4 d9 e9 f0 high.w2 K a4 y D B s I F W;exact jnp17 Uk 12 d8 e7 e4 d9 e9 f0 high.eq K a4 y D B s I J N W;rcases step53 w (4096) with W|W;exact jnp17 Uk 13 e7 e4 d9 e9 f0 high.eq K a4 y D B s I F J c4 W;exact jLb fun A=>FQ.f9 Uy 2 e0 e5 e6 high.eq K D F N b8 W;exact jLb fun A=>FQ.f7 Up 3 e0 ie lm high.eq N b8;exact jLb fun A=>FQ.f7 Up 3 e0 ie lm high.eq N b8;exact jnp17 Uk 14 e7 e4 e6 d9 e9 f0 high.eq K a4 y D B s I J a2 b9;rcases splitGap53 (remAeps73 a) (by decide) (0) with V|V;exact jLb fun A=>FQ.f2 Ul 4 ay a2 V;rcases step53 k (2048) with W|W;rcases step53 i (0) with a1|a1;exact jLb fun A=>FQ.f8 Um 12 e0 e5 e6 high.eq K D a2 W a1;exact jnp16 Uz 0 d8 e5 e6 d9 e9 f0 K a4 y D B s I F J a1;exact jnp17 Uk 15 d8 e7 e4 d9 e9 f0 high.eq K a4 y D B s I J a2 W;rcases splitGap53 h.q.hp (by decide) (1024) with N|N;exact jLb fun A=>FQ.f7 Up 4 d8 e8 high.eq high.w2 K J a0 N;exact jnp17 Uk 16 e7 e4 d9 f0 h.pay.floor ie high.eq K a4 y D B s I J a0 N;rcases splitGap53 h.q.hp (by decide) (1024) with F|F;exact jLb fun A=>FQ.f6 Ur 5 d8 e0 e8 lm K a9 F;exact jnp16 Uz 1 d8 e7 e5 e6 d9 e9 uv K a4 y D B s I l F;exact jnp17 Uk 17 e3 e2 d8 e8 e4 d9 f0 h.pay.floor ut av lm high.eq high.w2 K a4 y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp17 Uk 18 e3 e2 d8 e7 e5 d9 e9 f0 ut av cm lm la high.eq high.w2 a4 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At1024x65

section UnitLocalP64At256x65
namespace ProximityPrize.SubmissionBinaryLower
private def Yf:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18324967 WN) (.mul 17589418 QI)) (.mul (-16520460) QJ)) (.mul 4260859 QH)) (.mul 9389746 WD)) (.mul (-13650004) QF)) (.mul (-3550398) WO)) (.mul 862866 QQ)) (.mul 248347 Q8)) (.mul 1969607 Q4)) (.mul 1175326 QS)) (.mul 198474 QP)) (.mul 290045 QK)) (.mul 477100 QT)) Qn
private def Bo:FQ.R:=.eq QtR QbP
private def Yt:FQ.R:=.le Q8 (.k 1179)
private def Y4:FQ.R:=.le (.add (.k 1179) Q1) Q8
private def Yc:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18324967 WN) (.mul 17589418 QI)) (.mul (-16520460) QJ)) (.mul 4260859 QH)) (.mul 9389746 WD)) (.mul (-13650004) QF)) (.mul (-3550398) WO)) (.mul 862866 QQ)) QgU) (.mul 248347 Q8)) (.mul 1969607 Q4)) (.mul (-4526584) QS)) (.mul 1175326 QP)) (.mul 198474 QK)) (.mul 290045 QT)) (.mul 477100 Q0)) Qn
private def Yy:FQ.R:=.le ZU QbP
private def Be:FQ.R:=.le QI (.k 257)
private def Yp:FQ.R:=.le (.mul 1 QbP) Q0
private def Bf:FQ.R:=.eq Qqq ZfS
private def YQ:FQ.R:=.eq Qqq QqU
private def Bg:FQ.R:=.le QW (.k 255)
private def Bh:FQ.R:=.le Xgt Q5
private def Bi:FQ.R:=.le WN W2T
private def Bj:FQ.R:=.eq QtR QqU
private def Bk:FQ.R:=.le XKm WD
private def YR:FQ.R:=.le QH (.k 165)
private def Bl:FQ.R:=.le QW (.k 180)
private def Bm:FQ.R:=.eq QiB QSs
private def YS:FQ.R:=.le QXb WRg
private def YT:FQ.R:=.le QI (.k 277)
private def Yq:FQ.R:=.le QXb QpY
private def Yv:FQ.R:=.le QJ (.k 277)
private def YU:FQ.R:=.eq QW QoW
private def Bp:FQ.R:=.le Qid (.mul 2 (.k 255))
private def Yh:FQ.R:=.eq ZU (.mul 16 QbP)
private def Yl:FQ.R:=.le (.mul 2 Xgt) Qaq
private def Bq:FQ.R:=.le QW Qdf
private def Br:FQ.R:=.le (.add Qdf Q1) QW
private def Bs:FQ.R:=.le Q9 Qdv
private def Bt:FQ.R:=.eq Q9 QoW
private def Bu:FQ.R:=.eq QtR (.mul 16 QbP)
private def Bv:FQ.R:=.le (.mul 2 Xgt) WD
private def Bw:FQ.R:=.le (.add Qdv Q1) QF
private def Bx:FQ.R:=.eq QF QoW
private def By:FQ.R:=.eq Qqq (.mul 16 QbP)
private def YV:FQ.R:=.le Qid QqU
private def YW:FQ.R:=.le (.mul 2 ZwH) Qaq
private def Bz:FQ.R:=.eq Q3 QoW


private abbrev UU:List FQ.C:=[⟨[QbV,Vr8,Vop],[1,1,1]⟩,⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QbV,Bh,Bi],[1,1,1]⟩,⟨[QbV,Vr3,Vos],[1,1,1]⟩,⟨[Qjd,Vi,Qgx],[1,1,1]⟩,⟨[Zh,Qtw,QGC],[2,1,1]⟩]
private theorem Uq:FQ.allOk 2 UU=true:=by decide +kernel
private abbrev U1:List FQ.C:=[⟨[QM8,X94,Vm7,ZH,QmO,Be],[12,1,6,(-6),2,10]⟩,⟨[QM8,WER,Bm,ZH,QmO,Vcq],[12,(-6),1,(-6),2,10]⟩]
private theorem UB:FQ.allOk 5 U1=true:=by decide +kernel
private abbrev U2:List FQ.C:=[⟨[Qj,Qp,Qk,Qb8,Zc5,ZuA,YR],[28,12,4,4,(-1),4,12]⟩,⟨[Xo,Qk,Xe,Qi,QM9,QK8,Voy],[5,3,3,3,4,1,6]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Xo,Qk,Xe,Qi,QK8,YU,Bp],[5,3,3,3,1,(-4),6]⟩,⟨[Xo,Qk,Xe,QK8,YU,QDL,YV],[5,3,3,1,(-4),3,6]⟩]
private theorem Uv:FQ.allOk 6 U2=true:=by decide +kernel
private abbrev U3:List FQ.C:=[⟨[Qj,Qp,Qk,QcZ,Qnk,Wj5,Bj,Bk],[14,4,2,2,2,6,1,2]⟩,⟨[Qo,WwW,Qoq,WjV,YS,ZRq,YT,Zh],[4,8,28,24,9,8,36,24]⟩,⟨[Qk,Qew,WwW,Qoq,Qh,Zvz],[3,3,1,2,1,2]⟩,⟨[Xo,Xe,Qoq,Qdm,Bz,Qax,QA6,YV],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem Uw:FQ.allOk 7 U3=true:=by decide +kernel
private abbrev U4:List FQ.C:=[⟨[Qi,Qj,Qp,Qk,QcZ,WPx,WF2,Bo,WOB],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[Qj,Qp,QM,Qk,Qb8,QsO,Qf9,Qo7,Bf],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,QM,Qk,Qb8,QsO,Qf9,Qo7,Vrw],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,QM,Qk,Qb8,QsO,Qo7,YQ,Bg],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qp,Qk,Qb8,QsO,Qf9,Qo7,YQ,QpJ],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[Qj,QM,Qk,Qb8,QsO,Qo7,Zc5,ZST,Zh],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[Qj,Qp,QM,Qk,Qb8,QsO,Qo7,Zc5,VuB],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qp,Qk,Qb8,QsO,Qo7,Zc5,ZST,QpJ],[14,6,2,2,12,(-6),1,10,6]⟩,⟨[Qd4,WE4,QMW,W0w,Yq,QhH,WP,Yv],[14,4,12,8,3,6,6,12]⟩,⟨[Qj,Qk,Qb8,Qo7,Bx,By,Wfg,Vuv,Zh],[32,8,8,(-4),(-8),(-1),4,20,24]⟩]
private theorem Un:FQ.allOk 8 U4=true:=by decide +kernel
private abbrev U5:List FQ.C:=[⟨[Qj,Qp,Qk,Qb8,ZvV,QsO,Qo7,Zc5,ZST,Zvf],[14,6,2,2,6,12,(-6),1,10,6]⟩,⟨[Qj,Qk,QcZ,WaD,Bt,Bu,Bv,Qcu,QH0,Bw],[5,2,2,13,26,1,9,13,3,19]⟩]
private theorem UC:FQ.allOk 9 U5=true:=by decide +kernel




private abbrev U8:List FQ.C:=[⟨[Yf,Qc,Qa,Qb,Qf,Qd,Qg,Qe,Qi,Wm,Qz,Qu,Wr,Ql,Qv,QB],[2,1725732,8776173,1470497,601,2350652,496694,3939214,899148,10780750,898547,15620711,(-8520516),396948,580090,954200]⟩,⟨[Yf,Qc,Qa,Qb,Qf,Qg,Qe,Qi,Wm,Qz,Qu,Wr,Ql,Qv,Qa0,QH2],[2,1725732,8776173,1470497,601,496694,3939214,899148,10780750,898547,15620711,(-8520516),396948,580090,2350652,954200]⟩,⟨[Yf,Qc,Xm,Qa,Qb,Qf,Qd,Qg,Qe,Qm,WK,QC,WQ,Zuh,X5,XG],[2,1725732,396948,35177634,35870,1435228,2350652,496694,3758281,180933,11316830,27300008,13113924,4694873,580090,954200]⟩,⟨[Yf,Qc,Xm,XD,Qa,Qb,Qf,Qg,Qe,Qm,WK,QC,WQ,Zuh,Qa0,QH2],[2,1725732,396948,580090,35177634,35870,1435228,496694,3758281,180933,11316830,27300008,13113924,4694873,2350652,954200]⟩,⟨[Yf,Qc,Xm,XD,Qa,Qb,Qf,Qd,Qg,Qe,Qm,WK,QC,WQ,VbS,Vm5],[2,1725732,396948,580090,35177634,35870,1435228,2350652,496694,3758281,180933,11316830,27300008,13113924,3740673,954200]⟩]
private theorem Ux:FQ.allOk 15 U8=true:=by decide +kernel
private abbrev UV:List FQ.C:=[⟨[Yf,Qc,Xm,XD,Qj,Qw,QR,Qb,Qd,Zy,QC,Qz,Qu,WJ,QbZ,Qh1,Qbr],[36,31063176,7145064,10441620,239275034,26014942,24697348,26479764,42311736,5001278,99393998,85412194,281896604,295676824,(-87742427),17175600,3939214]⟩,⟨[Yf,Qc,Xm,XD,Qj,QR,Qb,Qd,QV,QC,Qz,Qu,WJ,QbZ,Qh1,Vw,Qbr],[108,93189528,21435192,31324860,685800330,26096368,79439292,126935208,108011012,418212666,94220064,877673102,975077854,(-283232393),51526800,5001278,11817642]⟩,⟨[Yf,Qc,Xm,XD,Qh,Qa,Qb,Qd,Wh,Qe,Qi,QC,Qz,QbZ,Qh1,Vw,Qcy],[3,2588598,595422,870135,214531,24488709,2206647,3525978,34609386,5908821,2617224,29426112,10067634,(-15262762),1431300,248347,38334591]⟩,⟨[Yf,Qc,Xm,XD,Qo,Qa,Qj,Qw,Qb,Qd,Wh,Qm,Qu,QbZ,Qh1,Qx,QeG],[4,Wim,793896,WgN,8930122,3350676,46077616,3489632,Wt6,WiF,WXX,ZA5,61046668,(-9227799),Whv,3800268,496694]⟩,⟨[Yf,Qc,Xm,XD,Qh,Qa,Qj,Qb,Qd,Wh,Qe,Qi,Qz,Qu,QbZ,Qh1,VJ],[4,Wim,793896,WgN,7448006,13284556,23255240,Wt6,WiF,Zka,ZsS,ZF6,ZF6,21311148,(-9227799),Whv,496694]⟩,⟨[Yf,Qc,Xm,XD,Qj,QR,Qb,Qd,Qe,Qm,Wm,Qz,Qu,QbZ,Qh1,X0,QeF],[4,Wim,793896,WgN,31459516,4808,Wt6,WiF,492688,7385740,3345868,2620022,46150656,(-9227799),Whv,7448006,496694]⟩,⟨[Yf,Qc,Xm,XD,Qb,Qd,Wh,Qm,QC,QbZ,Qh1,Qx,ZW,Yt,Qr,QM,Zew],[348,300277368,69068952,100935660,255971052,409013448,6281464390,1016046552,4261919002,(-1347259513),166030800,330623316,97656478,108888200,1487201078,3141071244,1531053850]⟩,⟨[Yf,Qc,Xm,XD,Qh,Qa,Qb,Qd,Wh,Qm,Qu,QbZ,Qh1,Qx,ZW,Qr,Zdy],[4,Wim,793896,WgN,50673158,1605860,Wt6,WiF,46447276,ZA5,1443388,(-9227799),Whv,3800268,496694,63195064,6711756]⟩,⟨[Yf,Qc,Xm,XD,Qh,Qb,Qd,Wh,Qe,Qm,Wm,QC,QbZ,Qh1,ZW,Qr,V6],[4,Wim,793896,WgN,32143750,Wt6,WiF,39735520,3633182,4245246,14866900,5105896,(-9227799),Whv,496694,60975944,1443388]⟩,⟨[Yf,Qc,Xm,XD,Qa,Qb,Qd,Qe,QbZ,Qh1,ZW,Yt,QY,X4,QD,VU,QaB],[60,Z9f,ZiT,ZD7,727292286,44132940,Zsm,ZiN,(-142025455),Znq,7811257,721694,991227600,624900560,350360880,779943955,1443936860]⟩,⟨[Yf,Qc,Xm,XD,Qa,Qj,Qb,Qd,Wh,Qe,Qi,Qz,Qu,QbZ,Qh1,ZW,Y4],[300,258859800,59542200,87013500,2933299252,3233840360,220664700,352597800,192320,590882100,1751708240,1751756320,2343232860,(-319588465),143130000,2404,74499292]⟩,⟨[Yf,Qc,Xm,XD,Qh,Qa,Qb,Qd,Wh,Qe,Qi,QC,Qz,Qu,QbZ,Qh1,XR],[4,Wim,793896,WgN,10835486,19830956,Wt6,WiF,34768580,ZsS,3489632,16480280,13423512,11377268,(-9227799),Whv,496694]⟩,⟨[Yf,Qc,Xm,XD,Qj,Qb,Zy,We,QaR,QC,Qz,Qu,Qck,WJ,QbZ,Qa0,QH2],[24,20708784,4763376,6961080,67601696,17653176,51507,120049800,1969607,191004442,21864918,114679229,51507,191482429,(-45364238),28207824,11450400]⟩,⟨[Yf,Qc,Xm,XD,Qj,Qb,Qd,Zy,We,QaR,QC,Qz,Qu,Qck,WJ,Wqe,Qiq],[24,20708784,4763376,6961080,67601696,17653176,28207824,51507,120049800,1969607,191004442,21864918,114679229,51507,191482429,45364238,11450400]⟩,⟨[Yc,X5,XG,Qh,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qt,WK,QiT,Qa0,ZQ9,Xi],[1,198474,290045,13649954,10030747,6998383,906449,1641998,1175326,248347,1969607,2954085,2885263,862866,11298974,477100,7481346]⟩,⟨[Yc,X5,XG,Qh,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qt,QiT,Qa0,Yy,Qc8,Xi],[12,WtC,Wuo,163799448,28040548,3193232,Z3B,Wuf,Wsz,WBq,Zmy,ZNE,Zie,158669792,Znl,Wvm,WSl]⟩,⟨[Yc,XG,Qh,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qt,QiT,Qa0,QpA,Qv,Qc8,Xi],[12,Wuo,163799448,28040548,3193232,Z3B,Wuf,Wsz,WBq,Zmy,ZNE,Zie,158669792,Znl,WtC,Wvm,WSl]⟩,⟨[Yc,Qc,XG,Qa,Qk,Ql,Qg,Qe,XY,QwA,QpA,Qv,Qc8,Qr,Qak,QD,Zv9],[1,862866,290045,2703755,3169754,1175326,248347,1969607,3905303,9744651,(-1065052),198474,477100,899248,4526584,5839348,7809955]⟩,⟨[Yc,Qc,XG,Qh,Qa,Qb,Ql,Qg,Qe,QwA,QpA,Qv,Qc8,Qr,Qak,QD,WOF],[2,1725732,580090,15621212,35178836,1471098,2350652,496694,3939214,ZA5,1775199,396948,954200,33040920,9053168,ZA5,15622514]⟩,⟨[Yc,Qc,XG,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QpA,Qv,Qc8,QY,QD,Qak,Wqb],[12,Zie,Wuo,XAA,ZY0,Z3B,Wuf,Wsz,WBq,Zmy,Znl,WtC,Wvm,73265408,ZNE,54319008,WSl]⟩,⟨[Yc,Qc,Qj,Qk,Qf,Ql,Qg,Qe,Qi,Wm,Qy,Qak,QRT,QRQ,QZN,Qb2,Zh],[1,862866,14721964,7075057,7810606,1175326,248347,1969607,7810606,13649954,(-4260208),4526584,198474,290045,477100,15620561,18756805]⟩,⟨[Yc,Qc,Qh,Qk,Qf,Ql,Qg,Qe,Q6,QU,Qak,QRT,QRQ,QZN,Qr,QD,XM],[6,5177196,31241122,8369283,12782577,7051956,1490082,11817642,50658602,Znl,27159504,1190844,1740270,2862600,36632704,35036088,63082260]⟩,⟨[Yc,Qc,Qh,Qb,Ql,Qg,WK,Qy,Qak,QRT,QRQ,QZN,Qr,Qb2,Qaj,W8,WFl],[1,862866,13649954,735549,1175326,248347,11750070,3550398,4526584,198474,290045,477100,16520460,3938813,5910722,1969607,5839348]⟩,⟨[Yc,Qc,Qh,Qa,Qb,Ql,Qg,Qe,Wm,Qy,Qak,QRT,QRQ,QZN,Qr,Qe0],[1,862866,7810606,11750070,735549,1175326,248347,1969607,5839348,3550398,4526584,198474,290045,477100,16520460,7811257]⟩,⟨[Yc,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QU,Qak,QRT,QRQ,QZN,QY,QD,VZ],[6,5177196,31241122,63082260,8369283,12782577,7051956,1490082,11817642,Znl,27159504,1190844,1740270,2862600,36632704,35036088,50658602]⟩,⟨[Yc,Qc,X5,Qh,Qp,Qb,Ql,Qg,Qe,Qak,Qj4,QB,QqJ,XM,ZuA,QD,ZQR],[2,1725732,396948,27299908,33040920,1471098,2350652,496694,3939214,9053168,1775199,580090,954200,68219756,ZA5,ZA5,15622514]⟩,⟨[Yc,Qc,X5,Qh,Qa,Qk,Qf,Ql,Qg,Qak,Qj4,QB,QqJ,Qr,QD,W8,QNc],[12,Zie,WtC,XAA,ZY0,Z3B,Wuf,Wsz,WBq,54319008,Znl,Wuo,Wvm,73265408,ZNE,Zmy,WSl]⟩,⟨[Yc,Qc,X5,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qak,Qj4,QB,QqJ,Qr,QD,WOH],[12,Zie,WtC,163799448,ZY0,Z3B,Wuf,Wsz,WBq,Zmy,54319008,Znl,Wuo,Wvm,73265408,ZNE,WSl]⟩,⟨[Yc,Qh,Qa,Qk,Qf,Ql,Qg,QrS,Xl,QnU,Yh,Qv,QrW,Yl,Qr,QD,Qki],[12,XAA,ZY0,Z3B,Wuf,Wsz,WBq,47416080,Wim,Wvm,Znl,WtC,Wuo,WSl,73265408,22801608,Zmy]⟩,⟨[Yc,Qa,Qj,Qb,Ql,Qg,Qe,QA,QrS,Xl,QnU,Yh,Qv,QrW,Yl,QD,Bq],[4,39112644,58898272,Wt6,WiF,993388,ZsS,Wuf,15805360,1150488,Whv,(-4260859),793896,WgN,54599816,ZF6,62487452]⟩,⟨[Yc,Qh,Qk,Qf,Ql,Qg,Qe,QrS,Xl,QnU,Yh,Qv,QrW,Yl,Qr,QD,XM],[12,XAA,Z3B,Wuf,Wsz,WBq,Zmy,47416080,Wim,Wvm,Znl,WtC,Wuo,WSl,73265408,ZNE,ZY0]⟩,⟨[Yc,Qh,Qa,Qk,Qf,Ql,Qg,We,QrS,Xl,QnU,Yh,Qv,QrW,Qr,W8,YW],[12,XAA,ZY0,Z3B,Wuf,Wsz,WBq,ZNE,47416080,Wim,Wvm,Znl,WtC,Wuo,73265408,Zmy,WSl]⟩]
private theorem Uj:FQ.allOk 16 UV=true:=by decide +kernel


private abbrev UX:List FQ.C:=[⟨[Yc,X5,XG,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,QiT,Qa0,V9,ZQ9,QaI],[60,ZiT,ZD7,ZOP,ZIs,ZDg,ZEG,Z3h,Z4z,Zsm,Zka,ZiN,Wse,Z9f,388080144,36232287,Znq,303951612]⟩,⟨[Yc,X5,XG,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,QiT,Qa0,Yy,Qc8,QaI],[60,ZiT,ZD7,ZOP,ZIs,ZDg,ZEG,Z3h,Z4z,Zsm,Zka,ZiN,Wse,Z9f,388080144,64858287,Znq,303951612]⟩,⟨[Yc,Qc,XG,Qh,Qa,Qk,Ql,Qg,We,Qa0,XY,QpA,Qv,Qc8,QaI,Qr,W8,Qfr],[28,24160248,8121260,296351264,169709284,65252076,32909128,6953716,163501744,122604840,WZJ,13097711,5557272,13358800,124674596,119183088,55148996,124674596]⟩,⟨[Yc,XG,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,QpA,Qv,Qc8,QaI,QMV,Zj],[60,ZD7,ZOP,ZIs,ZDg,ZEG,Z3h,Z4z,Zsm,Zka,ZiN,Wse,64858287,ZiT,Znq,303951612,(-388080144),(-51771960)]⟩,⟨[Yc,XG,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,QpA,Qv,Qc8,QaI,QrS,Xl],[60,ZD7,ZOP,ZIs,ZDg,ZEG,Z3h,Z4z,Zsm,Zka,ZiN,Wse,64858287,ZiT,Znq,303951612,(-370822824),17257320]⟩,⟨[Yc,XG,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,QpA,Qv,Qc8,QaI,Q2I,QNi],[60,ZD7,ZOP,ZIs,ZDg,ZEG,Z3h,Z4z,Zsm,Zka,ZiN,Wse,64858287,ZiT,Znq,303951612,336308184,Z9f]⟩,⟨[Yc,XG,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QpA,Qv,Qc8,QaI,QY,VF,QD,QMV,Zj],[20,Zbc,272999080,108956996,71136468,WZJ,W7p,WXX,39392140,ZFD,W9G,ZcP,WSl,(-12980592),(Zzm),Wse,(-129360048),(-17257320)]⟩,⟨[Yc,XG,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QpA,Qv,Qc8,QaI,QY,VF,QD,QrS,Xl],[20,Zbc,272999080,108956996,71136468,WZJ,W7p,WXX,39392140,ZFD,W9G,ZcP,WSl,(-12980592),(Zzm),Wse,(-123607608),5752440]⟩,⟨[Yc,XG,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QpA,Qv,Qc8,QaI,QY,VF,QD,Q2I,QNi],[20,Zbc,272999080,108956996,71136468,WZJ,W7p,WXX,39392140,ZFD,W9G,ZcP,WSl,(-12980592),(Zzm),Wse,112102728,17257320]⟩,⟨[Yc,X5,XG,Qh,Qa,Qb,Ql,Qe,WS,Qt,QL,QiT,Qq,VW,QwA,ZJ,QH8,Qc8],[4,793896,WgN,93588684,84273868,Wt6,WiF,ZsS,993388,20377228,993388,Wim,44711224,14654872,4728968,43165684,6247635,Whv]⟩,⟨[Yc,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qi,Qt,Qa0,Qy,Qv,QrW,WPO,Qm6,Vr],[6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,1190844,1740270,25329301,2862600,25329301]⟩,⟨[Yc,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qi,Qt,Qa0,Qy,WPP,QtE,QB,Yp,Vr],[6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,25329301,1190844,1740270,2862600,25329301]⟩,⟨[Yc,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qi,Qt,Qa0,Qy,Zey,QtE,Q2w,QZN,Vr],[6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,25329301,1190844,1740270,2862600,25329301]⟩,⟨[Yc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qm,Wm,QiT,Qy,Ww,ZSt,Wky,QEV,VmS,Vr],[6,66870102,30740010,11209220,15622514,7051956,1490082,1814409,10003233,15029622,5177196,5679874,18316352,1190844,1740270,12642948,2862600,8656314]⟩,⟨[Yc,Qc,X5,XG,Qh,Qa,Qj,Qk,Ql,Qg,Qe,Qm,QL,Qa0,Zr,QN,Qua,QvZ],[20,17257320,W9G,Zbc,187151632,23109548,28450348,156983916,W7p,WXX,4203294,35188846,15469756,112102728,WZJ,(Zzm),ZFD,ZcP]⟩,⟨[Yc,Qc,Qh,Qa,Qj,Qk,Ql,Qg,Qe,Qm,QL,Qa0,Zr,QN,WeJ,Qv,QrW,QnU],[20,17257320,187151632,23109548,28450348,156983916,W7p,WXX,4203294,35188846,15469756,112102728,WZJ,(Zzm),ZFD,W9G,Zbc,ZcP]⟩,⟨[Yc,Qc,X5,Qa,Qb,Ql,Qg,Qe,QN,Qak,Qj4,QB,QqJ,ZQS,Qr,QD,Qdu,QNc],[4,Wim,793896,70357672,Wt6,WiF,993388,ZsS,Wuf,80596392,(-4260859),WgN,Whv,31247632,66081840,ZF6,Wuf,54599816]⟩,⟨[Yc,Qc,X5,Qh,Qa,Qj,Qk,Qf,Ql,Qe,WS,Qa0,QN,Qj4,QB,QqJ,QD,Qyr],[4,Wim,793896,266174716,332544,167288128,81971332,84913528,WiF,ZsS,993388,192475176,(-105290756),36209129,WgN,Whv,ZF6,106284144]⟩,⟨[Yc,Qc,X5,Qh,Qa,Qj,Qk,Qf,Ql,Qg,We,Qa0,QN,Qj4,QB,QqJ,W8,Qfr],[20,17257320,W9G,272999080,108956996,12980592,71136468,WZJ,W7p,WXX,Wse,112102728,(Zzm),ZFD,Zbc,ZcP,39392140,WSl]⟩,⟨[Yc,Qc,X5,Qh,Qa,Qb,Ql,Qg,Qe,QN,Qak,Qj4,QB,QqJ,QY,VF,QD,WOH],[4,Wim,793896,54599816,70357672,Wt6,WiF,993388,ZsS,Wuf,80596392,(-4260859),WgN,Whv,66081840,Wuf,ZF6,WZJ]⟩,⟨[Yc,Qc,XG,Qh,Qb,Ql,Qe,WS,Qm,QL,Qq,Qrv,QN,QA,Qak,QfJ,Qv,QqJ],[12,Zie,Wuo,147846560,8826588,Wsz,5106903,WBq,18528381,11005138,18834094,31806818,87395480,42101572,101882696,(-18742905),WtC,Wvm]⟩,⟨[Yc,Qc,X5,XG,Qh,Qb,Ql,WS,Qt,QL,Qq,Qrv,QN,QA,Qak,QjX,Qc8,Qdo],[324,279568584,64305576,93974580,3696416070,238317876,380805624,45011502,655204074,294071806,966341656,1470234550,4338907976,859252876,4263490968,789681843,154580400,35452926]⟩,⟨[Yc,Qc,X5,XG,Qh,Ql,Qm,QN,Qak,QjX,Qc8,Qx,Qbo,VN,QUj,Qr,WP,XM],[4,Wim,793896,WgN,41176304,WiF,ZA5,28039864,74186064,9227799,Whv,3800268,23072924,496694,36496436,66081840,Wt6,52438720]⟩,⟨[Yc,Qc,X5,XG,Qh,Qb,Ql,Qm,QN,Qak,QjX,Qc8,Qx,Qbo,VN,QUj,Qr,Qa3],[4,Wim,793896,WgN,41176304,52438720,WiF,ZA5,28039864,74186064,9227799,Whv,3800268,23072924,496694,36496436,66081840,49496524]⟩,⟨[Yc,Qc,X5,XG,Qh,Qa,QO,Qb,Ql,Qm,QN,Qak,Qc8,Qx,QcD,VN,Qr,QK6],[6,5177196,1190844,1740270,50006908,42351970,18040838,4413294,7051956,17518044,5355980,37871464,2862600,5700402,15946408,745041,83176352,55366794]⟩,⟨[Yc,Qc,X5,XG,Qh,Qa,Qb,Ql,Qe,QN,QA,Qak,QjX,Qc8,VN,QY,VF,QD],[12,Zie,WtC,Wuo,163799448,42774364,8826588,Wsz,Zmy,47623156,105715208,149565320,27683397,Wvm,1490082,(-224615312),32722336,ZNE]⟩,⟨[Yc,Qc,X5,XG,Qh,Qa,QO,Qb,Ql,Qm,QN,Qak,Qc8,Qxe,Qx,Qcf,Qr,QK6],[4,Wim,793896,WgN,74467576,69364284,1744816,Wt6,WiF,ZA5,(-6711756),4682824,Whv,7711807,3800268,496694,76015720,67758424]⟩,⟨[Yc,Qc,X5,XG,Qh,Qb,Ql,Qm,Qq,Qrv,QN,Qak,QjX,Qc8,Qx,Qbt,Qbm,Qb7],[12,Zie,WtC,Wuo,78439592,8826588,Wsz,35036088,195395548,112728392,312815460,229036360,42584217,Wvm,11400804,40270536,2849972,WBq]⟩,⟨[Yc,Qc,X5,XG,Qh,Qb,Ql,Qe,WS,Qm,QL,Qq,Qrv,QN,QA,Qak,Qc8,Q6s],[12,Zie,WtC,Wuo,147846560,8826588,Wsz,5106903,WBq,18528381,11005138,18834094,31806818,87395480,42101572,101882696,Wvm,18742905]⟩,⟨[Yc,X5,XG,Qh,Qa,Qj,Qk,Ql,Qg,Qe,Qm,QL,Zr,QN,QMV,Zj,QnU,XeM],[20,W9G,Zbc,187151632,23109548,28450348,156983916,W7p,WXX,4203294,35188846,15469756,WZJ,(Zzm),(-129360048),(-17257320),ZcP,ZFD]⟩,⟨[Yc,XG,Qh,Qa,Qj,Qk,Ql,Qg,Qe,Qm,QL,Zr,QN,QMV,Zj,QnU,Xdn,Qv],[20,Zbc,187151632,23109548,28450348,156983916,W7p,WXX,4203294,35188846,15469756,WZJ,(Zzm),(-129360048),(-17257320),ZcP,ZFD,W9G]⟩,⟨[Yc,X5,XG,Qh,Qb,Ql,Qe,WS,Qm,QL,Qq,Qrv,QN,QA,QMV,Zj,QnU,QUh],[12,WtC,Wuo,147846560,8826588,Wsz,5106903,WBq,18528381,11005138,18834094,31806818,87395480,42101572,91528304,(-10354392),Wvm,18742905]⟩]
private theorem Ug:FQ.allOk 17 UX=true:=by decide +kernel
private abbrev UY:List FQ.C:=[⟨[Yc,X5,XG,Qh,Qa,Qj,Qk,Ql,Qg,Qe,Qm,QL,Zr,QN,QrS,Xl,QnU,XeK],[20,W9G,Zbc,187151632,23109548,28450348,156983916,W7p,WXX,4203294,35188846,15469756,WZJ,(Zzm),(-123607608),5752440,ZcP,ZFD]⟩,⟨[Yc,Qa,Qk,Qf,Ql,Qg,QN,QrS,Xl,QnU,Yh,Qv,QrW,Yl,Qr,QD,Qdu,W8],[20,272756444,16536652,31247632,W7p,WXX,XAA,203991288,5752440,ZcP,(-5680479),W9G,Zbc,272999080,205418672,Wse,XAA,39392140]⟩,⟨[Yc,Qh,Qa,Qb,Ql,Qg,Qe,QN,QrS,Xl,QnU,Yh,Qv,QrW,Qr,QD,Qdu,Br],[4,54599816,70357672,Wt6,WiF,993388,ZsS,Wuf,78295416,1150488,Whv,(-4260859),793896,WgN,66081840,ZF6,Wuf,WZJ]⟩,⟨[Yc,Qa,Qb,Ql,Qg,Qe,QN,QrS,Xl,QnU,Yh,Qv,QrW,Yl,Qr,QD,Qyr,Bs],[4,70362880,Wt6,WiF,993388,ZsS,(-2604),15800152,1150488,Whv,(-4260859),793896,WgN,54605024,66084444,ZF6,2604,31250236]⟩,⟨[Yc,Qa,Qb,Qf,Ql,Qg,Qe,QN,QrS,Xl,QnU,Yh,Qv,QrW,Qr,QD,QmN,QcD],[20,70893832,10763256,3947724,W7p,WXX,39392140,7882428,94791656,5752440,ZcP,(-19330433),W9G,Zbc,178118764,Wse,128617112,136499540]⟩,⟨[Yc,Qh,Qa,Qb,Ql,Qg,Qe,QN,QrS,Xl,QnU,Yh,Qv,QrW,Qr,QD,QmN,VmK],[1,13649954,17589418,735549,1175326,248347,1969607,(-2919674),(-1888008),287622,477100,1617518,198474,290045,16520460,5839348,2919674,10730931]⟩,⟨[Yc,Qa,Qb,Ql,Qe,WS,Qq,QN,QrS,Xl,QnU,Yh,Qv,QrW,QY,VF,QD,YW],[4,91671424,Wt6,WiF,ZsS,993388,52108780,43165684,102136728,1150488,Whv,(-6247635),793896,WgN,13973060,42172296,ZF6,105715208]⟩,⟨[Yc,X5,XG,Qh,Qb,Ql,Qe,WS,Qm,QL,Qq,Qrv,QN,QA,QrS,Xl,QnU,Xeq],[12,WtC,Wuo,147846560,8826588,Wsz,5106903,WBq,18528381,11005138,18834094,31806818,87395480,42101572,94979768,Wim,Wvm,18742905]⟩,⟨[Yc,X5,XG,Qh,Qa,Qk,Ql,Qg,Qe,Qm,QL,QiT,Qrv,Zr,QN,QA,QNi,QnU],[42,8335908,12181890,445017724,221598150,148063020,49363692,10430574,21629574,61093920,41021592,6721876,38802305,89478039,(-14092716),73731393,29518496,20038200]⟩]
private theorem Uo:FQ.allOk 17 UY=true:=by decide +kernel


private abbrev U0:List FQ.C:=[⟨[Yc,Qc,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,Qa0,Qy,Qv,QrW,WPR,Qm6,XX],[60,Z9f,ZOP,ZIs,ZDg,ZEG,Z3h,Z4z,Zsm,Zka,ZiN,Wse,336308184,259433148,ZiT,ZD7,XB3,Znq,XB3]⟩,⟨[Yc,Qc,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,Qa0,Qy,WPS,QtE,QB,Yp,XX],[60,Z9f,ZOP,ZIs,ZDg,ZEG,Z3h,Z4z,Zsm,Zka,ZiN,Wse,336308184,259433148,XB3,ZiT,ZD7,Znq,XB3]⟩,⟨[Yc,Qc,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,Qa0,Qy,W1G,QtE,Q2w,QZN,XX],[60,Z9f,ZOP,ZIs,ZDg,ZEG,Z3h,Z4z,Zsm,Zka,ZiN,Wse,336308184,259433148,XB3,ZiT,ZD7,Znq,XB3]⟩,⟨[Yc,Qh,Qa,Qj,QO,Qk,Qf,Ql,Qg,Qe,QL,QiT,QU,QrW,ZSu,WfA,QEV,VmT,XX],[60,ZOP,ZIs,ZDg,ZEG,83692830,127825770,Zsm,Zka,ZiN,Wse,Z9f,129716574,10575237,ZiT,6827463,388080144,Znq,XB3]⟩,⟨[Yc,Qc,X5,Qh,Qj,Qk,Qf,Ql,Qg,Qe,QdH,Qa0,QN,Qj4,QB,QqJ,QD,Q6o,Bl],[12,Zie,WtC,163799448,94953952,64473280,73299868,Wsz,WBq,Zmy,ZY0,198010032,(-126164520),23867357,Wuo,Wvm,ZNE,ZY0,108956996]⟩]
private theorem Uu:FQ.allOk 18 U0=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At256x65_0:Rules53 .p 256 ⟨18324967,17589418,-16520460,4260859,9389746,-13650004,-3550398,0,862866,50,248347,1969607,-4526584,1175326,198474,290045,477100⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.hc
  have d9:=h.bi
  have e0:=h.q.hL
  have e1:=h.cz
  have e2:=h.q.hX
  have e3:=h.q.hi
  have e4:=h.pay.pole.1
  have e5:=h.q.hv.1
  have e7:=h.pay.pos
  have e8:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨Q,S,o,c6⟩|⟨Q,S,o,c6,d4⟩|⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S,o⟩|⟨Q,S⟩
  ·exact jnp15 Ux 0 d8 e3 d9 h.so e1 e7 e4 un ue ezr erz Q S o c6
  ·exact jnp15 Ux 1 d8 e3 d9 h.so e7 e4 un ue ezr erz Q S o c6 d4
  ·rcases h.noGPay with D|⟨D,B⟩|D
   ·exact jLb fun A=>FQ.f8 Un 0 h.q.he.1 e5 h.q.hv.2 h.b0 h.so az hz.hw Q D
   ·exact jnp16 Uj 0 d8 e0 e2 e5 h.q.hr h.q.ha d9 e1 h.pay.floor ez ezr erz hz.hw Q S B
   ·rcases h.zeros60 with ⟨I,l⟩|⟨I,l⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩
    ·exact jnp16 Uj 1 d8 e0 e2 e5 h.q.ha d9 e1 av ez ezr erz hz.hw Q S D l
    ·exact jnp16 Uj 2 d8 e0 e2 e8 e3 d9 e1 h.limit e4 un ez ezr Q S D l
    ·exact jnp16 Uj 3 d8 e0 e2 h.q.he.1 e3 e5 h.q.hr d9 e1 h.limit ut erz Q S I a3
    ·exact jnp16 Uj 4 d8 e0 e2 e8 e3 e5 d9 e1 h.limit e4 un ezr erz Q S a3
    ·exact jnp16 Uj 5 d8 e0 e2 e5 h.q.ha d9 e1 e4 ut ue ezr erz Q S a9 a3
    ·rcases step53 p (1179) with F|F
     ·rcases h.vCases with J|⟨J,a0,b3,b7,c7,d2⟩
      ·rcases h.neg hz with N|⟨N,a2⟩;rcases step53 a (3) with V|V;exact jnp16 Uj 6 d8 e0 e2 d9 e1 h.limit ut ez Q S I a3 F J N V;exact jnp16 Uj 7 d8 e0 e2 e8 e3 d9 e1 h.limit ut erz Q S I a3 J V;exact jnp16 Uj 8 d8 e0 e2 e8 d9 e1 h.limit e4 ut ue ez Q S a3 J N
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
       exact jnp16 Uj 9 d8 e0 e2 e3 d9 e1 e4 Q S a3 F J a0 d2 ve vr
     ·exact jnp16 Uj 10 d8 e0 e2 e3 e5 d9 e1 h.limit e4 un ezr erz Q S a3 F
    ·exact jnp16 Uj 11 d8 e0 e2 e8 e3 d9 e1 h.limit e4 un ez ezr erz Q S a3
  ·exact jnp16 Uj 12 d8 e0 e2 e5 d9 h.pay.floor um rb ez ezr erz az hz.hw Q S o
  ·exact jnp16 Uj 13 d8 e0 e2 e5 d9 e1 h.pay.floor um rb ez ezr erz az hz.hw Q S
  ·exact jnp15 Ux 2 d8 e0 e3 d9 h.so e1 e7 e4 ut uk ez kwz Q S o
  ·exact jnp15 Ux 3 d8 e0 e2 e3 d9 h.so e7 e4 ut uk ez kwz Q S o
  ·exact jnp15 Ux 4 d8 e0 e2 e3 d9 h.so e1 e7 e4 ut uk ez kwz Q S
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.hX
  have d9:=h.q.he.2
  have e0:=h.q.hi
  have e1:=h.cz
  have e2:=h.pay.pos
  have e3:=h.pay.pole.1
  have e4:=h.b0
  have e5:=h.so
  have e7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S,o⟩|⟨Q,S⟩;rcases hf with D|D;exact jnp16 Uj 14 h.q.hL d8 d9 e0 h.q.hv.2 e4 e5 e1 e2 e3 uv uk cm hg S D;exact jnp17 Ug 0 h.q.hL d8 d9 e0 e7 h.q.ha e4 e5 e1 e2 e3 av cm hg Q S D;rcases hf with D|D;exact jnp16 Uj 15 h.q.hL d8 d9 e0 h.q.hv.2 e4 e5 e1 e2 e3 uv cm hg S o D;exact jnp17 Ug 1 h.q.hL d8 d9 e0 e7 h.q.ha e4 e5 e1 e2 e3 av cm hg S o D;rcases hf with D|D;exact jnp16 Uj 16 d8 d9 e0 h.q.hv.2 e4 e5 e1 e2 e3 uv cm hg Q S o D;rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;rcases h.bucket hg with F|⟨F,a7⟩|⟨F,a7⟩|⟨F,a7⟩;rcases h.uCases with J|⟨J,a0,b3,b7,c7⟩;rcases step53 k (128) with N|N;exact jnp16 Uj 17 h.q.hc d8 e0 e4 e1 e2 e3 ef her Q S o I F J N;exact jnp16 Uj 18 h.q.hc d8 d9 e0 h.bi e1 e2 e3 her Q S o I F J N;exact jnp17 Ug 2 h.q.hc d8 d9 e0 e4 e1 e2 um hg ef Q S o D I a0 b3;exact jnp17 Ug 3 d8 d9 e0 e7 h.q.ha e4 e5 e1 e2 e3 av Q S o D F a7;exact jnp17 Ug 4 d8 d9 e0 e7 h.q.ha e4 e5 e1 e2 e3 av Q S o D F a7;exact jnp17 Ug 5 d8 d9 e0 e7 h.q.ha e4 e5 e1 e2 e3 av Q S o D F a7;rcases step53 r (257) with F|F;exact jLb fun A=>FQ.f5 UB 0 hg Q D l a3 F;rcases h.bucket hg with J|⟨J,a0⟩|⟨J,a0⟩|⟨J,a0⟩;rcases splitGap53 h.q.hp (by decide) (128) with N|N;exact jLb fun A=>FQ.f2 Uq 0 d9 F N;exact jnp16 Uj 19 h.q.hc d8 d9 e0 e4 e5 e1 e2 e3 Q S o I c0 J N;exact jnp17 Ug 6 d8 d9 e0 e4 e5 e1 e2 e3 Q S o D I l c0 J a0;exact jnp17 Ug 7 d8 d9 e0 e4 e5 e1 e2 e3 Q S o D I l c0 J a0;exact jnp17 Ug 8 d8 d9 e0 e4 e5 e1 e2 e3 Q S o D I l c0 J a0;exact jnp17 Ug 9 h.q.hL d8 d9 e0 h.bi e1 e3 h.pay.floor uv av cm ie gr her hw Q S
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.he.2
  have d9:=h.cz
  have e0:=h.pay.pos
  have e1:=h.pay.pole.1
  have e2:=h.q.hc
  have e5:=h.q.hi
  have e6:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with K|K
  ·specialize eqn K
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨O,U⟩|⟨O,U,j,b1⟩|⟨O,U,j,b1⟩|⟨O,U,j⟩
   ·rcases nu with D|D;exact jnp18 Uu 0 e2 d8 e5 e6 h.q.ha h.b0 h.so d9 e0 e1 av hg hk hL hX O U D;exact jnp17 Ug 10 e2 d8 e5 h.b0 h.so d9 e0 e1 un uv hg hk hL hX O U D
   ·rcases nu with D|D;exact jnp18 Uu 1 e2 d8 e5 e6 h.q.ha h.b0 h.so d9 e0 e1 av hg hk O U j b1 D;exact jnp17 Ug 11 e2 d8 e5 h.b0 h.so d9 e0 e1 un uv hg hk O U j b1 D
   ·rcases nu with D|D;exact jnp18 Uu 2 e2 d8 e5 e6 h.q.ha h.b0 h.so d9 e0 e1 av hg hk O U j b1 D;exact jnp17 Ug 12 e2 d8 e5 h.b0 h.so d9 e0 e1 un uv hg hk O U j b1 D
   ·rcases h.vCases with D|⟨D,B,s,a8,c2,d5⟩
    ·rcases step53 k (0) with I|I;rcases h.uCases with F|⟨F,a7,c3,c1,c9⟩;rcases step53 i (0) with J|J;exact jnp16 Uj 20 e2 e6 h.b0 h.so d9 e0 e1 un ue hk K O U j I J;exact jnp16 Uj 21 e2 d8 h.b0 h.so d9 e0 e1 re hs K O U j D F J;exact jnp16 Uj 22 e2 d8 h.bi d9 e0 uk hk K O U j D I F a7 c1;exact jnp16 Uj 23 e2 d8 e5 h.bi d9 e0 e1 ue hk K O U j D I
    ·have vr:=hv D
     rcases splitGap53 h.q.hp (by decide) (0) with I|I;exact jLb fun A=>FQ.f2 Uq 1 d8 vr I;exact jnp16 Uj 24 e2 d8 e5 h.b0 h.so d9 e0 e1 hs K O U j D d5 I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with D|D;exact jnp18 Uu 3 d8 e5 e6 h.q.ha h.b0 h.so d9 e0 e1 av cm hs hX lmu xmu K y D;exact jnp17 Ug 13 d8 e5 h.b0 h.so d9 e0 e1 ut ue cm hk rv lmu xmu K y D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.he.2
  have d9:=h.cz
  have e0:=h.b0
  have e1:=h.q.hv.1
  have e2:=h.q.hi
  have e3:=h.pay.pole.1
  have e4:=h.q.hL
  have e5:=h.so
  have e6:=h.pay.pos
  have e7:=h.q.hc
  have e8:=h.bi
  have e9:=h.q.hX
  have f0:=h.q.hv.2
  have f3:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨O,U,j,b1⟩|⟨O,U,j⟩|⟨O,U,j⟩|⟨O,U⟩|⟨O,U,j,b1⟩|⟨O,U,j⟩|⟨O,U,j,_⟩|⟨O,U⟩
   ·exact jLb fun A=>FQ.f8 Un 1 e1 f0 f3 e0 e5 hg hw high.eq O
   ·exact jLb fun A=>FQ.f8 Un 2 e1 f0 f3 e0 e5 hg hw high.eq O
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;rcases step53 r (255) with I|I;exact jLb fun A=>FQ.f8 Un 3 e1 f0 f3 e0 e5 hg high.eq O I;rcases splitGap53 h.q.hp (by decide) (127) with F|F;exact jLb fun A=>FQ.f2 Uq 2 d8 I F;exact jLb fun A=>FQ.f7 Uw 0 e1 f0 e0 e5 ie hw O F;exact jLb fun A=>FQ.f8 Un 4 e1 f0 e0 e5 hg hw high.eq O s
   ·exact jnp17 Ug 14 e7 e4 e9 d8 e2 e1 e0 d9 e6 e3 ut av hg la high.eq O U
   ·exact jnp17 Ug 15 e7 d8 e2 e1 e0 d9 e6 e3 ut av hg la high.eq O U j b1
   ·rcases step53 r (179) with D|D;rcases step53 i (0) with I|I;exact jLb fun A=>FQ.f8 Un 5 e1 f3 e0 e5 hg high.eq O D I;rcases step53 r (178) with F|F;exact jLb fun A=>FQ.f8 Un 6 e1 f0 f3 e0 e5 hg high.eq O F;rcases h.uCases with J|⟨J,a0,b3,b7,c7⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with N|N;rcases step53 k (165) with V|V;exact jLb fun A=>FQ.f6 Uv 0 e1 f0 e0 e5 O F V;exact jnp16 Uj 25 e7 e4 d8 f0 e8 d9 e6 e3 K O U j I F J V;exact jLb fun A=>FQ.f9 UC 0 e1 f0 e0 e5 ya hg high.eq O D N;exact jLb fun A=>FQ.f8 Un 7 e1 f0 e0 e5 hg high.eq O D b3;rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;rcases h.uCases with F|⟨F,a7,c3,c1,c9⟩;rcases h.highCash64 high with ⟨J,a0⟩|J|⟨J,a0,b3,b7⟩|⟨J,a0,b3,b7⟩;rcases splitGap53 h.q.hp (by decide) (89) with N|N;exact jLb fun A=>FQ.f2 Uq 3 d8 D N;exact jnp16 Uj 26 e7 e4 d8 e2 e0 e5 d9 e6 K O U j I F J N;rcases splitGap53 h.q.hp (by decide) (89) with N|N;exact jLb fun A=>FQ.f2 Uq 3 d8 D N;exact jnp17 Ug 16 e7 e4 e2 e8 d9 e6 e3 high.eq K O U j D I F J N;rcases splitGap53 (remAeps73 a) (by decide) (0) with N|N;exact jLb fun A=>FQ.f2 Uq 4 ay a0 N;rcases step53 r (180) with V|V;exact jnp18 Uu 4 e7 e4 d8 e1 e0 e5 d9 e6 e3 ya hg high.eq O U j F N V;exact jnp16 Uj 27 e7 e4 d8 e2 e0 e5 d9 e6 e3 K O U j I F V;exact jnp17 Ug 17 e7 e4 d8 e2 e1 e0 e5 d9 e3 h.pay.floor hg high.eq O U j F b3;exact jnp17 Ug 18 e7 e4 d8 e2 e1 e0 e5 d9 e6 um hg high.eq O U j a7 c3;rcases step53 r (180) with F|F;exact jLb fun A=>FQ.f5 UB 1 hg high.eq O l a3 F;exact jnp17 Ug 19 e7 e4 d8 e2 e8 d9 e6 e3 high.eq K O U j I l c0 F
   ·exact jnp17 Ug 20 e7 e9 d8 e8 d9 e3 h.pay.floor ut av ie lm high.eq high.w2 K O U j
   ·rcases se K O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨D,B⟩|⟨D,B,s,a8⟩|⟨D,B,s,a8⟩|⟨D,B,s,a8,c2⟩|⟨D,B,s,a8,c2⟩;exact jnp17 Ug 21 e7 e4 e9 d8 e8 d9 h.pay.floor uv av ie lm high.eq high.w2 K O U B;rcases splitGap53 h.q.hp (by decide) (84) with I|I;exact jLb fun A=>FQ.f6 Uv 1 d8 e1 f0 f3 hg lm I;rcases h.vCases with F|⟨F,a7,c3,c1,c9,d0⟩;rcases step53 k (277) with J|J;rcases step53 b (0) with N|N;rcases step53 i (0) with V|V;exact jLb fun A=>FQ.f7 Uw 1 f3 lm high.eq K O B J V;exact jnp17 Ug 22 e7 e4 e9 d8 d9 ut high.eq K O U D B a8 I F N V;exact jnp17 Ug 23 e7 e4 e9 d8 e8 d9 ut high.eq K O U D B a8 I F N;exact jnp17 Ug 24 e7 e4 e9 d8 e2 f3 e8 d9 ut high.eq K U D s a8 F J;exact jnp17 Ug 25 e7 e4 e9 d8 e2 e8 d9 e3 high.eq high.w2 K O U a8 F a7 d0;rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;rcases step53 k (277) with F|F;exact jLb fun A=>FQ.f8 Un 8 d8 lm high.eq K O B I F;exact jnp17 Ug 26 e7 e4 e9 d8 e2 f3 e8 d9 ut high.eq K U eq7 D a8 I F;exact jLb fun A=>FQ.f6 Uv 2 d8 e2 high.w2 s I l;exact jnp17 Ug 27 e7 e4 e9 d8 e8 d9 ut ie lm high.eq K O U D B s a8;exact jnp17 Ug 27 e7 e4 e9 d8 e8 d9 ut ie lm high.eq K O U D B s a8
    ·exact jnp17 Ug 28 e7 e4 e9 d8 e8 d9 e3 h.pay.floor ut av ie lm high.eq high.w2 K U ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 K with D|⟨D,B⟩|D;exact jnp17 Ug 29 e4 e9 d8 e2 e1 e0 d9 e6 e3 ut av la high.eq K a4 y D;exact jnp17 Ug 30 e9 d8 e2 e1 e0 d9 e6 e3 ut av la high.eq K a4 y D B;exact jnp17 Ug 31 e4 e9 d8 e8 d9 e3 h.pay.floor ut av ie lm high.eq high.w2 K a4 y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 K with D|⟨D,B,s⟩|D;exact jnp17 Uo 0 e4 e9 d8 e2 e1 e0 d9 e6 e3 ut av la high.eq K a4 y D;rcases splitGap53 h.q.hp (by decide) (255) with I|I;exact jLb fun A=>FQ.f6 Uv 3 d8 e1 f0 f3 lm K I;rcases h.vCases with F|⟨F,a7,c3,c1,c9,d0⟩;rcases h.uCases with J|⟨J,a0,b3,b7,c7⟩;rcases h.highCash64 high with ⟨N,a2⟩|N|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩;rcases splitGap53 h.modT (by decide) (0) with V|V;exact jLb fun A=>FQ.f2 Uq 5 J N V;exact jnp16 Uj 28 d8 e2 e0 e5 d9 e6 K a4 y D B s I F J V;rcases h.mains60 high with ⟨V,b8⟩|⟨V,b8,c4,c8⟩|⟨V,b8,c4,c8⟩|⟨V,b8,c4,c8,d6⟩|⟨V,b8,c4,c8,d6⟩;exact jnp17 Uo 1 e2 e0 e5 d9 e6 high.eq K a4 y D B s I F J N V;rcases step53 r (512) with W|W;exact jnp16 Uj 29 e2 e1 e8 d9 e6 e3 high.w2 K a4 y D B s I J W;exact jnp17 Uo 2 d8 e2 e8 d9 e6 e3 high.eq K a4 y D B s F J N W;rcases step53 w (1024) with W|W;exact jnp17 Uo 3 e2 e8 d9 e6 e3 high.eq K a4 y D B s I F J c4 W;exact jLb fun A=>FQ.f9 UC 1 e1 e0 e5 high.eq K D I N b8 W;exact jLb fun A=>FQ.f7 Uw 2 e1 ie lm high.eq N b8;exact jLb fun A=>FQ.f7 Uw 2 e1 ie lm high.eq N b8;exact jnp17 Uo 4 e2 e8 e5 d9 e6 e3 high.eq K a4 y D B s F J a2 b9;rcases splitGap53 (remAeps73 a) (by decide) (0) with V|V;exact jLb fun A=>FQ.f2 Uq 4 ay a2 V;rcases step53 k (512) with W|W;rcases step53 i (0) with a1|a1;exact jLb fun A=>FQ.f8 Un 9 e1 e0 e5 high.eq K D a2 W a1;exact jnp16 Uj 30 d8 e0 e5 d9 e6 e3 K a4 y D B s I F J a1;exact jnp17 Uo 5 d8 e2 e8 d9 e6 e3 high.eq K a4 y D B s F J a2 W;rcases splitGap53 h.q.hp (by decide) (256) with N|N;exact jLb fun A=>FQ.f6 Uv 4 d8 e1 f0 lm K b3 N;exact jnp16 Uj 31 d8 e2 e0 e5 d9 e6 um K a4 y D B s F a0 N;rcases splitGap53 h.q.hp (by decide) (256) with J|J;exact jLb fun A=>FQ.f7 Uw 3 d8 f0 high.eq high.w2 K F a7 J;exact jnp17 Uo 6 e2 e8 d9 e3 h.pay.floor ie high.eq K a4 y D B s F a7 d0 J;exact jnp17 Uo 7 e4 e9 d8 e8 d9 e3 h.pay.floor ut av ie lm high.eq high.w2 K a4 y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp17 Uo 8 e4 e9 d8 e2 e0 d9 e6 e3 ut av cm lm la high.eq high.w2 a4 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At256x65

section UnitLocalP64At512x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At512x65_0:Rules53 .p 512 ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨Q,S,o,c6⟩|⟨Q,S,o,c6,d4⟩|⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S,o⟩|⟨Q,S⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,Q,S,o,c6]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,Q,S,o,c6,d4]
  ·rcases h.noGPay with D|⟨D,B⟩|D
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,Q,D]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,Q,S,B]
   ·rcases h.zeros60 with ⟨I,l⟩|⟨I,l⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,Q,S,D,l]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,Q,S,D,l]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,Q,S,I,a3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,Q,S,a3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,ezr,erz,Q,S,I,a9,a3]
    ·rcases step53 p (2459) with F|F
     ·rcases h.vCases with J|⟨J,a0,b3,b7,c7,d2⟩
      ·rcases h.neg hz with N|⟨N,a2⟩;rcases step53 a (3) with V|V;linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,Q,S,I,a3,F,J,N,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,erz,Q,S,I,a3,J,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,Q,S,a3,J,N]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,Q,S,a3,F,J,a0,d2,ve,vr]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,Q,S,a3,F]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,Q,S,a3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,Q,S,o]
  ·rcases h.noGPay with D|⟨D,B⟩|D;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,Q,D];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,Q,S,B];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,Q,S,D]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,Q,S,o]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,Q,S,o]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S,o⟩|⟨Q,S⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,S,D];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,Q,S,D];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,S,o];rcases hf with D|D;linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,Q,S,o,D];rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;rcases h.bucket hg with F|⟨F,a7⟩|⟨F,a7⟩|⟨F,a7⟩;rcases h.uCases with J|⟨J,a0,b3,b7,c7⟩;rcases step53 k (256) with N|N;linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ef,her,Q,S,o,F,J,N];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,Q,S,o,I,F,J,N];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,hg,ef,Q,S,o,D,I,a0,b3];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,Q,S,o,D,F,a7];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,Q,S,o,D,F,a7];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,Q,S,o,D,F,a7];rcases step53 r (513) with F|F;linarith only[hg,Q,D,l,a3,F];rcases h.bucket hg with J|⟨J,a0⟩|⟨J,a0⟩|⟨J,a0⟩;rcases splitGap53 h.q.hp (by decide) (256) with N|N;linarith only[h.q.he.2,F,N];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,I,c0,J,N];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,D,I,l,c0,J,a0];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,D,I,l,c0,J,a0];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,D,I,l,c0,J,a0];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with K|K
  ·specialize eqn K
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨O,U⟩|⟨O,U,j,b1⟩|⟨O,U,j,b1⟩|⟨O,U,j⟩
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,O,U,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,O,U,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,O,U,j,b1,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,O,U,j,b1,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,O,U,j,b1,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,O,U,j,b1,D]
   ·rcases h.vCases with D|⟨D,B,s,a8,c2,d5⟩
    ·rcases step53 w (0) with I|I;linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ue,hk,K,O,U,j,D,I];rcases h.uCases with F|⟨F,a7,c3,c1,c9⟩;rcases step53 i (0) with J|J;rcases step53 k (0) with N|N;linarith only[h.q.hv.1,h.b0,h.so,I,J,N];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hk,K,O,U,j,D,I,F,N];linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,K,O,U,j,D,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hk,K,O,U,j,D,F,a7]
    ·have vr:=hv D
     rcases splitGap53 h.q.hp (by decide) (0) with I|I;linarith only[h.q.he.2,vr,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,K,O,U,j,D,d5,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with D|D;linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu,xmu,K,y,D];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hs,rv,lmu,xmu,K,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨O,U,j,b1⟩|⟨O,U,j⟩|⟨O,U,j⟩|⟨O,U⟩|⟨O,U,j,b1⟩|⟨O,U,j⟩|⟨O,U,j,_⟩|⟨O,U⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,O]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,O]
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;rcases step53 r (511) with I|I;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,O,I];rcases splitGap53 h.q.hp (by decide) (255) with F|F;linarith only[h.q.he.2,I,F];linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,O,F];linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,O,s]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,O,U]
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;rcases splitGap53 h.q.hp (by decide) (204) with I|I;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,O,U,j,b1,D,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,K,O,U,j,b1,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,O,U,j,b1,B,s]
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;rcases step53 r (358) with I|I;rcases splitGap53 h.q.hp (by decide) (178) with F|F;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,O,F];linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,O,I,F];rcases h.vCases with F|⟨F,a7,c3,c1,c9,d0⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,K,O,U,j,D,I,F];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,O,U,j,D,F,a7];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,O,U,j,B,s]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,O,U,j]
   ·rcases se K O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨D,B⟩|⟨D,B,s,a8⟩|⟨D,B,s,a8⟩|⟨D,B,s,a8,c2⟩|⟨D,B,s,a8,c2⟩;rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;rcases splitGap53 h.modT (by decide) (95) with F|F;rcases h.uCases with J|⟨J,a0,b3,b7,c7⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,lm,high.eq,high.w2,K,O,U,B,F,J];rcases step53 r (342) with N|N;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,b3,N];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,high.eq,high.w5,K,O,U,B,I,N];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,K,O,U,F];linarith only[D,c5];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,K,O,U,D,s,a8];rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;rcases step53 r (341) with F|F;linarith only[h.q.he.2,h.q.ha,hg,lm,B,I,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,K,O,U,D,a8,I,F];linarith only[h.q.he.2,h.q.hi,high.w2,s,I,l];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,K,O,U,D,B,s,a8];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,K,O,U,D,B,s,a8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,U,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 K with D|⟨D,B⟩|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,K,a4,y,D];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,K,a4,y,D,B];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,a4,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 K with D|⟨D,B,s⟩|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,K,a4,y,D];rcases h.uCases with I|⟨I,l,a9,a3,c5⟩;rcases splitGap53 h.q.hp (by decide) (511) with F|F;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,K,F];rcases h.vCases with J|⟨J,a0,b3,b7,c7,d2⟩;rcases h.highCash64 high with ⟨N,a2⟩|N|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩;rcases splitGap53 h.modT (by decide) (0) with V|V;linarith only[I,N,V];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,K,a4,y,D,B,s,I,F,J,V];rcases h.mains60 high with ⟨V,b8⟩|⟨V,b8,c4,c8⟩|⟨V,b8,c4,c8⟩|⟨V,b8,c4,c8,d6⟩|⟨V,b8,c4,c8,d6⟩;linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,high.eq,K,a4,y,D,B,s,I,F,J,N,V];rcases step53 r (1024) with W|W;linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,K,a4,y,D,B,s,I,F,W];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,K,a4,y,D,B,s,I,J,N,W];rcases step53 k (1024) with W|W;linarith only[h.q.hv.1,h.b0,h.so,high.eq,K,D,F,N,b8,W];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,K,a4,y,D,B,s,I,F,J,W];linarith only[h.q.hv.1,ie,lm,high.eq,N,b8];linarith only[h.q.hv.1,ie,lm,high.eq,N,b8];linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,K,a4,y,D,B,s,I,J,a2,b9];rcases splitGap53 (remAeps73 a) (by decide) (0) with V|V;linarith only[ay,a2,V];rcases step53 k (1024) with W|W;rcases step53 i (0) with a1|a1;linarith only[h.q.hv.1,h.b0,h.so,high.eq,K,D,a2,W,a1];linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,K,a4,y,D,B,s,I,F,J,a1];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,K,a4,y,D,B,s,I,J,a2,W];rcases splitGap53 h.q.hp (by decide) (512) with N|N;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,K,J,a0,N];linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,K,a4,y,D,B,s,I,J,a0,N];rcases splitGap53 h.q.hp (by decide) (512) with F|F;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,K,a9,F];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,K,a4,y,D,B,s,I,l,F];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,a4,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,a4,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At512x65
