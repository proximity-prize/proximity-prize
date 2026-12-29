import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
section UnitLocalE32At32x65
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWn:EvenRules53 32 ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with D|D|D;rcases h.ucJ with ⟨I,l⟩|⟨I,l⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,D,I];obtain F|F:=step53 w 0;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ezr,kz,D,F];obtain J|J:=h.byR74 0;linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,l,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,D,l,J];obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,D,l,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,D,F];obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,D,l,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,D,l,F];obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,D,l,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,D,F];obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,l,a3,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,l,F];linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,D,l,a3];linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,erz,az,hz.hw,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,kwz,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain D|D:=ubV hb0 (by decide) 2
  ·obtain I|I:=step53 w 38;obtain F|F:=ubV hb0 (by decide) 1;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,ie,hw,high.eq,F];linarith only[h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,I,F];rcases h.ueM high.toHigh53 with ⟨F,a7⟩|F|⟨F,a7,c3,c1⟩|⟨F,a7,c3,c1⟩;obtain J|J:=h.byT74 0;linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,cm,hg,high.eq,D,F,J];linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ay,cm,hg,ie,high.eq,D,I,J];rcases h.bucket hg with J|⟨J,a0⟩|⟨J,a0⟩|⟨J,a0⟩;obtain N|N:=step53 e 0;linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,D,I,F,J,N];linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,high.eq,D,I,N];linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,hw,high.eq,D,J,a0];linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,D,J];linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,D,J];obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[ay,a7,J];obtain N|N:=h.byR74 13;linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,high.eq,D,a7,J,N];obtain V|V:=ubS (ubj a) (by decide) 1;linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,D,N,V];linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,D,N,V];linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,cm,hg,high.eq,D,c3]
  ·rcases h.bucket hg with I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩
   ·rcases h.vCases with F|⟨F,a7,c3,c1,c9,d0⟩
    ·rcases h.ueM high.toHigh53 with ⟨J,a0⟩|J|⟨J,a0,b3,b7⟩|⟨J,a0,b3,b7⟩
     ·obtain N|N:=ubS (ubj a) (by decide) 1;obtain V|V:=h.byR74 11;obtain W|W:=step53 k 26;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,D,I,a0,N,W];obtain a1|a1:=step53 w 43;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,I,F,a0,W,a1];linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,I,F,a0,V,W,a1];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,D,I,F,a0,N,V];obtain V|V:=step53 T 10;obtain W|W:=h.byT74 2;obtain a1|a1:=h.byR74 11;linarith only[h.q.hc,h.bi,h.pay.pos,ya,ie,lm,high.w5,D,I,F,a0,N,W,a1];obtain a5|a5:=step53 k 26;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,D,I,a1,a5];linarith only[h.q.hc,h.q.he.1,h.bi,um,ay,ie,high.eq,high.w5,D,I,F,a0,W,a5];linarith only[un,V,W];obtain W|W:=h.byR74 11;linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,un,ya,lm,high.w5,D,I,F,N,V,W];obtain a1|a1:=h.byT74 2;linarith only[um,V,a1];obtain a5|a5:=step53 p 4;obtain a6|a6:=step53 a 5;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,D,I,a0,N,W,a5,a6];obtain b4|b4:=ubS (ubj a) (by decide) 2;linarith only[ay,a6,b4];obtain b2|b2:=step53 r 24;linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,W,a6,b2];obtain b5|b5:=h.byR74 12;linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,high.eq,high.w5,D,I,F,a1,b4,b2,b5];linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,D,I,a1,a5,b5];obtain a6|a6:=step53 k 26;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,D,I,W,a6];obtain b4|b4:=step53 p 6;obtain b2|b2:=step53 w 45;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,D,I,W,a1,b4,b2];obtain b5|b5:=h.byR74 12;linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,I,F,a1,a5,a6,b2,b5];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,D,I,F,a1,b5];obtain b2|b2:=step53 w 45;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,F,N,W,a1,a6,b4,b2];obtain b5|b5:=h.byR74 12;linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,I,F,a1,a6,b4,b2,b5];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,D,I,F,a1,b4,b5]
     ·rcases h.ubv high.toHigh53 with ⟨N,a2⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6,d3⟩|⟨N,a2,b9,b6,d3⟩;obtain V|V:=step53 p 7;obtain W|W:=step53 k 26;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,yn,ie,lm,high.eq,D,I,J,a2,W];linarith only[h.q.hc,h.bi,h.pay.floor,un,yn,ie,lm,high.eq,I,F,J,a2,V,W];obtain W|W:=step53 k 26;linarith only[h.q.hc,h.q.hv.1,h.bi,un,yn,ie,lm,high.eq,D,I,J,a2,V,W];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,I,F,J,a2,W];obtain V|V:=h.byR74 10;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,D,I,b6,V];obtain W|W:=step53 p 79;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,D,I,J,b6,V,W];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,D,I,F,a2,V,W];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,D,I,F,J,a2,b6];linarith only[h.q.hv.1,ie,lm,high.eq,J,a2];linarith only[h.q.hv.1,ie,lm,high.eq,J,a2]
     ·rcases h.ubv high.toHigh53 with ⟨N,a2⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6,d3⟩|⟨N,a2,b9,b6,d3⟩;linarith only[J,N];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,a0,b3,b7,a2];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,a0,b3,b7,a2];linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,D,I,a0,b3,b6];linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,D,I,a0,b3,b6]
     ·rcases h.ubv high.toHigh53 with ⟨N,a2⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6,d3⟩|⟨N,a2,b9,b6,d3⟩;linarith only[J,N];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,a0,b7,a2,b9];obtain V|V:=ubS (ubj a) (by decide) 4;obtain W|W:=step53 k 27;obtain a1|a1:=ubS (ubj a) (by decide) 3;obtain a5|a5:=step53 b 0;obtain a6|a6:=step53 i 0;obtain b4|b4:=h.byR74 11;obtain b2|b2:=step53 a 2;obtain b5|b5:=ubS (ubj a) (by decide) 0;linarith only[ay,a0,b5];obtain d1|d1:=step53 r 22;linarith only[hg,lm,F,a0,a2,a6,d1];linarith only[high.eq,D,I,W,b2,d1];obtain b5|b5:=step53 p 54;linarith only[h.q.he.2,lm,high.w5,D,I,F,b7,a6,b4,b5];linarith only[h.q.hc,h.pay.pole.1,un,ay,lm,high.w5,D,I,F,a5,a6,b4,b2,b5];linarith only[high.w5,D,I,F,a2,W,a6,b4];linarith only[h.q.he.2,F,a2,a6];linarith only[h.q.he.2,h.bi,F,a2,a5];obtain a5|a5:=step53 b 0;obtain a6|a6:=step53 i 0;linarith only[ya,high.eq,high.w5,D,I,F,a2,W,a1,a6];linarith only[h.q.he.2,F,a2,a6];linarith only[h.q.he.2,h.bi,F,a2,a5];obtain a1|a1:=step53 e 0;linarith only[h.q.hi,F,a2,a1];obtain a5|a5:=h.byR74 12;linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,I,F,b7,W,a1,a5];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,b7,V,a1,a5];obtain W|W:=step53 k 27;linarith only[h.q.he.2,ya,high.eq,high.w5,D,I,F,a2,V,W];obtain a1|a1:=step53 e 0;linarith only[h.q.hi,F,a2,a1];obtain a5|a5:=step53 p 12;obtain a6|a6:=step53 w 47;linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,F,V,W,a1,a5,a6];obtain b4|b4:=ubS (ubj a) (by decide) 5;linarith only[h.q.he.2,ay,high.eq,high.w5,I,F,a2,a6,b4];obtain b2|b2:=h.byR74 13;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,F,a2,b4,b2];obtain b5|b5:=ubS (ubj a) (by decide) 6;linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,D,I,F,a1,a5,b2,b5];obtain d1|d1:=step53 b 0;obtain d7|d7:=step53 i 0;linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,D,I,F,a1,b5,d1,d7];linarith only[h.q.he.2,F,a2,d7];linarith only[h.q.he.2,h.bi,F,a2,d1];obtain a6|a6:=step53 r 26;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,F,a2,V,a6];obtain b4|b4:=step53 w 47;linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,F,V,W,a1,a5,a6,b4];obtain b2|b2:=ubS (ubj a) (by decide) 5;linarith only[h.q.he.2,ay,high.eq,high.w5,I,F,a2,b4,b2];obtain b5|b5:=h.byR74 13;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,F,a2,b2,b5];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,D,I,F,a1,a5,b5];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,D,I,F,b6];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,D,I,F,b6]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,yn,ie,high.eq,high.w2,D,I,F,a7]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,I,l]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,I,l]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,high.eq,high.w2,l]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitLocalE32At32x65



section UnitLocalP64At512x65
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWx:Rules53 .p 512 ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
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
   ·rcases h.ucJ with ⟨I,l⟩|⟨I,l⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,Q,S,D,l]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,Q,S,D,l]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,Q,S,I,a3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,Q,S,a3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,ezr,erz,Q,S,I,a9,a3]
    ·obtain F|F:=step53 p 2459
     ·rcases h.vCases with J|⟨J,a0,b3,b7,c7,d2⟩
      ·rcases h.neg hz with N|⟨N,a2⟩;obtain V|V:=step53 a 3;linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,Q,S,I,a3,F,J,N,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,erz,Q,S,I,a3,J,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,Q,S,a3,J,N]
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
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S,o⟩|⟨Q,S⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,S,D];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,Q,S,D];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,S,o];rcases hf with D|D;linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,Q,S,o,D];rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;rcases h.bucket hg with F|⟨F,a7⟩|⟨F,a7⟩|⟨F,a7⟩;rcases h.uCases with J|⟨J,a0,b3,b7,c7⟩;obtain N|N:=step53 k 256;linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ef,her,Q,S,o,F,J,N];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,Q,S,o,I,F,J,N];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,hg,ef,Q,S,o,D,I,a0,b3];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,Q,S,o,D,F,a7];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,Q,S,o,D,F,a7];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,Q,S,o,D,F,a7];obtain F|F:=step53 r 513;linarith only[hg,Q,D,l,a3,F];rcases h.bucket hg with J|⟨J,a0⟩|⟨J,a0⟩|⟨J,a0⟩;obtain N|N:=h.byR74 256;linarith only[h.q.he.2,F,N];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,I,c0,J,N];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,D,I,l,c0,J,a0];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,D,I,l,c0,J,a0];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,D,I,l,c0,J,a0];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,U⟩|⟨O,U,j,b1⟩|⟨O,U,j,b1⟩|⟨O,U,j⟩
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,O,U,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,O,U,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,O,U,j,b1,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,O,U,j,b1,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,O,U,j,b1,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,O,U,j,b1,D]
   ·rcases h.vCases with D|⟨D,B,s,a8,c2,d5⟩
    ·obtain I|I:=step53 w 0;linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ue,hk,K,O,U,j,D,I];rcases h.uCases with F|⟨F,a7,c3,c1,c9⟩;obtain J|J:=step53 i 0;obtain N|N:=step53 k 0;linarith only[h.q.hv.1,h.b0,h.so,I,J,N];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hk,K,O,U,j,D,I,F,N];linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,K,O,U,j,D,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hk,K,O,U,j,D,F,a7]
    ·have vr:=hv D
     obtain I|I:=h.byR74 0;linarith only[h.q.he.2,vr,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,K,O,U,j,D,d5,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu,xmu,K,y,D];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hs,rv,lmu,xmu,K,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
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
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,U,j,b1⟩|⟨O,U,j⟩|⟨O,U,j⟩|⟨O,U⟩|⟨O,U,j,b1⟩|⟨O,U,j⟩|⟨O,U,j,_⟩|⟨O,U⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,O]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,O]
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;obtain I|I:=step53 r 511;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,O,I];obtain F|F:=h.byR74 255;linarith only[h.q.he.2,I,F];linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,O,F];linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,O,s]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,O,U]
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;obtain I|I:=h.byR74 204;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,O,U,j,b1,D,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,K,O,U,j,b1,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,O,U,j,b1,B,s]
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;obtain I|I:=step53 r 358;obtain F|F:=h.byR74 178;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,O,F];linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,O,I,F];rcases h.vCases with F|⟨F,a7,c3,c1,c9,d0⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,K,O,U,j,D,I,F];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,O,U,j,D,F,a7];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,O,U,j,B,s]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,O,U,j]
   ·rcases se K O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,B⟩|⟨D,B,s,a8⟩|⟨D,B,s,a8⟩|⟨D,B,s,a8,c2⟩|⟨D,B,s,a8,c2⟩;rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;obtain F|F:=h.byT74 95;rcases h.uCases with J|⟨J,a0,b3,b7,c7⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,lm,high.eq,high.w2,K,O,U,B,F,J];obtain N|N:=step53 r 342;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,b3,N];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,high.eq,high.w5,K,O,U,B,I,N];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,K,O,U,F];linarith only[D,c5];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,K,O,U,D,s,a8];rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;obtain F|F:=step53 r 341;linarith only[h.q.he.2,h.q.ha,hg,lm,B,I,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,K,O,U,D,a8,I,F];linarith only[h.q.he.2,h.q.hi,high.w2,s,I,l];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,K,O,U,D,B,s,a8];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,K,O,U,D,B,s,a8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,U,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,B⟩|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,K,a4,y,D];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,K,a4,y,D,B];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,a4,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,B,s⟩|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,K,a4,y,D];rcases h.uCases with I|⟨I,l,a9,a3,c5⟩;obtain F|F:=h.byR74 511;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,K,F];rcases h.vCases with J|⟨J,a0,b3,b7,c7,d2⟩;rcases h.ueM high with ⟨N,a2⟩|N|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩;obtain V|V:=h.byT74 0;linarith only[I,N,V];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,K,a4,y,D,B,s,I,F,J,V];rcases h.ubv high with ⟨V,b8⟩|⟨V,b8,c4,c8⟩|⟨V,b8,c4,c8⟩|⟨V,b8,c4,c8,d6⟩|⟨V,b8,c4,c8,d6⟩;linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,high.eq,K,a4,y,D,B,s,I,F,J,N,V];obtain W|W:=step53 r 1024;linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,K,a4,y,D,B,s,I,F,W];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,K,a4,y,D,B,s,I,J,N,W];obtain W|W:=step53 k 1024;linarith only[h.q.hv.1,h.b0,h.so,high.eq,K,D,F,N,b8,W];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,K,a4,y,D,B,s,I,F,J,W];linarith only[h.q.hv.1,ie,lm,high.eq,N,b8];linarith only[h.q.hv.1,ie,lm,high.eq,N,b8];linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,K,a4,y,D,B,s,I,J,a2,b9];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[ay,a2,V];obtain W|W:=step53 k 1024;obtain a1|a1:=step53 i 0;linarith only[h.q.hv.1,h.b0,h.so,high.eq,K,D,a2,W,a1];linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,K,a4,y,D,B,s,I,F,J,a1];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,K,a4,y,D,B,s,I,J,a2,W];obtain N|N:=h.byR74 512;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,K,J,a0,N];linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,K,a4,y,D,B,s,I,J,a0,N];obtain F|F:=h.byR74 512;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,K,a9,F];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,K,a4,y,D,B,s,I,l,F];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,a4,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,a4,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitLocalP64At512x65
