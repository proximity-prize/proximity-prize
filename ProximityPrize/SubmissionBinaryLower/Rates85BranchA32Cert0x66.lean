import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
section
section UnitBranchE256gap67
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
theorem uBCE {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with D|D|D;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz,D];linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,hmin,erz,hz.hw,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hmin,ez,kwz,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.he.2
  have i7:=h.q.hc
  have j0:=h.q.hi
  have j1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases h.vCases with D|⟨D,B,o,a7,c4,c9⟩;obtain I|I:=ubV hb0 (by omega) 0;obtain F|F:=step53 w 0;obtain K|K:=ubV hb0 (by omega) (-1);linarith only[i7,i6,j0,h.q.hK,h.bi,h.oddLimit,un,ut,hmin,hg,D,F,K];linarith only[i7,j0,h.q.hr,h.bi,h.oddLimit,re,un,ut,hmin,hg,D,F,K];obtain K|K:=ubS (ubj a) (by decide) 1;obtain W|W:=step53 k 0;obtain V|V:=step53 b 0;linarith only[i7,i6,h.q.hv.1,h.so,un,ut,hmin,hg,I,F,K,W,V];linarith only[i7,i6,h.bi,h.so,re,un,ut,hmin,hg,D,I,K,V];linarith only[i7,i6,j0,h.bi,h.so,un,ut,hmin,hg,D,I,K,W];obtain W|W:=h.byR74 0;obtain V|V:=step53 w 1;linarith only[i7,i6,h.bi,h.so,h.oddLimit,un,ut,hmin,hg,D,K,W,V];linarith only[i6,h.q.hv.1,h.q.hv.2,h.b0,h.so,I,W,V];linarith only[i7,i6,j0,h.bi,h.so,h.oddLimit,un,ut,hmin,hg,D,I,W];linarith only[i7,i6,j0,h.bi,h.so,h.oddLimit,un,ut,hmin,hg,hw,D,I];obtain I|I:=ubV hb0 (by omega) 0;obtain F|F:=ubS (ubj a) (by decide) 0;obtain K|K:=step53 w (-1);obtain W|W:=ubV hb0 (by omega) (-1);linarith only[i7,i6,j0,h.bi,h.so,j1,un,uk,hmin,hg,D,F,W];linarith only[i7,i6,j0,h.bi,j1,un,hmin,hg,D,o,F,K,W];obtain W|W:=ubV hwke (by decide) 0;linarith only[i6,a7,K,W];linarith only[i7,i6,j0,h.bi,h.so,j1,un,hmin,hg,D,I,F,W];linarith only[ya,B,F];linarith only[i7,i6,j0,h.bi,h.so,j1,un,ya,hmin,hg,hw,D,B,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.bi
  have i7:=h.pay.pole.1
  have i8:=h.q.he.2
  have i9:=h.q.hi
  have j0:=h.so
  have j1:=h.q.hc
  have j2:=h.q.hv.2
  have j3:=h.q.hv.1
  have j4:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with D|⟨D,B,o,a7,c4,c9⟩
  ·obtain I|I:=ubV hb0 (by omega) 2
   ·obtain F|F:=ubV htri (by decide) 51;linarith only[j1,i8,j3,i6,j0,un,ut,ya,hmin,hg,la,high.eq,I,F];obtain K|K:=ubV hkpe (by decide) 39;linarith only[j1,i9,i6,j0,un,ut,ya,hmin,hg,high.eq,D,I,F,K];obtain W|W:=h.byH74 16;linarith only[i8,i9,i6,j0,un,ut,ya,cm,hg,high.eq,D,I,K,W];obtain V|V:=ubV hgap (by decide) 27;linarith only[j1,i8,i9,i6,j0,un,ut,ya,hg,high.eq,D,I,W,V];obtain s|s:=ubV hkpe (by decide) 42;linarith only[j1,i8,j3,i6,j0,un,ut,ya,hg,la,high.eq,I,V,s];obtain a5|a5:=h.byH74 17;linarith only[i8,I,V,s,a5];obtain a8|a8:=ubS (ubj a) (by decide) 0;linarith only[j1,i8,i9,j3,i6,j0,un,ut,hg,la,high.eq,I,a5,a8];linarith only[j1,i8,i9,j3,i6,j0,un,ut,ya,hg,high.eq,I,a5,a8]
   ·rcases h.bucket hg with F|⟨F,a1⟩|⟨F,a1⟩|⟨F,a1⟩
    ·rcases h.ubv high.toHigh53 with ⟨K,a0⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9,c5⟩|⟨K,a0,a3,a9,c5⟩
     ·linarith only[j1,j2,i6,un,ya,hmin,ie,lm,high.eq,high.w5,D,I,F,K]
     ·linarith only[j1,i9,i6,i7,un,ya,hmin,lm,high.eq,D,I,F,a0,a3]
     ·linarith only[j1,i8,i6,i7,un,ya,hmin,lm,high.eq,high.w5,D,I,F,a0]
     ·obtain W|W:=ubV hgap (by decide) 42;obtain V|V:=ubS (ubj a) (by decide) 2;obtain s|s:=step53 e 0;obtain a5|a5:=ubV hkpe (by decide) 54;linarith only[j1,j4,i6,i7,un,ya,hmin,ie,lm,high.eq,D,I,F,a5];linarith only[j1,j4,i6,i7,un,ie,high.eq,high.w5,D,I,F,W,V,a5];linarith only[j1,i6,i7,un,ay,hmin,high.eq,D,I,F,a3,W,V,s];obtain s|s:=ubV htri (by decide) 3;linarith only[i8,j3,j2,ya,high.eq,high.w5,V,s];obtain a5|a5:=ubV hkpe (by decide) 55;obtain a8|a8:=step53 e 0;obtain b3|b3:=ubV hgre (by decide) (-5);obtain b9|b9:=step53 k 213;linarith only[j3,hmin,ie,high.eq,high.w5,I,F,a8,b3,b9];linarith only[j1,j4,i9,i6,i7,un,ya,high.eq,D,I,F,a5,b3,b9];linarith only[j3,ya,ie,high.eq,high.w5,V,a8,b3];linarith only[hmin,high.eq,I,F,s,a5,a8];obtain a8|a8:=ubS (ubj a) (by decide) 4;obtain b3|b3:=h.byH74 16;linarith only[j1,i8,j2,i6,i7,un,high.eq,high.w5,D,I,F,a5,a8,b3];linarith only[j4,ay,hg,high.eq,a0,W,a8,b3];obtain b3|b3:=ubV hrp (by decide) (-41);obtain b9|b9:=h.byH74 16;linarith only[i8,j3,j2,ya,high.eq,high.w5,F,a8,b3,b9];linarith only[j1,j2,i6,i7,un,ya,ie,high.eq,high.w5,D,I,F,W,b9];obtain b9|b9:=step53 w 347;obtain c6|c6:=step53 e 0;linarith only[j1,i6,i7,un,ya,hmin,ie,high.eq,high.w5,D,I,F,a5,c6];linarith only[j1,i6,i7,un,ya,hmin,hg,high.eq,D,I,a3,b3,b9,c6];obtain c6|c6:=h.byH74 16;obtain d1|d1:=ubV hgap (by decide) 39;linarith only[j1,j2,i6,i7,un,ya,hmin,ie,high.eq,high.w5,D,I,F,d1];linarith only[i8,j3,j2,high.eq,high.w5,F,b9,c6,d1];linarith only[j1,j2,i6,i7,un,ya,ie,high.eq,high.w5,D,I,F,b3,c6];obtain V|V:=ubV hkpe (by decide) 55;linarith only[j1,i8,j2,i6,i7,un,ya,lm,high.eq,D,I,F,W,V];obtain s|s:=h.byH74 16;linarith only[j3,j2,ie,lm,high.eq,F,a0,W,s];linarith only[j1,j2,i6,i7,un,ya,ie,lm,high.eq,high.w5,D,I,F,s]
     ·obtain W|W:=ubV hgap (by decide) 42;obtain V|V:=ubS (ubj a) (by decide) 2;obtain s|s:=step53 e 0;obtain a5|a5:=ubV hkpe (by decide) 54;linarith only[j1,j4,i6,i7,un,ya,hmin,ie,lm,high.eq,D,I,F,a5];linarith only[j1,j4,i6,i7,un,ie,high.eq,high.w5,D,I,F,W,V,a5];linarith only[j1,i6,i7,un,ay,hmin,high.eq,D,I,F,a3,W,V,s];obtain s|s:=ubV htri (by decide) 3;linarith only[i8,j3,j2,ya,high.eq,high.w5,V,s];obtain a5|a5:=ubV hkpe (by decide) 55;obtain a8|a8:=step53 e 0;obtain b3|b3:=ubV hgre (by decide) (-5);obtain b9|b9:=step53 k 213;linarith only[j3,hmin,ie,high.eq,high.w5,I,F,a8,b3,b9];linarith only[j1,j4,i9,i6,i7,un,ya,high.eq,D,I,F,a5,b3,b9];linarith only[j3,ya,ie,high.eq,high.w5,V,a8,b3];linarith only[hmin,high.eq,I,F,s,a5,a8];obtain a8|a8:=ubS (ubj a) (by decide) 4;obtain b3|b3:=h.byH74 16;linarith only[j1,i8,j2,i6,i7,un,high.eq,high.w5,D,I,F,a5,a8,b3];linarith only[j4,ay,hg,high.eq,a0,W,a8,b3];obtain b3|b3:=ubV hrp (by decide) (-41);obtain b9|b9:=h.byH74 16;linarith only[i8,j3,j2,ya,high.eq,high.w5,F,a8,b3,b9];linarith only[j1,j2,i6,i7,un,ya,ie,high.eq,high.w5,D,I,F,W,b9];obtain b9|b9:=step53 w 347;obtain c6|c6:=step53 e 0;linarith only[j1,i6,i7,un,ya,hmin,ie,high.eq,high.w5,D,I,F,a5,c6];linarith only[j1,i6,i7,un,ya,hmin,hg,high.eq,D,I,a3,b3,b9,c6];obtain c6|c6:=h.byH74 16;obtain d1|d1:=ubV hgap (by decide) 39;linarith only[j1,j2,i6,i7,un,ya,hmin,ie,high.eq,high.w5,D,I,F,d1];linarith only[i8,j3,j2,high.eq,high.w5,F,b9,c6,d1];linarith only[j1,j2,i6,i7,un,ya,ie,high.eq,high.w5,D,I,F,b3,c6];obtain V|V:=ubV hkpe (by decide) 55;linarith only[j1,i8,j2,i6,i7,un,ya,lm,high.eq,D,I,F,W,V];obtain s|s:=h.byH74 16;linarith only[j3,j2,ie,lm,high.eq,F,a0,W,s];linarith only[j1,j2,i6,i7,un,ya,ie,lm,high.eq,high.w5,D,I,F,s]
    ·linarith only[i8,i9,i6,j0,un,ut,ya,hmin,lm,la,high.eq,D,F,a1]
    ·obtain K|K:=ubV hb0 (by omega) 7
     ·linarith only[i8,i9,j3,i6,j0,un,ut,ya,cm,hmin,la,high.eq,F,K]
     ·rcases h.ueM high.toHigh53 with ⟨W,b2⟩|W|⟨W,b2,b6,c7⟩|⟨W,b2,b6,c7⟩;linarith only[i8,i9,i6,j0,un,ya,cm,hmin,lm,high.eq,D,F,K,W];obtain V|V:=ubV htri (by decide) 0;rcases h.ubv high.toHigh53 with ⟨s,d4⟩|⟨s,d4,d7,d8⟩|⟨s,d4,d7,d8⟩|⟨s,d4,d7,d8,g8⟩|⟨s,d4,d7,d8,g8⟩;linarith only[i8,i6,j0,un,ya,cm,hmin,lm,la,high.eq,D,F,V,s];obtain a5|a5:=step53 b 0;linarith only[i9,i7,un,ya,cm,hmin,lm,la,high.eq,D,F,V,d7,a5];linarith only[i8,i6,i7,un,ya,cm,hmin,la,high.eq,D,F,K,d4,a5];obtain a5|a5:=step53 b 0;linarith only[i8,i9,i7,un,ya,cm,hmin,lm,la,high.eq,D,F,V,a5];linarith only[i8,i6,D,d4,a5];linarith only[j3,ie,lm,high.eq,W,d4];linarith only[j3,ie,lm,high.eq,W,d4];linarith only[j4,i9,i6,un,ut,ya,cm,hmin,high.eq,D,F,K,W,V];linarith only[i9,i6,j0,i7,un,ya,cm,hmin,lm,high.eq,D,F,b2,b6];obtain V|V:=ubV hb0 (by omega) 8;obtain s|s:=ubV htri (by decide) 1;obtain a5|a5:=step53 b 0;linarith only[i8,j0,i7,un,ya,cm,hmin,lm,D,F,b2,V,s,a5];linarith only[i8,j3,i6,j0,i7,un,ya,cm,hmin,high.eq,F,b2,V,a5];obtain a5|a5:=ubV hgap (by decide) 127;linarith only[i8,i9,i6,j0,i7,un,ya,cm,hmin,high.eq,D,F,V,a5];obtain a8|a8:=h.byH74 16;linarith only[i8,high.eq,F,s,a5,a8];obtain b3|b3:=ubV hgap (by decide) 135;linarith only[i8,i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,a8,b3];obtain b9|b9:=h.byH74 17;linarith only[i8,high.eq,F,s,b3,b9];obtain c6|c6:=ubV hgap (by decide) 143;linarith only[i8,i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,b9,c6];obtain d1|d1:=h.byH74 18;linarith only[i8,high.eq,F,s,c6,d1];obtain d9|d9:=ubV hgap (by decide) 151;linarith only[i8,i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,d1,d9];obtain e0|e0:=h.byH74 19;linarith only[i8,high.eq,F,s,d9,e0];obtain e1|e1:=ubV hgap (by decide) 159;linarith only[i8,i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,e0,e1];obtain e2|e2:=h.byH74 20;linarith only[i8,high.eq,F,s,e1,e2];obtain e3|e3:=ubV hgap (by decide) 167;linarith only[i8,i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,e2,e3];obtain e4|e4:=h.byH74 21;linarith only[i8,high.eq,F,s,e3,e4];obtain e5|e5:=ubV hkpe (by decide) 177;linarith only[i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,s,e4,e5];obtain e6|e6:=h.byH74 22;linarith only[i8,i9,i6,j0,i7,un,ya,high.eq,D,F,a1,V,e5,e6];obtain e7|e7:=ubV hkpe (by decide) 185;linarith only[i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,s,e6,e7];obtain e8|e8:=h.byH74 23;linarith only[i8,i9,i6,j0,i7,un,ya,high.eq,D,F,a1,V,e7,e8];obtain e9|e9:=ubV hkpe (by decide) 193;linarith only[i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,s,e8,e9];obtain f0|f0:=h.byH74 24;linarith only[i8,i9,i6,j0,i7,un,ya,high.eq,D,F,a1,V,e9,f0];obtain g0|g0:=ubV hkpe (by decide) 201;linarith only[i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,s,f0,g0];obtain g1|g1:=h.byH74 25;linarith only[i8,i9,i6,j0,i7,un,ya,high.eq,D,F,a1,V,g0,g1];obtain g2|g2:=ubV hkpe (by decide) 209;linarith only[i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,s,g1,g2];obtain g3|g3:=h.byH74 26;linarith only[i8,i9,i6,j0,i7,un,ya,high.eq,D,F,a1,V,g2,g3];obtain g5|g5:=ubV hkpe (by decide) 217;linarith only[i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,s,g3,g5];obtain g6|g6:=h.byH74 27;linarith only[i8,i9,i6,j0,i7,un,ya,high.eq,D,F,a1,V,g5,g6];linarith only[i8,i9,i6,j0,i7,un,ya,cm,high.eq,D,F,V,s,g6];linarith only[j2,i6,i7,un,ya,cm,hmin,ie,lm,high.eq,high.w5,D,F,V]
    ·linarith only[i8,i9,i6,j0,un,ut,ya,cm,hmin,lm,la,high.eq,D,a1]
  ·obtain I|I:=ubV hb0 (by omega) 2;obtain F|F:=ubV hgap (by decide) 25;linarith only[j1,i9,i6,j0,i7,un,ya,hmin,hg,ie,high.eq,D,B,F];obtain K|K:=ubV hkpe (by decide) 40;linarith only[i8,hg,high.eq,B,a7,I,F,K];obtain W|W:=h.byH74 16;linarith only[i8,I,F,K,W];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[j1,i8,i9,i6,j0,i7,un,hg,high.eq,D,B,I,W,V];linarith only[ya,B,V];rcases h.bucket hg with F|⟨F,a1⟩|⟨F,a1⟩|⟨F,a1⟩;linarith only[j1,i8,i9,i6,i7,un,ya,hmin,high.eq,high.w2,D,B,I,F];linarith only[i8,i9,i6,j0,i7,un,ya,hmin,high.eq,high.w2,D,B,F,a1];obtain K|K:=ubV hb0 (by omega) 7;linarith only[i8,i9,i6,j0,i7,un,ya,cm,hmin,high.eq,D,B,F,K];linarith only[i8,i9,i6,i7,un,ya,cm,hmin,high.eq,high.w2,D,B,F,K];linarith only[i8,i9,i6,j0,i7,un,ya,cm,hmin,high.eq,high.w2,D,B,a1]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitBranchE256gap67

section UnitBranchE32rangei0b068
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uC9B:EvenRules53 32 ⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.hc
  have i7:=h.bi
  have i8:=h.pay.pole.1
  have i9:=h.so
  have j0:=h.q.hv.1
  have j1:=h.q.he.2
  have j2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with D|D|D
  ·rcases h.ucJ with ⟨I,l⟩|⟨I,l⟩|⟨I,l,b1,b4⟩|⟨I,l,b1,b4⟩|⟨I,l,b1,b4⟩|⟨I,l,b1,b4⟩|⟨I,l,b1,b4⟩
   ·linarith only[i6,j0,i7,i9,re,yn,ez,ezr,erz,D,I]
   ·obtain F|F:=step53 r 0;obtain K|K:=step53 k (-1);linarith only[i6,h.q.he.1,j0,h.q.hr,i9,i8,ut,ay,ez,D,l,K];linarith only[i6,h.q.hi,i7,i8,un,yn,ezr,D,F,K];obtain K|K:=ubS (ubj a) (by decide) 0;linarith only[i6,i7,i8,un,ay,ezr,erz,D,l,F,K];obtain W|W:=step53 e 0;obtain V|V:=h.byR74 0;linarith only[F,W,V];linarith only[i6,j0,j2,i7,i9,i8,ut,ay,D,l,W,V];linarith only[i6,j0,i7,i8,ut,ay,ez,erz,D,l,K,W]
   ·obtain F|F:=step53 k 0
    ·linarith only[i6,j0,i7,i9,i8,ut,ay,ez,D,l,b1,F]
    ·rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩
     ·obtain W|W:=h.byR74 0;linarith only[j1,D,l,b1,W];obtain V|V:=ubS (ubj a) (by decide) 1;linarith only[i6,i7,i8,ut,ay,az,D,b1,F,K,W,V];linarith only[i6,j1,i7,i9,i8,ut,ez,D,F,K,V]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
      linarith only[i6,j2,i7,i8,yn,kz,K,b8,ve,vr,vw]
   ·obtain F|F:=step53 k 0
    ·linarith only[i6,j0,i7,i9,i8,ut,ay,ez,D,l,b1,F]
    ·rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩
     ·obtain W|W:=h.byR74 0;linarith only[j1,D,l,b1,W];obtain V|V:=ubS (ubj a) (by decide) 1;linarith only[i6,i7,i8,ut,ay,az,D,b1,F,K,W,V];linarith only[i6,j1,i7,i9,i8,ut,ez,D,F,K,V]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
      linarith only[i6,j2,i7,i8,yn,kz,K,b8,ve,vr,vw]
   ·obtain F|F:=step53 k 0
    ·linarith only[i6,j0,i7,i9,i8,ut,ay,ez,D,l,b1,F]
    ·rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩
     ·obtain W|W:=h.byR74 0;linarith only[j1,D,l,b1,W];obtain V|V:=ubS (ubj a) (by decide) 1;linarith only[i6,i7,i8,ut,ay,az,D,b1,F,K,W,V];linarith only[i6,j1,i7,i9,i8,ut,ez,D,F,K,V]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
      linarith only[i6,j2,i7,i8,yn,kz,K,b8,ve,vr,vw]
   ·obtain F|F:=step53 k 0
    ·linarith only[i6,j0,i7,i9,i8,ut,ay,ez,D,l,b1,F]
    ·rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩
     ·obtain W|W:=h.byR74 0;linarith only[j1,D,l,b1,W];obtain V|V:=ubS (ubj a) (by decide) 1;linarith only[i6,i7,i8,ut,ay,az,D,b1,F,K,W,V];linarith only[i6,j1,i7,i9,i8,ut,ez,D,F,K,V]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
      linarith only[i6,j2,i7,i8,yn,kz,K,b8,ve,vr,vw]
   ·obtain F|F:=step53 k 0
    ·linarith only[i6,j0,i7,i9,i8,ut,ay,ez,D,l,b1,F]
    ·rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩
     ·obtain W|W:=h.byR74 0;linarith only[j1,D,l,b1,W];obtain V|V:=ubS (ubj a) (by decide) 1;linarith only[i6,i7,i8,ut,ay,az,D,b1,F,K,W,V];linarith only[i6,j1,i7,i9,i8,ut,ez,D,F,K,V]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
      linarith only[i6,j2,i7,i8,yn,kz,K,b8,ve,vr,vw]
  ·linarith only[i6,h.q.he.1,j0,j2,i7,un,ut,yn,ay,erz,az,D]
  ·linarith only[i6,j1,j0,i7,i9,un,ut,yn,ez,kwz,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,un,ut,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.bi
  have i7:=h.q.hc
  have i8:=h.pay.pole.1
  have i9:=h.q.hv.1
  have j0:=h.q.he.1
  have j1:=h.so
  have j2:=h.q.hi
  have j3:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain D|D:=ubV hb0 (by decide) 2
  ·obtain I|I:=step53 w 38;obtain F|F:=ubV hb0 (by decide) 1;linarith only[j3,i9,j1,un,ut,yn,cm,hg,ie,la,hw,high.eq,F];linarith only[j2,h.q.ha,i6,un,ut,av,yn,cm,hg,ie,high.eq,I,F];rcases h.bucket hg with F|⟨F,a1⟩|⟨F,a1⟩|⟨F,a1⟩;rcases h.ueM high.toHigh53 with ⟨K,a0⟩|K|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩;linarith only[i7,j0,i9,i6,j1,av,ay,ie,high.eq,D,I,F,K];obtain W|W:=step53 e 0;linarith only[i9,h.b0,j1,ie,high.eq,D,I,F,K,W];obtain V|V:=h.byR74 12;linarith only[i7,j3,i9,h.q.hv.2,un,ut,yn,hg,la,high.eq,D,I,V];linarith only[high.eq,I,F,K,W,V];obtain W|W:=ubS (ubj a) (by decide) 0;linarith only[ay,a0,W];obtain V|V:=h.byR74 13;obtain s|s:=step53 w 39;linarith only[i7,i6,j1,i8,ut,hg,ie,high.eq,D,a0,W,V,s];linarith only[i7,i9,i6,j1,i8,ut,ay,ie,high.eq,D,F,V,s];obtain s|s:=ubS (ubj a) (by decide) 1;linarith only[i7,j0,j2,i6,j1,i8,ut,ay,ie,high.eq,F,V,s];linarith only[i7,j0,i9,i6,j1,i8,ut,ya,hg,ie,high.eq,D,s];linarith only[i7,j3,i9,h.b0,i6,j1,i8,ut,ay,hg,high.eq,D,a3];linarith only[j3,i9,j1,un,ut,yn,ie,la,hw,high.eq,D,F,a1];linarith only[i9,h.q.hv.2,h.q.ha,h.b0,j1,hw,high.eq,D,F];linarith only[i9,h.q.hv.2,h.q.ha,h.b0,j1,hw,high.eq,D,F]
  ·rcases h.bucket hg with I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with F|F|F;rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩;rcases h.ubv high.toHigh53 with ⟨W,b2⟩|⟨W,b2,b6,c7⟩|⟨W,b2,b6,c7⟩|⟨W,b2,b6,c7,g7⟩|⟨W,b2,b6,c7,g7⟩;linarith only[i7,j2,i6,av,yn,ay,ie,lm,high.eq,D,I,K,W];obtain V|V:=h.byR74 10;linarith only[i7,i6,i8,ut,yn,ya,high.eq,D,I,K,b2,b6,V];linarith only[i7,j0,j2,i6,i8,ut,ay,high.eq,D,I,K,b2,V];linarith only[i7,j3,i6,i8,ut,yn,ay,lm,high.eq,D,I,K,b2];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[i9,ay,ie,lm,high.eq,b2,V];obtain s|s:=step53 k 26;linarith only[i7,i6,i8,ut,ay,ie,lm,high.eq,D,I,K,V,s];linarith only[i7,j0,i6,i8,ut,ay,ie,high.eq,I,F,K,V,s];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[i9,ay,ie,lm,high.eq,b2,V];obtain s|s:=step53 k 26;linarith only[i7,i6,i8,ut,ay,ie,lm,high.eq,D,I,K,V,s];linarith only[i7,j0,i6,i8,ut,ay,ie,high.eq,I,F,K,V,s];linarith only[i7,j2,i6,i8,yn,ie,high.eq,high.w2,D,I,K,a0,b8];rcases h.ubv high.toHigh53 with ⟨K,a0⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9,c5⟩|⟨K,a0,a3,a9,c5⟩;linarith only[i7,j0,i6,un,av,yn,ie,lm,high.eq,D,I,F,K];obtain W|W:=h.byR74 10;linarith only[i7,i6,i8,un,av,yn,ie,lm,high.eq,D,I,F,W];linarith only[i7,j0,j2,i6,i8,un,av,yn,high.eq,D,I,F,W];linarith only[i7,j3,i6,i8,un,av,yn,lm,high.eq,D,I,F,a0];linarith only[i9,ie,lm,high.eq,F,a0];linarith only[i9,ie,lm,high.eq,F,a0];rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩;rcases h.ueM high.toHigh53 with ⟨W,b2⟩|W|⟨W,b2,b6,c7⟩|⟨W,b2,b6,c7⟩;linarith only[i7,j0,i6,um,ay,ie,lm,high.w5,D,I,F,K,W];linarith only[F,W];linarith only[i7,j0,i9,i6,i8,ut,ay,ie,high.eq,D,I,F,b6];rcases h.ubv high.toHigh53 with ⟨V,c8⟩|⟨V,c8,d2,d3⟩|⟨V,c8,d2,d3⟩|⟨V,c8,d2,d3,d5⟩|⟨V,c8,d2,d3,d5⟩;linarith only[W,V];linarith only[i7,j2,i6,i8,ut,ay,high.eq,D,I,F,K,b6,c8];linarith only[i7,j3,i6,i8,ut,ay,high.eq,high.w5,D,I,F,K,c8];obtain s|s:=ubS (ubj a) (by decide) 1;linarith only[ay,F,s];obtain a5|a5:=h.byR74 11;linarith only[i7,i6,i8,ut,ya,ie,high.eq,high.w5,D,I,K,s,a5];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with a8|a8|a8;linarith only[i7,i6,i8,ut,ay,ie,high.eq,high.w5,D,I,K,a5,a8];linarith only[j2,ie,high.eq,I,b6,a5,a8];linarith only[i7,j0,i6,i8,ut,ay,ie,high.eq,high.w5,D,I,K,a8];obtain s|s:=ubS (ubj a) (by decide) 1;linarith only[ay,F,s];obtain a5|a5:=h.byR74 11;linarith only[i7,i6,i8,ut,ya,ie,high.eq,high.w5,D,I,K,s,a5];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with a8|a8|a8;linarith only[i7,i6,i8,ut,ay,ie,high.eq,high.w5,D,I,K,a5,a8];linarith only[j2,ie,high.eq,I,b6,a5,a8];linarith only[i7,j0,i6,i8,ut,ay,ie,high.eq,high.w5,D,I,K,a8];linarith only[F,a0];linarith only[j0,i9,i6,j1,un,ut,yn,ie,lm,high.eq,high.w2,I,l];linarith only[j0,i9,i6,j1,un,ut,yn,ie,lm,high.eq,high.w2,I,l];linarith only[j0,i9,i6,j1,un,ut,yn,cm,ie,lm,high.eq,high.w2,l]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitBranchE32rangei0b068

section UnitBranchA128Cert0x66
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uAnI {P:ℤ} (hp0:128≤P):Rules53 .a P ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.hc
  have i7:=h.bi
  have i8:=h.q.hi
  have i9:=h.q.hL
  have j0:=h.cz
  have j1:=h.so
  have j2:=h.pay.pole.1
  have j3:=h.q.hv.1
  have j4:=h.q.he.2
  have j5:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨Q,S,j,a6⟩|⟨Q,S,j,a6,c0⟩|⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S,j⟩|⟨Q,S⟩
  ·linarith only[i6,i8,j3,i7,j1,j0,un,ut,ezr,erz,Q,S,a6]
  ·linarith only[i6,i8,j3,i7,j1,un,ut,hmin,ezr,erz,Q,S,a6,c0]
  ·linarith only[i6,i9,j5,i8,h.q.hr,i7,j0,un,ut,hmin,ezr,erz,Q,S]
  ·linarith only[i6,i9,j5,i8,j3,i7,un,ut,hmin,ezr,erz,Q,S,j]
  ·linarith only[i6,i9,j5,i8,i7,j0,un,ut,hmin,ezr,erz,hz.hw,Q,S]
  ·obtain D|D:=ubV hwke (by decide) (-1)
   ·linarith only[j3,ez,kwz,D]
   ·rcases h.neg hz with I|⟨I,l⟩
    ·rcases h.vCases with F|⟨F,a1,b5,b7,d0,c2⟩
     ·rcases h.ucJ with ⟨K,a0⟩|⟨K,a0⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩;linarith only[i6,i9,j4,i8,i7,j1,j0,uk,hmin,Q,j,D,F,K];obtain W|W:=ubS (ubj a) (by decide) 0;obtain V|V:=step53 e 0;linarith only[i6,i9,i8,j3,i7,j1,j0,j2,ut,hmin,Q,j,I,V];linarith only[i6,i9,i8,i7,j0,j2,ut,ay,hmin,Q,j,D,F,a0,W,V];obtain V|V:=step53 w 0;linarith only[i6,i9,i8,i7,j1,j0,j2,ut,hmin,Q,j,D,F,V];obtain s|s:=step53 k 0;linarith only[i6,i9,j3,i7,j1,j0,j2,ut,hmin,ez,Q,j,V,s];linarith only[i6,i9,i8,i7,j0,j2,ut,hmin,ez,Q,j,F,V,s];linarith only[i6,i9,j4,i8,i7,j1,j0,j2,ut,hmin,Q,j,F,a0,a3];linarith only[i6,i9,j4,i8,i7,j1,j0,j2,ut,hmin,Q,j,F,a0,a3];linarith only[i6,i9,j4,i8,i7,j1,j0,j2,ut,hmin,Q,j,F,a0,a3];linarith only[i6,i9,j4,i8,i7,j1,j0,j2,ut,hmin,Q,j,F,a0,a3];linarith only[i6,i9,j4,i8,i7,j1,j0,j2,ut,hmin,Q,j,F,a0,a3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[i6,i9,i8,i7,j0,j2,hmin,Q,j,I,F,b7,c2,ve]
    ·rcases h.vCases with F|⟨F,a1,b5,b7,d0,c2⟩
     ·linarith only[i6,i9,j5,i8,i7,j0,un,ut,hmin,Q,j,D,I,F]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      obtain K|K:=ubV hwke (by decide) 0;linarith only[l,F,ve,K];linarith only[i6,i9,j5,i8,i7,j0,j2,hmin,Q,j,I,F,c2,K]
  ·linarith only[i6,i9,i8,i7,j1,un,ut,hmin,ez,kz,kwz,Q,S,j]
  ·linarith only[i6,i9,i8,h.q.hK,i7,j0,un,ut,hmin,ez,kz,kwz,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S,j⟩|⟨Q,S⟩;rcases hf with D|D;linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,S,D];linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,ie,Q,S,D];rcases hf with D|D;linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,Q,j,D];linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,ie,S,j,D];linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,ie,gr,her,Q,S,j];linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,ie,gr,her,hw,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.hi
  have i7:=h.bi
  have i8:=h.so
  have i9:=h.cz
  have j0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,N⟩|⟨J,N,U,a2⟩|⟨J,N,U,a2⟩|⟨J,N,U⟩;rcases nu with D|D;linarith only[j0,i6,i7,i8,i9,un,ut,uv,av,hmin,hg,ie,hk,hL,J,N,D];linarith only[j0,i6,i7,i8,i9,un,ut,uv,hmin,hg,ie,hk,hL,J,N,D];rcases nu with D|D;linarith only[j0,i6,i7,i8,i9,un,ut,uv,av,hmin,hg,ie,hk,J,N,a2,D];linarith only[j0,i6,i7,i8,i9,un,ut,uv,hmin,hg,ie,hk,J,N,a2,D];rcases nu with D|D;linarith only[j0,i6,i7,i8,i9,un,ut,uv,av,hmin,hg,ie,hs,J,N,a2,D];linarith only[j0,i6,i7,i8,i9,un,ut,uv,hmin,hg,ie,hk,lmu,J,a2,D];linarith only[j0,h.q.he.1,i6,h.q.hs,i7,i8,i9,un,ut,hmin,hk,rv,O,J,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[i6,i7,i8,i9,un,ut,uv,av,cm,hmin,ie,hs,rv,lmu,O,y,D];rcases uca nuq with I|⟨I,l⟩;linarith only[i6,i7,i8,i9,un,ut,uv,cm,hmin,ie,hk,lmu,O,y,D,I];rcases h.bucket hg with F|⟨F,a1⟩|⟨F,a1⟩|⟨F,a1⟩;linarith only[hmin,O,F];linarith only[i6,i7,i8,i9,un,ut,hmin,ie,hk,rv,O,y,D,I,l,a1];linarith only[i6,i7,i8,i9,un,ut,cm,hmin,ie,hk,rv,y,D,I,l,F];linarith only[i6,i7,i8,i9,un,ut,cm,hmin,ie,hk,rv,y,D,I,l,a1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.cz
  have i7:=h.q.hi
  have i8:=h.bi
  have i9:=h.q.hc
  have j0:=h.q.hL
  have j1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,N,U,a2⟩|⟨J,N,U⟩|⟨J,N,U⟩|⟨J,N⟩|⟨J,N,U,a2⟩|⟨J,N,U⟩|⟨J,N,U,_⟩|⟨J,N⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,J]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,J]
   ·linarith only[i9,h.q.hv.1,h.b0,h.so,i6,un,ut,hmin,hg,ie,la,hw,high.eq,J,N,U]
   ·linarith only[i9,j0,i7,i8,i6,un,ut,uv,av,hmin,hg,ie,la,high.eq,J,N]
   ·linarith only[i9,i7,i8,i6,un,ut,uv,av,hmin,hg,ie,la,high.eq,J,N,a2]
   ·linarith only[i9,j0,i7,i8,i6,un,ut,uv,av,hmin,hg,ie,la,high.eq,J,U]
   ·rcases h.ubv high with ⟨D,B⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7,c4⟩|⟨D,B,o,a7,c4⟩;linarith only[i9,i7,i8,i6,uv,av,hmin,ie,lm,high.eq,high.w2,O,J,N,U,D];linarith only[i9,i7,i8,i6,j1,ut,hmin,ie,high.eq,high.w2,O,J,N,U,B,o];rcases h.vCases with I|⟨I,l,b1,b4,c3,c1⟩;linarith only[i9,i7,h.q.ha,i8,i6,j1,ut,hmin,lm,high.eq,O,J,N,U,B,I];linarith only[h.q.he.2,i7,high.w2,o,I,l];linarith only[i9,i7,i8,i6,j1,ut,hmin,ie,lm,high.eq,O,J,N,U,B,o];linarith only[i9,i7,i8,i6,j1,ut,hmin,ie,lm,high.eq,O,J,N,U,B,o]
   ·rcases se O J with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[i9,j0,i7,i8,i6,un,ut,uv,hmin,ie,high.w2,high.w5,O,J,N]
    ·linarith only[i9,j0,i7,i8,i6,un,ut,uv,hmin,ie,high.w2,high.w5,O,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j0,i7,i8,i6,un,ut,uv,av,hmin,ie,la,high.eq,high.w2,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j0,i7,i8,i6,un,ut,uv,av,cm,hmin,ie,la,high.eq,high.w2,O,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j0,i7,i8,i6,un,ut,uv,av,hmin,ie,la,high.eq,high.w2,O,a4,y]
theorem uD0R {P:ℤ} (hp0:128≤P):Rules53 .a P ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.hc
  have i7:=h.bi
  have i8:=h.q.hi
  have i9:=h.q.hL
  have j0:=h.cz
  have j1:=h.so
  have j2:=h.pay.pole.1
  have j3:=h.q.hv.1
  have j4:=h.q.he.2
  have j5:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨Q,S,j,a6⟩|⟨Q,S,j,a6,c0⟩|⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S,j⟩|⟨Q,S⟩
  ·linarith only[i6,i8,j3,i7,j1,j0,un,ut,ezr,erz,Q,S,a6]
  ·linarith only[i6,i8,j3,i7,j1,un,ut,hmin,ezr,erz,Q,S,a6,c0]
  ·linarith only[i6,i9,j5,i8,h.q.hr,i7,j0,un,ut,hmin,ezr,erz,Q,S]
  ·linarith only[i6,i9,j5,i8,j3,i7,un,ut,hmin,ezr,erz,Q,S,j]
  ·linarith only[i6,i9,j5,i8,i7,j0,un,ut,hmin,ezr,erz,hz.hw,Q,S]
  ·obtain D|D:=ubV hwke (by decide) (-1)
   ·linarith only[j3,ez,kwz,D]
   ·rcases h.neg hz with I|⟨I,l⟩
    ·rcases h.vCases with F|⟨F,a1,b5,b7,d0,c2⟩
     ·rcases h.ucJ with ⟨K,a0⟩|⟨K,a0⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩;linarith only[i6,i9,j4,i8,i7,j1,j0,uk,hmin,Q,j,D,F,K];obtain W|W:=ubS (ubj a) (by decide) 0;obtain V|V:=step53 e 0;linarith only[i6,i9,i8,j3,i7,j1,j0,j2,ut,hmin,Q,j,I,V];linarith only[i6,i9,i8,i7,j0,j2,ut,ay,hmin,Q,j,D,F,a0,W,V];obtain V|V:=step53 w 0;linarith only[i6,i9,i8,i7,j1,j0,j2,ut,hmin,Q,j,D,F,V];obtain s|s:=step53 k 0;linarith only[i6,i9,j3,i7,j1,j0,j2,ut,hmin,ez,Q,j,V,s];linarith only[i6,i9,i8,i7,j0,j2,ut,hmin,ez,Q,j,F,V,s];linarith only[i6,i9,j4,i8,i7,j1,j0,j2,ut,hmin,Q,j,F,a0,a3];linarith only[i6,i9,j4,i8,i7,j1,j0,j2,ut,hmin,Q,j,F,a0,a3];linarith only[i6,i9,j4,i8,i7,j1,j0,j2,ut,hmin,Q,j,F,a0,a3];linarith only[i6,i9,j4,i8,i7,j1,j0,j2,ut,hmin,Q,j,F,a0,a3];linarith only[i6,i9,j4,i8,i7,j1,j0,j2,ut,hmin,Q,j,F,a0,a3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[i6,i9,i8,i7,j0,j2,hmin,Q,j,I,F,b7,c2,ve]
    ·rcases h.vCases with F|⟨F,a1,b5,b7,d0,c2⟩
     ·linarith only[i6,i9,j5,i8,i7,j0,un,ut,hmin,Q,j,D,I,F]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      obtain K|K:=ubV hwke (by decide) 0;linarith only[l,F,ve,K];linarith only[i6,i9,j5,i8,i7,j0,j2,hmin,Q,j,I,F,c2,K]
  ·linarith only[i6,i9,i8,i7,j1,un,ut,hmin,ez,kz,kwz,Q,S,j]
  ·linarith only[i6,i9,i8,h.q.hK,i7,j0,un,ut,hmin,ez,kz,kwz,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S,j⟩|⟨Q,S⟩;rcases hf with D|D;linarith only[h.q.hc,h.q.hL,i6,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,S,D];linarith only[h.q.hc,h.q.hL,i6,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,Q,S,D];rcases hf with D|D;linarith only[h.q.hc,h.q.hL,i6,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,Q,j,D];linarith only[h.q.hc,h.q.hL,i6,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,S,j,D];linarith only[i6,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,gr,her,Q,S,j];linarith only[h.q.hL,i6,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.he.2
  have i7:=h.q.hi
  have i8:=h.bi
  have i9:=h.cz
  have j0:=h.so
  have j1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,N⟩|⟨J,N,U,a2⟩|⟨J,N,U,a2⟩|⟨J,N,U⟩
   ·rcases nu with D|D;linarith only[j1,i6,i7,i8,j0,i9,un,ut,uv,av,hmin,hg,hk,hL,J,N,D];linarith only[j1,i6,i7,i8,j0,i9,un,ut,uv,hmin,hg,hk,hL,J,N,D]
   ·rcases nu with D|D;linarith only[j1,i6,i7,i8,j0,i9,un,ut,uv,av,hmin,hg,hk,J,N,a2,D];linarith only[j1,i6,i7,i8,j0,i9,un,ut,uv,hmin,hg,hk,J,N,a2,D]
   ·rcases nu with D|D;linarith only[j1,i6,i7,i8,j0,i9,un,ut,uv,av,hmin,hg,hs,lmu,J,a2,D];linarith only[j1,i6,i7,i8,j0,i9,un,ut,uv,hmin,hg,hk,lmu,J,a2,D]
   ·rcases h.vCases with D|⟨D,B,o,a7,c4,c9⟩
    ·obtain I|I:=step53 w 0;linarith only[j1,i7,h.q.hr,i8,i9,re,un,ut,hmin,hk,O,J,U,D,I];obtain F|F:=step53 k 0;linarith only[j1,i6,h.q.hv.1,i8,j0,i9,re,un,ut,hmin,O,J,U,I,F];linarith only[j1,i6,i7,i8,i9,un,ut,hmin,hk,O,J,U,D,I,F]
    ·have vr:=hv D
     obtain I|I:=h.byR74 0;linarith only[i6,vr,I];obtain F|F:=step53 k 2;linarith only[i7,ie,hk,D,a7,I,F];linarith only[j1,i6,i7,i8,i9,h.pay.pole.1,hmin,hk,O,J,U,D,c9,I,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[i6,i7,i8,j0,i9,un,ut,uv,av,cm,hmin,hs,rv,lmu,O,y,D]
   ·rcases uca nuq with I|⟨I,l⟩
    ·linarith only[i6,i7,i8,j0,i9,un,ut,uv,cm,hmin,hk,lmu,O,y,D,I]
    ·rcases h.bucket hg with F|⟨F,a1⟩|⟨F,a1⟩|⟨F,a1⟩
     ·linarith only[hmin,O,F]
     ·linarith only[i6,i7,i8,j0,i9,un,ut,ue,hmin,hk,rv,O,y,I,l,a1]
     ·rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩
      ·obtain W|W:=step53 w 0;linarith only[i7,i8,i9,re,un,ut,cm,hmin,hk,y,D,I,l,F,K,W];obtain V|V:=step53 k 0;linarith only[i6,h.q.hv.1,i8,j0,i9,re,un,ut,cm,hmin,y,I,l,F,W,V];linarith only[i6,i7,i8,i9,un,ut,cm,hmin,hk,y,I,l,F,K,W,V]
      ·have vr:=hv K
       obtain W|W:=h.byR74 0;linarith only[i6,vr,W];obtain V|V:=step53 k 2;linarith only[i7,ie,hk,K,a9,W,V];linarith only[i6,i7,i8,i9,h.pay.pole.1,cm,hmin,hk,y,I,l,F,K,b8,W,V]
     ·linarith only[i6,i7,i8,j0,i9,un,ut,ue,cm,hmin,hk,rv,y,I,l,a1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.cz
  have i7:=h.q.hi
  have i8:=h.bi
  have i9:=h.q.he.2
  have j0:=h.q.hc
  have j1:=h.q.hL
  have j2:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,N,U,a2⟩|⟨J,N,U⟩|⟨J,N,U⟩|⟨J,N⟩|⟨J,N,U,a2⟩|⟨J,N,U⟩|⟨J,N,U,_⟩|⟨J,N⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,J]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,J]
   ·linarith only[j0,i9,h.q.hv.1,h.q.hv.2,h.so,i6,un,ut,hmin,hg,la,hw,high.eq,J,N,U]
   ·linarith only[j0,j1,i9,i7,i8,i6,un,ut,uv,av,hmin,hg,la,high.eq,J,N]
   ·linarith only[j0,i9,i7,i8,i6,un,ut,uv,av,hmin,hg,la,high.eq,J,N,a2]
   ·linarith only[j0,j1,i9,i7,i8,i6,un,ut,uv,av,hmin,hg,la,high.eq,J,U]
   ·rcases h.ubv high with ⟨D,B⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7,c4⟩|⟨D,B,o,a7,c4⟩;linarith only[j0,i9,i7,i8,i6,uv,av,hmin,lm,high.eq,high.w2,O,J,N,U,D];rcases h.vCases with I|⟨I,l,b1,b4,c3,c1⟩;linarith only[j0,i7,i8,i6,j2,ut,yn,ya,hmin,lm,high.eq,O,J,N,U,o,I];linarith only[j0,i9,i7,i8,i6,j2,hmin,high.eq,high.w2,O,J,N,U,I,l,c1];rcases h.vCases with I|⟨I,l,b1,b4,c3,c1⟩;linarith only[j0,i9,i7,h.q.ha,i8,i6,j2,ut,hmin,lm,high.eq,O,J,N,U,I];linarith only[i9,i7,high.w2,o,I,l];linarith only[j0,i7,i8,i6,j2,ut,hmin,ie,lm,high.eq,O,J,N,U,B,o];linarith only[j0,i7,i8,i6,j2,ut,hmin,ie,lm,high.eq,O,J,N,U,B,o]
   ·rcases se O J with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[j0,j1,i9,i7,i8,i6,un,ut,uv,hmin,high.w2,high.w5,O,J,N]
    ·linarith only[j0,j1,i9,i7,i8,i6,un,ut,uv,hmin,high.w2,high.w5,O,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j1,i9,i7,i8,i6,un,ut,uv,av,hmin,la,high.eq,high.w2,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j1,i9,i7,i8,i6,un,ut,uv,av,cm,hmin,la,high.eq,high.w2,O,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j1,i9,i7,i8,i6,un,ut,uv,av,hmin,la,high.eq,high.w2,O,a4,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitBranchA128Cert0x66

section UnitBranchA32Cert0x66
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCrL:Rules53 .a 32 ⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.hc
  have i7:=h.bi
  have i8:=h.pay.pole.1
  have i9:=h.cz
  have j0:=h.q.hv.2
  have j1:=h.q.he.1
  have j2:=h.q.hL
  have j3:=h.so
  have j4:=h.q.hi
  have j5:=h.q.hr
  have j6:=h.q.hv.1
  have j7:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨Q,S,j,a6⟩|⟨Q,S,j,a6,c0⟩|⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S,j⟩|⟨Q,S⟩
  ·rcases h.ucJ with ⟨D,B⟩|⟨D,B⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩
   ·linarith only[i6,j1,j0,j5,i7,j3,i9,un,ezr,Q,S,a6,D]
   ·obtain I|I:=step53 k (-1)
    ·linarith only[i6,j1,j6,j0,j3,i9,i8,re,ut,Q,S,a6,I]
    ·rcases h.vCases with F|⟨F,a1,b5,b7,d0,c2⟩
     ·linarith only[i6,j4,j5,i7,i9,i8,re,ut,erz,S,a6,I,F]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[i6,j4,i7,i9,i8,Q,S,a6,B,F,a1,c2,ve,vr]
   ·linarith only[i6,j1,j0,i7,i9,i8,ut,av,erz,Q,S,a6,B,o]
   ·linarith only[i6,j1,j0,i7,i9,i8,ut,av,erz,Q,S,a6,B,o]
   ·linarith only[i6,j1,j0,i7,i9,i8,ut,av,erz,Q,S,a6,B,o]
   ·linarith only[i6,j1,j0,i7,i9,i8,ut,av,erz,Q,S,a6,B,o]
   ·linarith only[i6,j1,j0,i7,i9,i8,ut,av,erz,Q,S,a6,B,o]
  ·rcases h.ucJ with ⟨D,B⟩|⟨D,B⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩
   ·linarith only[i6,j1,j0,j5,i7,j3,un,ezr,Q,S,a6,c0,D]
   ·obtain I|I:=step53 k (-1)
    ·linarith only[i6,j1,j6,j0,j3,i8,re,ut,Q,S,a6,c0,I]
    ·rcases h.vCases with F|⟨F,a1,b5,b7,d0,c2⟩
     ·linarith only[i6,j4,j5,i7,i8,re,ut,erz,S,a6,c0,I,F]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[i6,j4,i7,i8,Q,S,a6,c0,B,F,a1,c2,ve,vr]
   ·linarith only[i6,j1,j0,i7,i8,ut,av,erz,Q,S,a6,c0,B,o]
   ·linarith only[i6,j1,j0,i7,i8,ut,av,erz,Q,S,a6,c0,B,o]
   ·linarith only[i6,j1,j0,i7,i8,ut,av,erz,Q,S,a6,c0,B,o]
   ·linarith only[i6,j1,j0,i7,i8,ut,av,erz,Q,S,a6,c0,B,o]
   ·linarith only[i6,j1,j0,i7,i8,ut,av,erz,Q,S,a6,c0,B,o]
  ·linarith only[i6,j2,j1,j0,j5,i7,i9,un,ut,ezr,erz,Q,S]
  ·linarith only[i6,j2,j1,j0,j5,i7,un,ut,ezr,erz,Q,S,j]
  ·linarith only[i6,j2,j1,j0,j5,i7,i9,un,ut,ezr,erz,Q,S]
  ·obtain D|D:=h.byR74 3
   ·linarith only[j6,ez,kwz,Q,D]
   ·rcases h.neg hz with I|⟨I,l⟩
    ·rcases h.vCases with F|⟨F,a1,b5,b7,d0,c2⟩
     ·rcases h.ucJ with ⟨K,a0⟩|⟨K,a0⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩;linarith only[i6,j2,j1,j0,i7,j3,i9,uk,Q,j,D,F,K];obtain W|W:=step53 k (-1);linarith only[i6,j2,j1,j6,j0,j3,i9,i8,ut,Q,j,D,W];linarith only[i6,j2,j4,i7,j3,i9,i8,ut,Q,j,D,F,W];linarith only[i6,j2,j7,i7,j3,i9,i8,ut,ez,Q,j,F,a0,a3];linarith only[i6,j2,j7,i7,j3,i9,i8,ut,ez,Q,j,F,a0,a3];linarith only[i6,j2,j7,i7,j3,i9,i8,ut,ez,Q,j,F,a0,a3];linarith only[i6,j2,j7,i7,j3,i9,i8,ut,ez,Q,j,F,a0,a3];linarith only[i6,j2,j7,i7,j3,i9,i8,ut,ez,Q,j,F,a0,a3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[i6,j2,j4,i7,i9,i8,Q,j,I,F,b7,c2,ve]
    ·obtain F|F:=h.byR74 4
     ·rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩
      ·linarith only[i6,j2,j4,i7,i9,un,ut,Q,j,D,I,l,K]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
       linarith only[Q,l,F,K,ve]
     ·linarith only[i6,j2,j1,j4,i7,i9,un,ut,uv,Q,j,I,F]
  ·linarith only[i6,j2,j6,j0,i7,un,ut,ez,kz,kwz,Q,S,j]
  ·linarith only[i6,j2,j0,i7,j3,i9,un,ut,ez,kz,kwz,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i9:=h.q.he.2
  have j0:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S,j⟩|⟨Q,S⟩;rcases hf with D|D;linarith only[h.q.hL,i9,j0,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,S,D];linarith only[h.q.hL,i9,j0,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,Q,S,D];rcases hf with D|D;linarith only[h.q.hL,i9,j0,h.bi,h.so,h.cz,un,ut,uv,cm,hg,Q,j,D];linarith only[h.q.hL,i9,j0,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,S,j,D];linarith only[j0,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,Q,S,j];linarith only[h.q.hL,i9,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.bi
  have i7:=h.cz
  have i8:=h.q.he.2
  have i9:=h.q.hv.2
  have j0:=h.so
  have j1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,N⟩|⟨J,N,U,a2⟩|⟨J,N,U,a2⟩|⟨J,N,U⟩
   ·rcases nu with D|D;linarith only[j1,i8,i9,h.q.ha,i6,j0,i7,un,ut,av,hg,hk,hL,J,N,D];linarith only[j1,i8,i9,i6,j0,i7,un,ut,uv,hg,hk,hL,J,N,D]
   ·rcases nu with D|D;linarith only[j1,i8,i9,h.q.ha,i6,j0,i7,un,ut,av,hg,hk,J,N,a2,D];linarith only[j1,i8,i9,i6,j0,i7,un,ut,uv,hg,hk,J,N,a2,D]
   ·rcases nu with D|D;linarith only[j1,i8,i9,h.q.ha,i6,j0,i7,un,ut,av,hg,hk,J,N,a2,D];linarith only[j1,i8,i9,i6,j0,i7,un,ut,uv,hg,hk,J,N,a2,D]
   ·rcases h.vCases with D|⟨D,B,o,a7,c4,c9⟩
    ·obtain I|I:=step53 w 1;obtain F|F:=step53 k (-1);linarith only[h.q.hv.1,h.q.hs,re,ie,hk,I,F];linarith only[j1,h.q.hi,h.q.hr,i6,i7,re,un,ut,hs,O,J,U,D,F];linarith only[j1,i8,h.q.hv.1,i9,i6,j0,i7,un,ut,hk,O,J,U,I]
    ·have vr:=hv D
     obtain I|I:=h.byR74 0;linarith only[i8,vr,I];linarith only[j1,i9,i6,j0,i7,h.pay.pole.1,ie,hk,O,J,U,D,c9,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[i8,i9,h.q.ha,i6,j0,i7,re,un,ut,av,cm,hk,lmu,O,y,D]
   ·rcases h.bucket hg with I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩
    ·linarith only[O,I]
    ·linarith only[i8,i9,i6,j0,i7,re,un,ut,hk,rv,lmu,O,y,D,l]
    ·rcases uca nuq with F|⟨F,a1⟩
     ·linarith only[i8,i9,i6,j0,i7,un,ut,uv,hk,lmu,y,D,I,l,F]
     ·rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩
      ·obtain W|W:=step53 w 1;obtain V|V:=step53 k (-1);linarith only[h.q.hv.1,h.q.hs,re,ie,hk,W,V];linarith only[h.q.hi,h.q.hr,i6,i7,re,un,ut,hs,y,I,l,F,a1,K,V];linarith only[i8,h.q.hv.1,i9,i6,j0,i7,un,ut,hk,y,I,l,F,a1,W]
      ·have vr:=hv K
       obtain W|W:=h.byR74 0;linarith only[i8,vr,W];linarith only[i9,i6,j0,i7,h.pay.pole.1,ie,hk,y,I,l,F,a1,K,b8,W]
    ·linarith only[i8,i9,i6,j0,i7,re,un,ut,cm,hk,rv,lmu,y,D,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.hv.2
  have i7:=h.so
  have i8:=h.cz
  have i9:=h.q.he.2
  have j0:=h.bi
  have j1:=h.q.hc
  have j2:=h.q.hL
  have j3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,N,U,a2⟩|⟨J,N,U⟩|⟨J,N,U⟩|⟨J,N⟩|⟨J,N,U,a2⟩|⟨J,N,U⟩|⟨J,N,U,_⟩|⟨J,N⟩
   ·linarith only[j3,i6,h.q.ha,h.b0,i7,hg,hw,high.eq,J]
   ·linarith only[j3,i6,h.q.ha,h.b0,i7,hg,hw,high.eq,J]
   ·linarith only[j1,j3,i6,i7,i8,un,ut,hg,ie,la,hw,high.eq,J,N,U]
   ·linarith only[j1,j2,i9,i6,j0,i7,i8,un,ut,av,hg,la,high.eq,J,N]
   ·linarith only[j1,i9,i6,j0,i7,i8,un,ut,av,hg,la,high.eq,J,N,a2]
   ·obtain D|D:=h.byR74 11;rcases h.vCases with I|⟨I,l,b1,b4,c3,c1⟩;obtain F|F:=h.byR74 10;linarith only[i9,j3,i6,h.q.ha,h.b0,i7,hg,high.eq,J,F];rcases h.ueM high with ⟨K,a0⟩|K|⟨K,a0,a3,a9⟩|⟨K,a0,a3,a9⟩;linarith only[j1,j2,i6,j0,i7,i8,av,ie,high.eq,O,J,U,I,F,K];obtain W|W:=step53 k 20;linarith only[j3,h.b0,i7,ie,high.eq,O,J,F,K,W];linarith only[j1,j2,i9,h.q.hi,j0,i8,un,ut,O,J,U,I,F,W];linarith only[j1,j2,i9,j3,i6,i7,i8,h.pay.pole.1,ut,hg,high.eq,J,U,D,a0];linarith only[i9,j3,h.b0,i7,hg,high.eq,J,D,a3];linarith only[i9,hg,high.eq,J,D,l,b4];linarith only[j1,j2,i6,j0,i7,i8,un,ut,uv,ie,O,J,U,D]
   ·rcases h.vCases with D|⟨D,B,o,a7,c4,c9⟩;linarith only[j1,i9,i6,j0,i8,un,ut,lm,high.eq,high.w2,O,J,N,U,D];linarith only[j1,i9,i6,j0,i8,h.pay.pole.1,high.eq,high.w2,O,J,N,U,D,B,c9]
   ·rcases se O J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[j1,j2,i9,i6,j0,i8,un,ut,lm,high.eq,high.w2,high.w5,O,J,N]
    ·linarith only[j1,j2,i9,i6,j0,i8,un,ut,lm,high.eq,high.w2,high.w5,O,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j2,i9,i6,j0,i7,i8,un,ut,av,la,high.eq,high.w2,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j2,i9,i6,j0,i7,i8,un,ut,av,la,high.eq,high.w2,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j2,i9,i6,j0,i7,i8,un,ut,av,la,high.eq,high.w2,O,a4,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitBranchA32Cert0x66
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uD0T:Rules53 .f 32 ⟨32402856,16200099,-25212982,5805843,6801247,-12606491,-2361413,1178919,1786060,27570969,0,5000000000,-5210257,20,558406,0,99223⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.hc
  have i7:=h.q.hi
  have i8:=h.bi
  have i9:=h.cz
  have j0:=h.q.hL
  have j1:=h.pay.pole.1
  have j3:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[i6,i7,h.q.hv.1,i8,h.so,i9,un,ut,yn,ezr,erz,t0,l0,y0]
  ·linarith only[i6,j0,h.q.he.1,i7,h.q.hv.1,i8,i9,un,ut,yn,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   obtain D|D:=h.byR74 3
   ·linarith only[h.q.hv.1,ez,kwz,tf,D]
   ·obtain I|I:=ubV hb0 (by decide) (-2)
    ·linarith only[i6,j0,i7,i8,i9,un,ut,uk,yn,ez,kz,kwz,y0,I]
    ·rcases h.neg hz with F|⟨F,a1⟩
     ·rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩
      ·rcases h.ucJ with ⟨W,b2⟩|⟨W,b2⟩|⟨W,b2,b6,c7⟩|⟨W,b2,b6,c7⟩|⟨W,b2,b6,c7⟩|⟨W,b2,b6,c7⟩|⟨W,b2,b6,c7⟩;linarith only[i6,j0,j3,i7,i8,i9,av,uk,ay,az,y0,D,I,K,W];obtain V|V:=ubS (ubj a) (by decide) 0;obtain s|s:=step53 r 8;linarith only[i6,j0,i7,h.q.hK,i8,i9,j1,ut,yn,y0,D,I,K,s];linarith only[i6,j0,i7,i8,i9,j1,ut,ay,ez,y0,I,K,b2,V,s];obtain s|s:=step53 w 0;linarith only[i6,j0,h.q.he.1,i7,i8,i9,j1,ut,y0,D,I,K,V,s];linarith only[i6,j0,j3,i7,h.q.hv.1,i8,h.so,i9,j1,ut,tf,y0,V,s];linarith only[i6,j0,j3,i7,i8,h.so,i9,j1,ut,ay,tf,y0,K,b2,b6];linarith only[i6,j0,j3,i7,i8,h.so,i9,j1,ut,ay,tf,y0,K,b2,b6];linarith only[i6,j0,j3,i7,i8,h.so,i9,j1,ut,ay,tf,y0,K,b2,b6];linarith only[i6,j0,j3,i7,i8,h.so,i9,j1,ut,ay,tf,y0,K,b2,b6];linarith only[i6,j0,j3,i7,i8,h.so,i9,j1,ut,ay,tf,y0,K,b2,b6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
       linarith only[i6,j0,i7,i8,i9,j1,yn,tf,y0,F,K,a9,b8,ve]
     ·rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩
      ·linarith only[i6,j0,i7,i8,i9,un,ut,yn,y0,D,I,F,a1,K]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
       obtain W|W:=h.byR74 4;linarith only[tf,a1,K,ve,W];linarith only[i6,j0,h.q.he.1,i7,i8,i9,j1,yn,y0,I,F,K,b8,W]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i7:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨Q,S⟩|⟨Q,S⟩;rcases hf with D|D;rcases more (by omega) with I|I;linarith only[h.q.hL,i7,h.q.hi,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,S,D,I];linarith only[h.q.hL,i7,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,Q,S,I];rcases more (by omega) with I|I;linarith only[h.q.hL,i7,h.q.hi,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,Q,S,I];linarith only[h.q.hL,i7,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,Q,S,I];rcases hf with D|D;linarith only[h.q.hL,i7,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,Q,S,D];linarith only[h.q.hL,i7,h.q.hi,h.bi,h.cz,un,ut,av,yn,cm,hg,ie,ef,her,S,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.bi
  have i7:=h.cz
  have i8:=h.q.hi
  have j0:=h.q.he.1
  have j1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,N⟩|⟨J,N,U,a2⟩|⟨J,N,U,a2⟩|⟨J,N,U⟩;rcases nu with D|D;linarith only[j1,j0,i8,h.q.ha,i6,h.so,i7,un,ut,yn,hg,ie,hk,hL,J,N,D];linarith only[j1,j0,i8,i6,h.so,i7,un,ut,yn,hg,ie,hk,hL,J,N,D];rcases nu with D|D;linarith only[j1,j0,i8,h.q.ha,i6,h.so,i7,un,ut,yn,hg,ie,hk,J,N,a2,D];linarith only[j1,j0,i8,i6,h.so,i7,un,ut,yn,hg,ie,hk,J,N,a2,D];rcases nu with D|D;linarith only[j1,j0,i8,h.q.ha,i6,h.so,i7,un,ut,yn,hg,ie,hk,J,N,a2,D];linarith only[j1,j0,i8,i6,h.so,i7,un,ut,yn,hg,ie,hk,J,N,a2,D];linarith only[j1,i8,h.q.hr,h.q.hs,i6,i7,un,ut,yn,ie,hk,rv,O,J,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[j0,i8,h.q.ha,i6,h.so,i7,un,ut,yn,cm,ie,hs,rv,lmu,O,y,D];rcases h.bucket hg with I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩;linarith only[O,I];linarith only[j0,i8,i6,h.so,i7,un,ut,yn,ie,hk,rv,lmu,O,y,D,l];rcases uca nuq with F|⟨F,a1⟩;linarith only[h.q.hv.1,h.b0,i6,h.so,i7,un,ut,yn,ie,hk,lmu,y,D,I,l,F];linarith only[i8,h.q.hr,h.q.hs,i6,i7,un,ut,yn,ie,hk,rv,y,I,l,F,a1];linarith only[j0,i8,i6,h.so,i7,un,ut,yn,cm,ie,hk,rv,lmu,y,D,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.cz
  have i7:=h.q.hc
  have i8:=h.bi
  have i9:=h.q.hi
  have j0:=h.q.hL
  have j1:=h.q.he.1
  have j2:=h.q.hv.1
  have j5:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,N,U,a2⟩|⟨J,N,U⟩|⟨J,N,U⟩|⟨J,N⟩|⟨J,N,U,a2⟩|⟨J,N,U⟩|⟨J,N,U,_⟩|⟨J,N⟩
   ·linarith only[j2,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,J]
   ·linarith only[j2,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,J]
   ·linarith only[i7,j2,h.b0,h.so,i6,un,ut,yn,hg,ie,la,hw,high.eq,J,N,U]
   ·obtain D|D:=h.byR74 14;linarith only[i7,j0,j2,h.b0,i6,un,ut,av,yn,hg,ie,la,high.eq,J,N,D];obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[i7,j0,j1,i9,i8,i6,un,ut,ay,ie,high.eq,O,J,N,D,I];linarith only[i7,j0,j1,i9,i8,h.so,i6,un,ut,ie,O,J,N,D,I]
   ·linarith only[i7,j1,i9,i8,i6,un,ut,av,yn,hg,ie,la,high.eq,J,N,a2]
   ·obtain D|D:=step53 r 22;linarith only[i7,j0,j2,h.b0,i6,un,ut,av,yn,hg,ie,la,high.eq,J,U,D];obtain I|I:=h.byR74 11;rcases h.vCases with F|⟨F,a1,b5,b7,d0,c2⟩;linarith only[i7,j0,i9,i8,i6,un,ut,yn,hg,la,high.eq,J,U,D,I,F];linarith only[h.q.he.2,hg,high.eq,J,I,a1,b7];obtain F|F:=step53 w 42;obtain K|K:=ubS (ubj a) (by decide) 0;linarith only[i7,j0,j1,i9,i8,i6,un,ut,ay,ie,high.eq,O,J,U,I,K];linarith only[i7,j0,j1,i9,i8,i6,un,ut,ie,O,J,U,I,F,K];obtain K|K:=step53 k 21;linarith only[i7,j0,j2,h.b0,h.so,i6,un,ut,ay,ie,high.eq,O,J,U,I,K];linarith only[i7,j0,i9,i8,h.so,i6,un,ut,ay,ie,high.eq,O,J,U,F,K]
   ·rcases h.ubv high with ⟨D,B⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7,c4⟩|⟨D,B,o,a7,c4⟩;linarith only[i7,i9,i8,i6,av,yn,ay,ie,lm,high.eq,high.w2,O,J,N,U,D];obtain I|I:=h.byR74 10;linarith only[i7,h.q.he.2,j2,h.q.ha,i8,i6,j5,ut,yn,hg,high.eq,high.w2,J,N,U,I];rcases h.vCases with F|⟨F,a1,b5,b7,d0,c2⟩;linarith only[i7,j1,i9,i8,i6,j5,ut,yn,high.eq,O,J,N,U,B,I,F];linarith only[i7,i9,i8,i6,j5,yn,ie,high.eq,O,J,N,U,I,F,a1,c2];linarith only[i7,i9,i8,i6,j5,ut,ay,ie,high.eq,high.w2,high.w5,O,J,N,U,B];obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[j2,ay,ie,lm,high.eq,B,I];linarith only[i7,i9,i8,i6,j5,ut,ie,lm,high.eq,O,J,N,U,B,o,I];obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[j2,ay,ie,lm,high.eq,B,I];linarith only[i7,i9,i8,i6,j5,ut,ie,lm,high.eq,O,J,N,U,B,o,I]
   ·rcases se O J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[i7,j0,j1,i9,i8,i6,un,ut,yn,ie,lm,high.eq,high.w2,O,J,y7]
    ·linarith only[i7,j0,j1,i9,i8,i6,un,ut,yn,ie,lm,high.eq,high.w2,O,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j0,j1,i9,i8,i6,un,ut,av,yn,ie,lm,la,high.eq,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j0,j1,i9,i8,i6,un,ut,av,yn,ie,lm,la,high.eq,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j0,j1,i9,i8,i6,un,ut,av,yn,ie,lm,la,high.eq,O,a4,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
section UnitBranchP64lowi0b068
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uC9K:Rules53 .p 64 ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.hc
  have i7:=h.bi
  have i8:=h.q.hv.1
  have i9:=h.pay.pole.1
  have j0:=h.cz
  have j1:=h.so
  have j2:=h.q.hL
  have j3:=h.q.hX
  have j4:=h.q.hv.2
  have j5:=h.q.hi
  have j7:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨Q,S,j,a6⟩|⟨Q,S,j,a6,c0⟩|⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S,j⟩|⟨Q,S⟩
  ·rcases h.ucJ with ⟨D,B⟩|⟨D,B⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩
   ·linarith only[i6,i8,j4,i7,j1,j0,re,ez,ezr,Q,S,j,a6,D]
   ·obtain I|I:=step53 k (-1)
    ·linarith only[i6,i8,j4,h.q.hr,j1,j0,i9,re,ut,Q,S,j,a6,I]
    ·obtain F|F:=step53 r 0
     ·linarith only[i6,j5,i7,j0,i9,re,un,ezr,Q,S,j,a6,I,F]
     ·obtain K|K:=ubS (ubj a) (by decide) 0
      ·linarith only[i6,i8,i7,j0,i9,ut,ay,ez,erz,Q,S,j,a6,B,F,K]
      ·obtain W|W:=step53 e 0
       ·rcases h.vCases with V|⟨V,c8,d2,d3,d5,d6⟩
        ·linarith only[i6,i7,j1,j0,i9,ut,Q,S,j,a6,I,F,W,V]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
         linarith only[ya,K,c8]
       ·linarith only[i6,i8,i7,j0,i9,ut,ez,erz,Q,S,j,a6,F,W]
   ·linarith only[i6,i8,i7,j1,j0,i9,ut,ez,erz,Q,S,j,a6,B,o]
   ·linarith only[i6,i8,i7,j1,j0,i9,ut,ez,erz,Q,S,j,a6,B,o]
   ·linarith only[i6,i8,i7,j1,j0,i9,ut,ez,erz,Q,S,j,a6,B,o]
   ·linarith only[i6,i8,i7,j1,j0,i9,ut,ez,erz,Q,S,j,a6,B,o]
   ·linarith only[i6,i8,i7,j1,j0,i9,ut,ez,erz,Q,S,j,a6,B,o]
  ·rcases h.ucJ with ⟨D,B⟩|⟨D,B⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩
   ·linarith only[i6,i8,j4,i7,j1,re,ez,ezr,Q,S,j,a6,c0,D]
   ·obtain I|I:=step53 k (-1)
    ·linarith only[i6,i8,j4,h.q.hr,j1,i9,re,ut,Q,S,j,a6,c0,I]
    ·obtain F|F:=step53 r 0
     ·linarith only[i6,j5,i7,i9,re,un,ezr,Q,S,j,a6,c0,I,F]
     ·obtain K|K:=ubS (ubj a) (by decide) 0
      ·linarith only[i6,i8,i7,i9,ut,ay,ez,erz,Q,S,j,a6,c0,B,F,K]
      ·obtain W|W:=step53 e 0
       ·rcases h.vCases with V|⟨V,c8,d2,d3,d5,d6⟩
        ·linarith only[i6,i7,j1,i9,ut,Q,S,j,a6,c0,I,F,W,V]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
         linarith only[ya,K,c8]
       ·linarith only[i6,i8,i7,i9,ut,ez,erz,Q,S,j,a6,c0,F,W]
   ·linarith only[i6,i8,i7,j1,i9,ut,ez,erz,Q,S,j,a6,c0,B,o]
   ·linarith only[i6,i8,i7,j1,i9,ut,ez,erz,Q,S,j,a6,c0,B,o]
   ·linarith only[i6,i8,i7,j1,i9,ut,ez,erz,Q,S,j,a6,c0,B,o]
   ·linarith only[i6,i8,i7,j1,i9,ut,ez,erz,Q,S,j,a6,c0,B,o]
   ·linarith only[i6,i8,i7,j1,i9,ut,ez,erz,Q,S,j,a6,c0,B,o]
  ·linarith only[i6,j2,j3,i8,j4,h.q.hr,i7,j0,re,un,ut,erz,Q,S]
  ·linarith only[i6,j2,j3,i8,j4,h.q.hr,i7,re,un,ut,erz,Q,S,j]
  ·linarith only[i6,j2,j3,i8,j4,h.q.hr,i7,j0,re,un,ut,erz,Q,S]
  ·linarith only[i6,j2,i8,j4,i7,j1,j0,un,ut,ez,kwz,Q,S,j]
  ·linarith only[i6,j2,j3,i8,j4,i7,j1,un,ut,ez,kwz,Q,S,j]
  ·obtain D|D:=h.byR74 15
   ·linarith only[i8,ez,kwz,Q,D]
   ·obtain I|I:=ubV hb0 (by decide) (-3)
    ·linarith only[i6,j2,j3,i8,j4,i7,j1,j0,un,ut,ez,kwz,S,I]
    ·rcases h.ucJ with ⟨F,a1⟩|⟨F,a1⟩|⟨F,a1,b5,b7⟩|⟨F,a1,b5,b7⟩|⟨F,a1,b5,b7⟩|⟨F,a1,b5,b7⟩|⟨F,a1,b5,b7⟩
     ·linarith only[i6,j2,j3,h.q.he.1,i8,i7,j1,j0,uk,ez,Q,S,D,F]
     ·obtain K|K:=step53 k (-1)
      ·linarith only[i6,j2,j3,h.q.he.1,i8,j1,j0,i9,ut,ez,S,D,I,K]
      ·obtain W|W:=step53 a 1
       ·rcases h.vCases with V|⟨V,c8,d2,d3,d5,d6⟩
        ·obtain s|s:=step53 r 32;linarith only[i6,j2,j3,j5,i7,j0,i9,ut,Q,S,D,K,V,s];linarith only[i6,j2,j3,j5,i7,j0,i9,ut,ez,S,I,a1,W,V,s]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
         linarith only[i6,j2,j3,j4,i7,j0,i9,kz,Q,S,D,V,d6,ve]
       ·obtain V|V:=ubS (ubj a) (by decide) 0
        ·linarith only[ay,W,V]
        ·obtain s|s:=step53 r 32
         ·rcases h.vCases with a5|⟨a5,h0,h5,h6,h7,h8⟩
          ·linarith only[i6,j2,j3,j5,i7,j0,i9,ut,Q,S,D,K,s,a5]
          ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a5
           linarith only[W,h0]
         ·obtain a5|a5:=step53 w 0
          ·rcases h.vCases with a8|⟨a8,h1,h9,i0,i1,i2⟩
           ·linarith only[i6,j2,j3,j5,i7,j0,i9,ut,ez,S,I,s,a5,a8]
           ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
            linarith only[W,h1]
          ·obtain a8|a8:=step53 e 0
           ·rcases h.vCases with b3|⟨b3,h2,i3,h3,i4,i5⟩
            ·linarith only[i6,j2,j3,i7,j1,j0,i9,ut,Q,S,K,s,a8,b3]
            ·obtain ⟨ve,vr,vw,_⟩:=hz.hv b3
             linarith only[a1,a5,h2,h3]
           ·obtain b3|b3:=step53 k 0;linarith only[i8,h.b0,j1,ez,a5,a8,b3];linarith only[i6,j2,j3,j5,i7,j0,i9,ut,ez,Q,S,a5,a8,b3]
     ·linarith only[i6,j2,j3,j7,i8,i7,j1,j0,i9,ut,ez,Q,S,a1,b5]
     ·linarith only[i6,j2,j3,j7,i8,i7,j1,j0,i9,ut,ez,Q,S,a1,b5]
     ·linarith only[i6,j2,j3,j7,i8,i7,j1,j0,i9,ut,ez,Q,S,a1,b5]
     ·linarith only[i6,j2,j3,j7,i8,i7,j1,j0,i9,ut,ez,Q,S,a1,b5]
     ·linarith only[i6,j2,j3,j7,i8,i7,j1,j0,i9,ut,ez,Q,S,a1,b5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i7:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨Q,S⟩|⟨Q,S,j⟩|⟨Q,S,j⟩|⟨Q,S⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,i7,h.q.hK,h.bi,h.so,h.cz,un,ut,cm,hg,S,D];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,i7,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,Q,S,D];linarith only[h.q.hL,h.q.hX,h.q.hv.1,i7,h.bi,h.so,h.cz,un,ut,cm,ie,gr,her,S,j];rcases h.vCases with D|⟨D,B,o,a7,c4,c9⟩;linarith only[h.q.hX,h.q.he.2,i7,h.bi,h.so,h.cz,un,ut,cm,gr,hw,Q,S,j,D];linarith only[h.q.hX,i7,h.bi,h.so,h.cz,h.pay.pole.1,cm,ie,gr,her,Q,S,j,D,c9];linarith only[h.q.hL,h.q.hX,h.q.he.2,i7,h.bi,h.cz,un,ut,uv,cm,ef,gr,hw,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i9:=h.q.hv.1
  have j0:=h.q.hv.2
  have j1:=h.q.hc
  have j2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,N⟩|⟨J,N,U,a2⟩|⟨J,N,U,a2⟩|⟨J,N,U⟩
   ·rcases nu with D|D;linarith only[j1,j2,i9,j0,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,hL,hX,J,N,D];linarith only[j1,j2,i9,j0,h.bi,h.so,h.cz,un,ut,hg,hk,hL,hX,J,N,D]
   ·rcases nu with D|D;linarith only[j1,j2,i9,j0,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,J,N,U,a2,D];linarith only[j1,j2,i9,j0,h.bi,h.so,h.cz,un,ut,hg,hk,J,N,U,a2,D]
   ·rcases nu with D|D;linarith only[j1,j2,i9,j0,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,J,N,U,a2,D];linarith only[j1,j2,i9,j0,h.bi,h.so,h.cz,un,ut,hg,hk,J,N,U,a2,D]
   ·obtain D|D:=step53 w 1
    ·rcases h.vCases with I|⟨I,l,b1,b4,c3,c1⟩
     ·obtain F|F:=step53 k (-1);linarith only[i9,h.q.hs,re,ie,hk,D,F];linarith only[j1,h.bi,h.so,h.cz,re,un,ut,hk,O,J,N,U,D,I,F]
     ·have vr:=hv I
      linarith only[j1,j2,j0,h.bi,h.so,h.cz,h.pay.pole.1,hs,O,J,N,U,I,c1,vr]
    ·linarith only[j1,j2,i9,j0,h.bi,h.so,h.cz,un,ut,hk,O,J,N,U,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[j2,i9,j0,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hk,hX,lmu,xmu,O,y,D];linarith only[i9,j0,h.bi,h.so,h.cz,re,un,ut,cm,ie,hk,lmu,xmu,O,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have i6:=h.q.hv.2
  have i7:=h.cz
  have i8:=h.q.hv.1
  have i9:=h.bi
  have j0:=h.q.he.2
  have j1:=h.q.hX
  have j2:=h.q.hL
  have j3:=h.so
  have j4:=h.q.hc
  have j5:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,N,U,a2⟩|⟨J,N,U⟩|⟨J,N,U⟩|⟨J,N⟩|⟨J,N,U,a2⟩|⟨J,N,U⟩|⟨J,N,U,_⟩|⟨J,N⟩
   ·linarith only[i8,i6,h.q.ha,h.b0,j3,hg,hw,high.eq,J]
   ·linarith only[i8,i6,h.q.ha,h.b0,j3,hg,hw,high.eq,J]
   ·linarith only[j4,j1,i8,i6,j3,i7,un,ut,hg,ie,la,hw,high.eq,J,N,U]
   ·linarith only[j4,j2,j1,i8,i6,i9,j3,i7,un,ut,hg,ie,la,high.eq,J,N]
   ·obtain D|D:=step53 w 77;linarith only[j4,j0,i8,i6,h.q.ha,i9,i7,un,ut,hg,la,high.eq,N,U,a2,D];linarith only[j4,j0,i8,i6,i9,j3,i7,un,ut,O,J,N,U,a2,D]
   ·linarith only[j4,j2,i8,i6,i9,j3,i7,un,ut,hg,ie,la,high.eq,J,N,U]
   ·linarith only[j4,j1,j0,i8,i6,i9,i7,un,ut,lm,high.eq,high.w2,O,J,N,U]
   ·rcases se O J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,B⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7⟩|⟨D,B,o,a7,c4⟩|⟨D,B,o,a7,c4⟩;linarith only[j4,j2,j1,i6,i9,i7,uv,av,ie,lm,high.eq,high.w2,O,J,N,D];obtain I|I:=h.byR74 20;linarith only[j0,i8,i6,h.q.ha,hg,lm,I];rcases h.vCases with F|⟨F,a1,b5,b7,d0,c2⟩;linarith only[j4,j2,j1,j0,i9,i7,j5,ut,high.eq,O,J,N,B,o,I,F];linarith only[j4,j2,j1,j0,i6,i9,i7,j5,high.eq,high.w2,O,J,N,F,a1,c2];rcases h.vCases with I|⟨I,l,b1,b4,c3,c1⟩;linarith only[j4,j2,j1,j0,i9,i7,j5,ut,yn,ya,lm,high.eq,O,J,N,B,I];linarith only[j0,h.q.hi,high.w2,o,I,l];obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[i8,ay,ie,lm,high.eq,B,I];obtain F|F:=step53 k 68;linarith only[i8,i6,ie,lm,high.eq,O,J,F];linarith only[j4,j2,j1,i9,i7,j5,ut,ie,lm,high.eq,O,N,eq7,B,o,F];obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[i8,ay,ie,lm,high.eq,B,I];obtain F|F:=step53 k 68;linarith only[i8,i6,ie,lm,high.eq,O,J,F];linarith only[j4,j2,j1,i9,i7,j5,ut,ie,lm,high.eq,O,N,eq7,B,o,F]
    ·linarith only[j4,j2,j1,j0,i8,i6,i9,i7,un,ut,lm,high.eq,high.w2,O,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 O with D|⟨D,B⟩|D;linarith only[j2,j1,i8,i6,i9,j3,i7,un,ut,ie,la,high.eq,O,a4,y,D];linarith only[j1,i8,i6,i9,j3,i7,un,ut,ie,la,high.eq,O,a4,y,D,B];linarith only[j2,j1,j0,i8,i6,i9,i7,un,ut,lm,high.eq,high.w2,O,a4,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 O with D|⟨D,B,o⟩|D;linarith only[j2,j1,i8,i6,i9,j3,i7,un,ut,ie,la,high.eq,O,a4,y,D];rcases h.ubv high with ⟨I,l⟩|⟨I,l,b1,b4⟩|⟨I,l,b1,b4⟩|⟨I,l,b1,b4,c3⟩|⟨I,l,b1,b4,c3⟩;linarith only[j0,i8,i6,i9,j3,i7,av,la,high.eq,O,a4,y,D,B,o,I];obtain F|F:=h.byR74 63;linarith only[j0,i8,i6,h.q.ha,lm,O,F];rcases h.vCases with K|⟨K,a0,a3,a9,c5,b8⟩;linarith only[j0,i9,i7,j5,ut,high.eq,O,a4,y,D,B,o,l,b1,F,K];linarith only[j0,i6,i9,i7,j5,high.eq,high.w2,O,a4,y,D,B,o,K,a0,b8];rcases h.vCases with F|⟨F,a1,b5,b7,d0,c2⟩;obtain K|K:=step53 b 0;linarith only[h.q.hi,i7,j5,ut,lm,la,high.eq,O,a4,y,D,B,o,l,F,K];linarith only[j0,i9,l,F,K];linarith only[j0,h.q.hi,high.w2,b1,F,a1];linarith only[i8,i6,i9,j3,i7,j5,ut,ie,high.eq,O,a4,y,D,B,o,l];linarith only[i8,i6,i9,j3,i7,j5,ut,ie,high.eq,O,a4,y,D,B,o,l];linarith only[j2,j1,j0,i8,i6,i9,i7,un,ut,lm,high.eq,high.w2,O,a4,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j2,j1,i8,i6,i9,j3,i7,un,ut,cm,ie,lm,la,high.eq,a4,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitBranchP64lowi0b068

end
