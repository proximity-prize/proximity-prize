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
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
section ProofsFreshE12864
namespace ProximityPrize.SubmissionBinaryLower
private def Yk:FQ.R:=.le (.sub (.sub (.sub ZVO QlG) QAg) Zge) VS
private def Yy:FQ.R:=.le (.mulr Q3 3) Q0e
private def Ym:FQ.R:=.eq Q9 Qil
private def YD:FQ.R:=.eq QH QJ
private abbrev Ux:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩,⟨[Vi,Zh],[1,1]⟩]
private theorem Ue:FQ.allOk 1 Ux=true:=by decide +kernel
private abbrev Uy:List FQ.C:=[⟨[Qjd,Vi,Qgx],[1,1,1]⟩]
private theorem UK:FQ.allOk 2 Uy=true:=by decide +kernel
private abbrev UC:List FQ.C:=[⟨[QbV,QmO,ZRb,Vof],[2,1,3,2]⟩,⟨[Qc3,WP,QBe,XM],[3,1,1,2]⟩,⟨[Qa,QBe,WP,Qr],[2,1,1,3]⟩,⟨[Qc3,QBe,WP,XM],[3,1,1,2]⟩]
private theorem B4:FQ.allOk 3 UC=true:=by decide +kernel
private abbrev UD:List FQ.C:=[⟨[Xo,Qb,Qr,QZw,Qa3],[3,2,1,1,2]⟩,⟨[Xo,Qb,QZw,Qr,Qa3],[3,2,1,1,2]⟩,⟨[QbV,YD,.le (.mul 2 (.add (.k 29) Q1)) XMu,.le QJ W2O,.le WyF (.mul 2 QUP)],[2,1,1,1,3]⟩,⟨[QbV,YD,.le (.mul 2 WQg) XMu,.le WyF (.mul 2 WRx),.le QJ WQY],[2,1,1,3,1]⟩]
private theorem B6:FQ.allOk 4 UD=true:=by decide +kernel
private abbrev UE:List FQ.C:=[⟨[Qc3,W0h,ZdH,ZdI,.le WlB Qi4],[1,1,2,1,1]⟩,⟨[Qj,Qk,WaQ,Qdx,Qb2,Zh],[4,1,1,1,2,3]⟩,⟨[Qc3,VrK,QCl,.le (.sub XMd QJ) QsX,Zh],[1,1,3,2,3]⟩]
private theorem B7:FQ.allOk 5 UE=true:=by decide +kernel
private abbrev UF:List FQ.C:=[⟨[Qj,Yy,.le W2f (.mul 4 QSd),.le WqO (.mul 4 Q6W),Vnx],[8,1,2,2,3]⟩,⟨[Qc3,QRv,.le QBx (.add (.add (.sub (.add QbQ Qfn) VE) QlN) Zn),Zh,.le ZwC QW,.le (.sub (.sub Qje XT) QJ) WQ2],[1,(-5),1,5,5,3]⟩,⟨[Qj,Yy,.le W2f (.mul 4 Qsv),.le WqO (.mul 4 (.k 35)),Vnx],[8,1,2,2,3]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩,⟨[QK4,XdA,.le (.sub Xka QI) (.mul 2 WRx),.le (.add Xj1 Qje) (.mul 2 (.neg (.k 35))),.le QW WQY],[(-1),1,3,1,1]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩]
private theorem B8:FQ.allOk 6 UF=true:=by decide +kernel
private abbrev UG:List FQ.C:=[⟨[Xo,Qk,Xe,Qi,QA7,Qsj,Ym,.le (.mul 4 W18) Zw8,.le QF W2O],[5,3,3,3,1,3,2,3,6]⟩,⟨[Xo,Qk,Xe,Qi,QA7,Qsj,Ym,.le (.mul 4 XHY) Zw8,.le QF WQY],[5,3,3,3,1,3,2,3,6]⟩,⟨[Xo,Qk,Xe,Qi,QA7,Qsj,Ym,.le (.mul 4 (.add (.k 80) Q1)) Zw8,.le QF W2J],[5,3,3,3,1,3,2,3,6]⟩,⟨[Xo,Qk,Xe,Qi,QA7,Qsj,Ym,.le XLb Zw8,.le QF W2K],[5,3,3,3,1,3,2,3,6]⟩]
private theorem Uf:FQ.allOk 8 UG=true:=by decide +kernel
private abbrev UH:List FQ.C:=[⟨[Qd4,QLg,.ge (.mul 2 (.sub Qhn XL)) ZTz,WFC,WP,W1p,WwL,Yk,Zh,.le Q9 (.k 374),.le (.sub (.sub Qhn XL) QW) WGH],[66,20,10,36,60,60,160,3,216,6,28]⟩,⟨[QLg,WwK,WFC,WP,W1p,WwL,QhH,Yk,Zh,.le Q9 (.k 348),.le QJ (.k 107)],[345,(-30),120,100,255,420,40,3,526,6,390]⟩,⟨[QLg,WwK,WFC,WP,W1p,WwL,Yk,Zh,.le (.add (.sub WbZ QF) Z9) (.mul 4 QtO),.le Q9 (.k 270),.le QF QtO],[100,40,60,140,140,320,7,314,80,14,190]⟩,⟨[Qd4,QLg,WwK,WFC,WP,W1p,WwL,Yk,Zh,.le Q9 (.k 244),.le (.sub (.sub Qhn XL) QW) (.mul 2 QtO)],[62,20,(-30),42,60,60,160,3,216,6,26]⟩,⟨[QLg,WwK,WFC,WP,W1p,WwL,QhH,Yk,Zh,.le Q9 (.k 218),.le QJ (.k 109)],[345,(-30),120,100,255,420,40,3,526,6,390]⟩]
private theorem Uc:FQ.allOk 10 UH=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCGm {P:ℤ} (hp0:128≤P):EvenRules53 P ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e6:=h.q.hc
  have e7:=h.so
  have e8:=h.pay.pole.1
  have e9:=h.pay.pos
  have f0:=h.q.hi
  have g0:=h.bi
  have g1:=h.q.hv.1
  have g2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with D|D|D;rcases h.ucJ with ⟨J,S⟩|⟨J,S⟩|⟨J,S,a1,a2⟩|⟨J,S,a1,a2⟩|⟨J,S,a1,a2⟩|⟨J,S,a1,a2⟩|⟨J,S,a1,a2⟩;linarith only[e6,f0,g1,g0,e7,e9,un,yn,ay,erz,az,D,J];obtain F|F:=step53 e 0;linarith only[e6,f0,h.q.hs,g0,e7,e9,e8,un,yn,ezr,hz.hw,F];linarith only[e6,f0,g1,g0,e7,e9,e8,un,ay,erz,D,S,F];obtain F|F:=ubS (ubj a) (by decide) 1;obtain I|I:=step53 r 2;obtain K|K:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f5 B7 0 g2 D S a1 K;linarith only[e6,f0,h.b0,e7,e9,e8,un,ay,az,D,S,I,K];linarith only[e6,f0,g0,e7,e9,e8,un,ay,ez,az,D,F,I];linarith only[e6,g2,f0,g1,h.b0,e7,e9,e8,un,ya,D,S,F];obtain F|F:=ubS (ubj a) (by decide) 1;obtain I|I:=step53 r 2;obtain K|K:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f5 B7 0 g2 D S a1 K;linarith only[e6,f0,h.b0,e7,e9,e8,un,ay,az,D,S,I,K];linarith only[e6,f0,g0,e7,e9,e8,un,ay,ez,az,D,F,I];linarith only[e6,g2,f0,g1,g0,e7,e9,e8,un,erz,D,F];obtain F|F:=ubS (ubj a) (by decide) 1;obtain I|I:=step53 r 2;obtain K|K:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f5 B7 0 g2 D S a1 K;linarith only[e6,f0,h.b0,e7,e9,e8,un,ay,az,D,S,I,K];linarith only[e6,f0,g0,e7,e9,e8,un,ay,ez,az,D,F,I];linarith only[e6,g2,f0,g1,g0,e7,e9,e8,un,erz,D,F];obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[e6,g1,g0,e9,e8,un,ay,erz,az,D,S,a2,F];linarith only[e6,g2,f0,g1,g0,e7,e9,e8,un,ya,erz,S,F];linarith only[e6,g2,g1,g0,e7,e8,un,ay,ez,erz,D,S,a2];linarith only[e6,h.q.he.1,g1,g0,e7,e8,h.pay.floor,un,ay,hmin,ez,erz,az,D];linarith only[e6,g2,f0,g1,h.b0,e7,e9,e8,un,yn,hmin,kwz,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e6:=h.q.hc
  have e7:=h.pay.pos
  have e8:=h.q.he.2
  have e9:=h.pay.pole.1
  have f0:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain D|D:=ubV hb0 (by omega) 0;obtain J|J:=step53 w 0;rcases h.vCases with F|⟨F,U,b1,a7,b6,d1⟩;obtain I|I:=ubV hb0 (by omega) (-1);linarith only[e6,e8,f0,h.q.hK,h.bi,h.so,e7,e9,un,yn,hmin,hg,F,I];linarith only[e6,f0,h.q.hr,h.bi,e7,e9,re,un,yn,hmin,hg,J,F,I];obtain I|I:=step53 w (-1);obtain K|K:=ubV hb0 (by omega) (-1);linarith only[e6,e8,f0,h.bi,h.so,e7,e9,un,uk,yn,hmin,hg,F,K];linarith only[e6,e8,f0,h.bi,e7,e9,un,yn,hmin,hg,F,b1,I,K];obtain K|K:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f3 B4 0 e8 a7 I K;linarith only[e6,f0,h.bi,e7,e9,un,yn,hmin,hg,ie,D,J,F,K];obtain F|F:=step53 k 0;obtain I|I:=step53 i 0;exact jLb fun A=>FQ.f5 B7 1 h.q.hv.1 h.b0 h.so J F I;obtain K|K:=step53 k (-1);linarith only[e6,e8,h.q.hv.1,h.q.hv.2,h.b0,h.so,e7,e9,re,un,yn,hmin,hg,K];linarith only[e6,e8,h.q.hv.2,h.bi,h.so,e7,un,ut,yn,hmin,hg,D,I,K];rcases h.vCases with I|⟨I,B,a3,s,a8,b3⟩;linarith only[e6,e8,f0,h.bi,h.so,e7,e9,un,yn,hmin,hg,D,F,I];linarith only[e6,e8,f0,h.b0,h.so,e7,e9,un,yn,hmin,hg,D,J,I];linarith only[e6,e8,f0,h.bi,h.so,e7,e9,un,yn,hmin,hg,ie,hw,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e6:=h.q.he.2
  have e7:=h.pay.pole.1
  have e8:=h.q.hc
  have e9:=h.q.hi
  have f0:=h.bi
  have g0:=h.pay.pos
  have g1:=h.so
  have g2:=h.q.hv.2
  have g3:=h.q.hv.1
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
  rcases h.vCases with D|⟨D,a5,d2,d3,b7,d4⟩
  ·obtain J|J:=ubV hb0 (by omega) 2
   ·linarith only[e8,e6,e9,g3,h.b0,g1,g0,e7,un,yn,hmin,hg,la,high.eq,J]
   ·rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩
    ·rcases h.ubv high.toHigh53 with ⟨I,B⟩|⟨I,B,a3,s⟩|⟨I,B,a3,s⟩|⟨I,B,a3,s,a8⟩|⟨I,B,a3,s,a8⟩
     ·obtain K|K:=ubS (ubj a) (by decide) 1;obtain M|M:=step53 r 86;obtain N|N:=ubV hgap (by decide) 21;linarith only[e8,h.q.he.1,f0,h.pay.floor,un,ay,hmin,hg,ie,lm,D,J,B,M,N];linarith only[e8,e6,g2,f0,h.pay.floor,un,yn,lm,high.eq,D,J,F,B,M,N];obtain N|N:=h.byH74 8;linarith only[e8,e6,f0,h.pay.floor,un,ay,high.eq,high.w5,D,J,F,B,K,M,N];linarith only[e8,e6,g2,f0,h.pay.floor,un,ay,lm,high.eq,D,J,F,B,K,N];obtain M|M:=step53 T 39;linarith only[e8,e6,g2,f0,un,ya,hmin,high.eq,high.w5,D,J,F,B,K,M];obtain N|N:=h.byH74 8;linarith only[e8,e6,g2,f0,h.pay.floor,un,ya,lm,high.w5,D,J,F,K,M,N];linarith only[e8,e6,g2,f0,h.pay.floor,un,ya,high.eq,high.w5,D,J,F,B,K,N]
     ·linarith only[e8,e6,g3,f0,e7,un,yn,hmin,high.eq,high.w2,J,F,B,a3,s]
     ·rcases h.ueM high.toHigh53 with ⟨K,j⟩|K|⟨K,j,a6,o⟩|⟨K,j,a6,o⟩;exact jLb fun A=>FQ.f1 Ue 0 I K;linarith only[e8,e6,f0,e7,un,yn,hmin,lm,high.eq,D,J,F,B,s,K];linarith only[e8,e6,f0,e7,un,ay,hmin,high.eq,D,J,F,B,j,a6,o];obtain M|M:=step53 b 0;obtain N|N:=step53 i 0;obtain Q|Q:=step53 p 374;obtain O|O:=ubV htri (by decide) 2;exact jLb fun A=>FQ.f10 Uc 0 e6 hmin lm high.w5 D J F o N Q O;obtain W|W:=ubV hgap (by decide) 20;obtain V|V:=step53 p 348;obtain l|l:=step53 k 107;exact jLb fun A=>FQ.f10 Uc 1 hmin high.eq high.w5 D J F B o N V l;obtain t|t:=ubV hkpe (by decide) 30;obtain a0|a0:=h.byH74 8;linarith only[e8,e6,e9,e7,un,ay,high.eq,high.w5,D,F,o,M,l,t,a0];exact jLb fun A=>FQ.f6 B8 0 h.q.he.1 J W t a0;obtain a0|a0:=ubS (ubj a) (by decide) 6;linarith only[e8,e6,e7,un,ay,high.eq,high.w5,D,J,F,o,M,N,t,a0];obtain a4|a4:=ubV hgap (by decide) 17;obtain b8|b8:=step53 p 270;obtain b9|b9:=step53 a 17;exact jLb fun A=>FQ.f10 Uc 2 hmin high.eq high.w5 D J F o N a4 b8 b9;obtain c0|c0:=ubV htri (by decide) 14;exact jLb fun A=>FQ.f6 B8 1 e6 high.eq high.w5 N b9 c0;obtain c1|c1:=ubV hgap (by decide) 16;obtain c2|c2:=step53 p 244;obtain c3|c3:=ubV htri (by decide) 17;exact jLb fun A=>FQ.f10 Uc 3 e6 hmin high.eq high.w5 D J F o N c2 c3;obtain b4|b4:=ubV hgap (by decide) 15;obtain c4|c4:=step53 p 218;obtain c5|c5:=step53 k 109;exact jLb fun A=>FQ.f10 Uc 4 hmin high.eq high.w5 D J F B o N c4 c5;obtain b5|b5:=ubV hkpe (by decide) 35;obtain b2|b2:=h.byH74 8;linarith only[e8,e6,e9,e7,un,ay,high.eq,high.w5,D,F,o,M,c5,b5,b2];exact jLb fun A=>FQ.f6 B8 2 h.q.he.1 J b4 b5 b2;obtain b2|b2:=ubS (ubj a) (by decide) 15;linarith only[e8,e6,e7,un,ay,high.eq,high.w5,D,J,F,o,M,N,b5,b2];obtain c6|c6:=ubV hgap (by decide) 12;linarith only[e8,e6,e7,h.pay.floor,un,ay,hmin,high.eq,high.w5,D,J,F,M,N,c6];linarith only[e8,e6,e7,un,ya,high.eq,high.w5,D,J,F,o,M,N,b2,c6];linarith only[e8,e6,e9,e7,un,ay,hmin,high.eq,high.w5,D,J,F,M,b4,c4];linarith only[e8,e6,e7,un,ay,high.eq,high.w5,D,J,F,o,M,N,c3,b4];linarith only[e8,e6,e9,e7,un,ay,hmin,high.eq,high.w5,D,J,F,M,c1,c2];linarith only[e8,e6,e7,un,ay,high.eq,high.w5,D,J,F,o,M,N,c0,c1];linarith only[e8,e6,e9,e7,un,ay,hmin,high.eq,high.w5,D,J,F,M,a4,b8];linarith only[e8,e6,e7,un,ya,high.eq,high.w5,D,J,F,o,M,N,a0,a4];linarith only[e8,e6,e9,e7,un,ay,hmin,high.eq,high.w5,D,J,F,M,W,V];linarith only[e8,e6,e7,un,ay,high.eq,high.w5,D,J,F,o,M,N,O,W];obtain O|O:=h.byH74 8;linarith only[e8,e6,e9,e7,un,ay,lm,high.eq,high.w5,D,J,F,M,Q,O];linarith only[e8,e6,e7,un,ay,lm,high.eq,high.w5,D,J,F,o,M,N,O];exact jLb fun A=>FQ.f3 B4 1 e6 D B N;exact jLb fun A=>FQ.f4 B6 0 e6 f0 D B M
     ·linarith only[e8,g2,f0,e7,un,ay,hmin,ie,lm,high.eq,high.w5,D,J,F,s]
     ·linarith only[e8,g2,f0,e7,un,ay,hmin,ie,lm,high.eq,high.w5,D,J,F,s]
    ·linarith only[e6,e9,h.b0,g1,g0,e7,un,yn,hmin,lm,la,high.eq,D,F,U]
    ·obtain I|I:=ubV hb0 (by omega) 7;linarith only[e6,e9,g3,h.b0,g1,g0,e7,un,yn,cm,hmin,la,high.eq,F,I];rcases h.ueM high.toHigh53 with ⟨K,j⟩|K|⟨K,j,a6,o⟩|⟨K,j,a6,o⟩;obtain M|M:=h.byT74 0;linarith only[e6,e9,f0,g1,g0,av,ay,cm,hmin,lm,high.eq,D,F,K,M];linarith only[e6,e9,f0,g1,g0,un,ay,cm,hmin,lm,high.eq,D,F,I,M];obtain M|M:=ubV htri (by decide) 0;obtain N|N:=ubV hgap (by decide) 64;linarith only[e9,f0,g1,g0,e7,un,yn,cm,hmin,lm,D,F,I,M,N];obtain Q|Q:=h.byH74 8;exact jLb fun A=>FQ.f8 Uf 0 e6 g3 g2 h.q.ha lm high.eq F N Q;obtain O|O:=ubV hgap (by decide) 72;linarith only[e9,f0,g1,g0,e7,un,yn,cm,lm,D,F,I,M,Q,O];obtain W|W:=h.byH74 9;exact jLb fun A=>FQ.f8 Uf 1 e6 g3 g2 h.q.ha lm high.eq F O W;obtain V|V:=ubV hgap (by decide) 80;linarith only[e9,f0,g1,g0,e7,un,yn,cm,lm,D,F,I,M,W,V];obtain l|l:=h.byH74 10;exact jLb fun A=>FQ.f8 Uf 2 e6 g3 g2 h.q.ha lm high.eq F V l;obtain t|t:=ubV hgap (by decide) 88;linarith only[e9,f0,g1,g0,e7,un,yn,cm,lm,D,F,I,M,l,t];obtain a0|a0:=h.byH74 11;exact jLb fun A=>FQ.f8 Uf 3 e6 g3 g2 h.q.ha lm high.eq F t a0;linarith only[e6,e9,h.b0,g0,e7,un,yn,cm,lm,la,high.eq,D,F,M,a0];linarith only[e6,e9,f0,g0,e7,un,yn,cm,hmin,high.eq,D,F,I,K,M];linarith only[e9,f0,g1,g0,e7,un,ay,cm,hmin,high.eq,D,F,I,j,a6];obtain M|M:=ubV hb0 (by omega) 8;obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f2 UK 0 ay j N;obtain Q|Q:=ubV htri (by decide) 1;obtain O|O:=step53 i 0;exact jLb fun A=>FQ.f5 B7 2 e6 lm j Q O;linarith only[e6,g1,g0,e7,un,cm,hmin,lm,high.eq,D,F,j,M,N,O];linarith only[e6,e9,g3,h.b0,g1,g0,e7,un,cm,hmin,F,M,N,Q];linarith only[e6,g2,f0,e7,un,ay,cm,hmin,lm,high.eq,high.w5,D,F,o,M]
    ·linarith only[e6,e9,h.b0,g1,g0,e7,un,yn,cm,hmin,lm,la,high.eq,D,U]
  ·obtain J|J:=ubV hb0 (by omega) 2;linarith only[e8,e6,e9,h.b0,g1,g0,e7,un,yn,hmin,hg,high.eq,D,a5,J];rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩;rcases h.ubv high.toHigh53 with ⟨I,B⟩|⟨I,B,a3,s⟩|⟨I,B,a3,s⟩|⟨I,B,a3,s,a8⟩|⟨I,B,a3,s,a8⟩;exact jLb fun A=>FQ.f1 Ue 0 b7 I;linarith only[e8,e6,e9,f0,e7,un,ay,hmin,high.eq,high.w2,D,a5,J,F,s];exact jLb fun A=>FQ.f6 B8 3 e6 e9 high.w2 D a5 a3;exact jLb fun A=>FQ.f6 B8 4 ie high.w2 D a5 B;exact jLb fun A=>FQ.f6 B8 4 ie high.w2 D a5 B;linarith only[e6,e9,f0,g1,g0,e7,un,ay,hmin,high.eq,high.w2,D,a5,F,U];linarith only[e6,e9,f0,g1,g0,e7,un,ay,cm,hmin,high.eq,high.w2,D,a5,F];linarith only[e6,e9,f0,g1,g0,e7,un,yn,cm,hmin,high.eq,high.w2,D,a5,U]
theorem uAvx {P:ℤ} (hp0:128≤P):EvenRules53 P ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e6:=h.q.hc
  have e7:=h.pay.pole.1
  have e8:=h.so
  have e9:=h.pay.pos
  have f0:=h.q.hi
  have g1:=h.q.hv.1
  have g2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with D|D|D;rcases h.ucJ with ⟨J,S⟩|⟨J,S⟩|⟨J,S,a1,a2⟩|⟨J,S,a1,a2⟩|⟨J,S,a1,a2⟩|⟨J,S,a1,a2⟩|⟨J,S,a1,a2⟩;linarith only[e6,f0,g1,h.bi,e8,e9,un,yn,ay,erz,az,D,J];obtain F|F:=step53 e 0;linarith only[e6,f0,h.q.hr,h.q.hs,h.bi,e9,e7,un,yn,erz,kz,F];linarith only[e6,f0,g1,h.bi,e8,e9,e7,un,ay,erz,D,S,F];obtain F|F:=ubS (ubj a) (by decide) 1;obtain I|I:=step53 r 2;obtain K|K:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f5 B7 0 g2 D S a1 K;linarith only[e6,f0,h.b0,e8,e9,e7,un,ay,az,D,S,I,K];linarith only[e6,f0,h.bi,e8,e9,e7,un,ay,ez,az,D,F,I];linarith only[e6,g2,f0,g1,h.b0,e8,e9,e7,un,ya,D,S,F];obtain F|F:=ubS (ubj a) (by decide) 1;obtain I|I:=step53 r 2;obtain K|K:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f5 B7 0 g2 D S a1 K;linarith only[e6,f0,h.b0,e8,e9,e7,un,ay,az,D,S,I,K];linarith only[e6,f0,h.bi,e8,e9,e7,un,ay,ez,az,D,F,I];linarith only[e6,g2,f0,g1,h.bi,e8,e9,e7,un,erz,D,F];obtain F|F:=ubS (ubj a) (by decide) 1;obtain I|I:=step53 r 2;obtain K|K:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f5 B7 0 g2 D S a1 K;linarith only[e6,f0,h.b0,e8,e9,e7,un,ay,az,D,S,I,K];linarith only[e6,f0,h.bi,e8,e9,e7,un,ay,ez,az,D,F,I];linarith only[e6,g2,f0,g1,h.bi,e8,e9,e7,un,erz,D,F];obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[e6,g1,h.bi,e9,e7,un,ay,erz,az,D,S,a2,F];linarith only[e6,g2,f0,g1,h.b0,e8,e9,e7,un,ya,D,S,F];linarith only[e6,g2,g1,h.bi,e8,e7,un,ay,ez,erz,D,S,a2];linarith only[e6,g1,h.bi,e8,e7,h.pay.floor,un,ay,hmin,ez,erz,az,hz.hw,D];linarith only[e6,g2,f0,h.q.hK,e8,e9,e7,un,yn,hmin,ez,kwz,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e6:=h.bi
  have e7:=h.q.hc
  have e8:=h.pay.pole.1
  have e9:=h.q.hi
  have f0:=h.q.he.2
  have g0:=h.q.he.1
  have g1:=h.q.hv.1
  have g3:=h.pay.pos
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
  obtain D|D:=ubV hb0 (by omega) 2
  ·linarith only[e7,g0,e9,g1,h.q.ha,h.b0,h.so,g3,e8,un,yn,hmin,hg,high.eq,D]
  ·rcases h.bucket hg with J|⟨J,S⟩|⟨J,S⟩|⟨J,S⟩
   ·rcases h.ubv high.toHigh53 with ⟨F,U⟩|⟨F,U,b1,a7⟩|⟨F,U,b1,a7⟩|⟨F,U,b1,a7,b6⟩|⟨F,U,b1,a7,b6⟩
    ·rcases h.vCases with I|⟨I,B,a3,s,a8,b3⟩;obtain K|K:=ubS (ubj a) (by decide) 1;obtain M|M:=ubV hkpe (by decide) 27;linarith only[e7,g0,e6,h.pay.floor,un,ay,hmin,ie,lm,high.eq,D,J,U,I,M];obtain N|N:=h.byH74 8;linarith only[e7,f0,e6,h.pay.floor,un,ay,high.eq,high.w5,D,J,U,I,K,M,N];obtain Q|Q:=step53 r 97;linarith only[e7,e9,e6,h.pay.floor,un,ay,ie,lm,high.eq,D,J,U,I,N,Q];obtain O|O:=h.byH74 9;linarith only[e7,g0,e9,e6,h.pay.floor,un,ay,high.eq,D,J,U,I,K,Q,O];linarith only[e7,g0,e6,h.pay.floor,un,ay,ie,lm,high.eq,D,J,U,I,K,O];obtain M|M:=ubV hgap (by decide) 20;linarith only[e7,g0,e6,h.pay.floor,un,ay,hmin,ie,high.eq,high.w5,D,J,U,I,M];obtain N|N:=ubV hkpe (by decide) 28;linarith only[e7,g1,e6,h.pay.floor,un,ya,ie,high.eq,high.w5,D,J,U,K,M,N];obtain Q|Q:=h.byH74 8;linarith only[e7,f0,h.q.hv.2,e6,h.pay.floor,un,lm,high.w5,J,U,I,K,M,N,Q];obtain O|O:=step53 T 43;linarith only[e7,g0,e6,un,ya,ie,high.eq,high.w5,D,J,U,I,K,Q,O];obtain W|W:=h.byH74 9;linarith only[e7,g0,e6,h.pay.floor,un,ya,ie,lm,high.w5,D,J,I,K,O,W];linarith only[e7,g0,e6,h.pay.floor,un,ya,ie,high.eq,high.w5,D,J,U,I,K,W];exact jLb fun A=>FQ.f1 Ue 1 F a8
    ·rcases h.vCases with I|⟨I,B,a3,s,a8,b3⟩;obtain K|K:=ubV hrp (by decide) (-22);obtain M|M:=ubV hkpe (by decide) 27;linarith only[e7,g1,h.q.ha,e6,e8,un,yn,high.eq,high.w2,D,J,U,a7,K,M];obtain N|N:=h.byH74 8;linarith only[e7,f0,e6,e8,un,yn,high.eq,J,U,b1,a7,I,K,M,N];obtain Q|Q:=step53 p 454;linarith only[e7,e6,e8,un,yn,lm,high.eq,high.w2,D,J,U,a7,I,N,Q];obtain O|O:=h.byH74 9;linarith only[e7,g0,e9,g1,e6,e8,un,yn,high.eq,high.w2,D,J,U,Q,O];linarith only[e7,g0,e9,e6,e8,un,yn,high.eq,high.w2,D,J,U,a7,I,O];linarith only[e7,g0,e9,e6,e8,un,yn,hmin,high.eq,D,J,U,a7,I,K];linarith only[e7,e9,e6,e8,un,ay,hmin,ie,high.eq,high.w2,D,J,a7,I,B]
    ·rcases h.vCases with I|⟨I,B,a3,s,a8,b3⟩;rcases h.ueM high.toHigh53 with ⟨K,j⟩|K|⟨K,j,a6,o⟩|⟨K,j,a6,o⟩;exact jLb fun A=>FQ.f1 Ue 0 F K;linarith only[e7,e9,e6,e8,un,yn,hmin,lm,high.eq,D,J,U,a7,I,K];linarith only[e7,e9,e6,e8,un,ay,hmin,high.eq,D,J,U,I,j,a6,o];obtain M|M:=ubV htri (by decide) 29;obtain N|N:=step53 e 0;exact jLb fun A=>FQ.f3 B4 2 e9 U I N;obtain Q|Q:=step53 b 0;obtain O|O:=step53 i 0;linarith only[e7,e8,h.pay.floor,un,ay,hmin,high.eq,high.w5,D,J,I,o,N,Q,O];exact jLb fun A=>FQ.f3 B4 3 f0 U I O;exact jLb fun A=>FQ.f4 B6 1 f0 e6 U I Q;obtain N|N:=h.byH74 8;obtain Q|Q:=ubV hrp (by decide) (-12);exact jLb fun A=>FQ.f4 B6 2 f0 J M N Q;linarith only[e7,e9,e6,e8,h.pay.floor,un,ay,hmin,high.eq,high.w5,D,J,U,I,Q];obtain Q|Q:=ubV hkpe (by decide) 41;obtain O|O:=step53 e 0;exact jLb fun A=>FQ.f3 B4 2 e9 U I O;obtain W|W:=step53 b 0;obtain V|V:=step53 i 0;linarith only[e7,e8,un,ay,high.eq,high.w5,D,J,I,o,N,Q,O,W,V];exact jLb fun A=>FQ.f3 B4 3 f0 U I V;exact jLb fun A=>FQ.f4 B6 1 f0 e6 U I W;obtain O|O:=ubV htri (by decide) 33;obtain W|W:=h.byH74 9;linarith only[e7,f0,e6,e8,un,ay,high.eq,high.w5,J,U,I,o,Q,O,W];obtain V|V:=step53 e 0;exact jLb fun A=>FQ.f3 B4 2 e9 U I V;obtain l|l:=step53 b 0;linarith only[e7,e8,un,ay,high.eq,high.w5,D,J,U,I,o,O,W,V,l];exact jLb fun A=>FQ.f4 B6 1 f0 e6 U I l;obtain W|W:=ubV hrp (by decide) (-14);obtain V|V:=ubV hgre (by decide) (-35);obtain l|l:=h.byH74 9;exact jLb fun A=>FQ.f6 B8 5 high.eq J W V l;obtain t|t:=step53 e 0;exact jLb fun A=>FQ.f3 B4 2 e9 U I t;obtain a0|a0:=step53 b 0;obtain a4|a4:=step53 i 0;linarith only[e7,e8,h.pay.floor,un,ay,high.eq,high.w5,D,J,I,o,l,t,a0,a4];exact jLb fun A=>FQ.f3 B4 3 f0 U I a4;exact jLb fun A=>FQ.f4 B6 1 f0 e6 U I a0;obtain l|l:=h.byH74 9;exact jLb fun A=>FQ.f4 B6 3 f0 J O W l;obtain t|t:=step53 e 0;exact jLb fun A=>FQ.f3 B4 2 e9 U I t;obtain a0|a0:=step53 b 0;obtain a4|a4:=step53 i 0;linarith only[e7,e8,un,ay,high.eq,high.w5,D,J,I,o,V,l,t,a0,a4];exact jLb fun A=>FQ.f3 B4 3 f0 U I a4;exact jLb fun A=>FQ.f4 B6 1 f0 e6 U I a0;obtain V|V:=ubV hgre (by decide) (-34);obtain l|l:=h.byH74 9;obtain t|t:=step53 e 0;exact jLb fun A=>FQ.f3 B4 2 e9 U I t;linarith only[e7,e6,e8,h.pay.floor,un,ay,high.eq,high.w5,D,J,U,I,V,l,t];linarith only[e7,e9,e6,e8,h.pay.floor,un,ay,high.eq,high.w5,D,J,U,I,W,l];obtain l|l:=step53 b 0;linarith only[e7,e8,h.pay.floor,un,ay,high.eq,high.w5,D,J,U,I,Q,W,V,l];exact jLb fun A=>FQ.f4 B6 1 f0 e6 U I l;exact jLb fun A=>FQ.f6 B8 6 f0 e9 high.w2 b1 I B
    ·linarith only[e7,g0,e9,e6,e8,un,ay,hmin,ie,lm,high.eq,high.w5,D,J,a7]
    ·linarith only[e7,g0,e9,e6,e8,un,ay,hmin,ie,lm,high.eq,high.w5,D,J,a7]
   ·linarith only[g0,e9,g1,e6,h.so,g3,e8,un,yn,hmin,lm,high.eq,high.w2,J,S]
   ·linarith only[g0,e9,g1,e6,h.so,g3,e8,un,yn,cm,hmin,lm,high.eq,high.w2,J]
   ·linarith only[g0,e9,g1,e6,h.so,g3,e8,un,yn,cm,hmin,lm,high.eq,high.w2,S]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsFreshE12864
