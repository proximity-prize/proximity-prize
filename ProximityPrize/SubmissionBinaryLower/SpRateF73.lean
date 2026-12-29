import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.PointF1665
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {db dt back δ R z K U y low b v a:ℚ}
theorem uCSK (h:upH .f 16 db dt back δ R z K U y low b v a)
    (db0:0<=db) (dt0:0<=dt) (δ0:0<=δ):
    uAF4 R z K U y low b v:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨600496274,300248277,-281846351,100000200,132931248,-232930848,-48721459,0,31234555,160425736,0,42104884,-89588448,16708008,9382748,0,1735250⟩ ⟨by decide,by decide,by decide,uC7R⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold uAF4
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
theorem uCSL (h:upH .p 16 db dt back δ R z K U y low b v a)
    (db0:0<=db) (dt0:0<=dt) (δ0:0<=δ):
    u7e R z K U y low b v a:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨560588055,280249196,-263977135,100000200,118268338,-218267938,-71822490,5514864,17966444,160792812,0,23222914,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,uC7V⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold u7e
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7->q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2->w0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8->j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6->l0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1->y0
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b->False):b<=a:=Int.not_lt.mp u
section ProofsBranchE32Cert0x66
namespace ProximityPrize.SubmissionBinaryLower
private def JI:FQ.R:=.le WGe QJ
private def JJ:FQ.R:=.le Xij WN
private def JE:FQ.R:=.le XLQ (.sub Xgi Q3)
private def JF:FQ.R:=.le Q5 QJX
private def JG:FQ.R:=.le QJ QFb
private def JH:FQ.R:=.le Qrh (.add (.add (.add Qcz QfA) (.mul 7 Q5)) V5)
private abbrev Bz:List FQ.C:=[⟨[W9,WE5],[1,1]⟩,⟨[Zh,Vi],[1,1]⟩,⟨[Vi,JF],[1,1]⟩,⟨[Vi,Qmn],[1,1]⟩]
private theorem J0:FQ.allOk 1 Bz=true:=by decide +kernel
private abbrev BA:List FQ.C:=[⟨[Qjd,Vi,Qgx],[1,1,1]⟩,⟨[Qjd,XdR,Wbh],[1,1,1]⟩,⟨[QbV,Vr6,XF4],[1,1,1]⟩,⟨[Qjd,WE5,Wbh],[1,1,1]⟩,⟨[Qjd,Wbh,WE5],[1,1,1]⟩,⟨[Qjd,Vsx,XF5],[1,1,1]⟩,⟨[Qjd,Vsz,Xfa],[1,1,1]⟩]
private theorem JV:FQ.allOk 2 BA=true:=by decide +kernel
private abbrev BG:List FQ.C:=[⟨[Qa,WP,QBe,Qr],[2,1,1,3]⟩]
private theorem Be:FQ.allOk 3 BG=true:=by decide +kernel
private abbrev BH:List FQ.C:=[⟨[WjT,JI,Xo,Qxg,Qa3,JJ],[1,1,1,2,1,1]⟩,⟨[Qk,WjT,Qxg,Wkq,VbD,VcJ],[4,1,2,1,3,2]⟩]
private theorem J9:FQ.allOk 5 BH=true:=by decide +kernel
private abbrev BI:List FQ.C:=[⟨[Xo,Qw,QwE,QlY,WP,Qgt,Xfe],[19,6,8,2,3,3,12]⟩,⟨[Xo,QwE,QlY,WP,Qgt,ZQV,JG],[7,8,2,3,3,6,12]⟩,⟨[Xo,QwE,QlY,WP,Qgt,Vna,Vcb],[19,8,2,3,3,6,12]⟩,⟨[Qk,WkI,QK4,QY9,Wkq,Wxv,VbD],[4,2,1,2,1,2,3]⟩]
private theorem J6:FQ.allOk 6 BI=true:=by decide +kernel
private abbrev BJ:List FQ.C:=[⟨[Qa,Qhj,QZa,WP,We,Qgt,Qll,XFz],[8,3,6,4,6,1,3,9]⟩,⟨[Qk,Qew,QkY,Qhj,We,Qk9],[3,3,1,2,1,2]⟩,⟨[Qk,Qew,QkY,Qhj,XGL,Qk9],[3,3,1,2,1,2]⟩,⟨[Qk,QjP,Qew,Qhj,ZdT,JE,Qk9,Vcb],[12,2,8,(-1),2,4,3,3]⟩,⟨[Qa,Qhj,QZa,WP,Qll,Qgt,Vs2,VuK],[8,3,6,4,3,1,9,6]⟩,⟨[Qk,Xe,QjP,Qew,Qhj,Q2O,Vsy,Vul],[5,3,6,2,(-5),1,5,9]⟩]
private theorem JX:FQ.allOk 7 BJ=true:=by decide +kernel
private abbrev BK:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,Xew,ZQF],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,Xew,XeN],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[Qd4,QEL,Qtp,Zea,QHO,WP,QhH,VcB],[7,2,6,3,4,3,3,6]⟩,⟨[Qk,Qgw,Zea,QHO,Zv,VbE,JH,Qg3,Vuo],[14,14,5,8,4,2,2,12,10]⟩]
private theorem J7:FQ.allOk 8 BK=true:=by decide +kernel
private abbrev BL:List FQ.C:=[⟨[Qj,Qk,QcZ,Qnk,Qmo,Zvk,Vsf,QnY,WET,QD],[7,1,1,3,2,1,5,2,4,3]⟩]
private theorem Bf:FQ.allOk 9 BL=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem uCnp:EvenRules53 32 ⟨242476704,121227999,-119017821,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.q.hv.1
  have d4:=h.bi
  have d5:=h.so
  have d6:=h.pay.pole.1
  have d8:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with I|I|I;rcases h.ucJ with ⟨F,B⟩|⟨F,B⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩;linarith only[d2,d3,h.b0,d4,d5,un,yn,ay,erz,az,I,F];rcases step53 w (0) with D|D;linarith only[d2,h.q.hi,d3,d4,d6,un,yn,ezr,kwz,I,D];rcases ubS h.q.hp (by decide) (0) with U|U;linarith only[d2,d3,d5,d6,un,ay,ez,erz,I,B,D,U];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ay,erz,B,U];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,erz,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,erz,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,erz,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,erz,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,erz,B,D];linarith only[d2,h.q.he.1,d3,h.b0,d4,d5,un,ut,ay,erz,az,I];linarith only[d2,d8,d3,h.b0,d4,d5,un,ut,yn,kz,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.so,un,ut,yn,hg,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.bi
  have d3:=h.pay.pole.1
  have d4:=h.q.hc
  have d5:=h.q.hv.1
  have d6:=h.q.he.1
  have d7:=h.q.hi
  have d8:=h.so
  have d9:=h.q.he.2
  have e1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with I|I
  ·rcases step53 w (38) with F|F;rcases ubV hb0 (by decide) (1) with D|D;linarith only[d9,d5,d8,un,ut,yn,cm,hg,ie,la,hw,high.eq,D];linarith only[d6,d7,d2,un,ut,av,yn,cm,hg,ie,high.eq,F,D];rcases h.ueM high.toHigh53 with ⟨D,a7⟩|D|⟨D,a7,b1,b4⟩|⟨D,a7,b1,b4⟩;linarith only[d6,d5,h.b0,d2,d8,un,ay,cm,hg,high.eq,I,F,D];rcases h.bucket hg with U|⟨U,W⟩|⟨U,W⟩|⟨U,W⟩;rcases step53 e (0) with N|N;exact jLb fun A=>FQ.f9 Bf 0 d5 h.b0 d8 ie high.eq I F D U N;rcases ubS h.q.hp (by decide) (12) with J|J;linarith only[d4,d9,d5,e1,d8,un,ut,yn,hg,la,high.eq,I,J];exact jLb fun A=>FQ.f5 J9 0 high.eq F D U N J;linarith only[d9,d5,d8,un,ut,yn,ie,la,hw,high.eq,I,U,W];exact jLb fun A=>j0 J7 0 d5 e1 h.q.ha h.b0 d8 hw high.eq I U;exact jLb fun A=>j0 J7 1 d5 e1 h.q.ha h.b0 d8 hw high.eq I U;rcases ubS (ubj a) (by decide) (0) with U|U;exact jLb fun A=>w0 JV 0 ay a7 U;rcases ubS h.q.hp (by decide) (13) with N|N;rcases step53 k (19) with J|J;linarith only[d5,d2,d8,d3,un,cm,hg,ie,high.eq,I,a7,U,J];linarith only[h.b0,d2,d8,d3,un,cm,hg,high.eq,I,a7,U,N,J];rcases ubS (ubj a) (by decide) (1) with J|J;linarith only[d6,d5,h.b0,d2,d8,d3,un,ay,cm,high.eq,I,N,J];linarith only[d6,d5,h.b0,d2,d8,d3,un,cm,hg,I,N,J];linarith only[d9,d5,h.b0,d2,d8,d3,un,ay,cm,hg,high.eq,I,b1]
  ·rcases h.bucket hg with F|⟨F,B⟩|⟨F,B⟩|⟨F,B⟩
   ·rcases h.vCases with D|⟨D,a7,b1,b4,b9,c0⟩
    ·rcases h.ueM high.toHigh53 with ⟨U,W⟩|U|⟨U,W,t,a5⟩|⟨U,W,t,a5⟩
     ·linarith only[d4,d6,d2,un,ay,ie,lm,high.eq,high.w5,I,F,D,U]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with N|N|N;rcases h.ubv high.toHigh53 with ⟨J,o⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0,a8⟩|⟨J,o,a3,a0,a8⟩;linarith only[d4,d6,d7,d2,un,yn,lm,high.eq,I,F,D,U,J];rcases ubS h.q.hp (by decide) (10) with K|K;linarith only[d4,h.q.ha,d2,d3,un,yn,lm,high.eq,I,F,D,o,K];linarith only[d4,d7,d2,d3,un,yn,high.eq,I,F,D,U,o,K];rcases ubS h.q.hp (by decide) (10) with K|K;exact jLb fun A=>l0 J6 0 d9 h.q.ha hg lm D o K;exact jLb fun A=>q0 JX 0 d7 high.eq F D U o a3 K;exact jLb fun A=>q0 JX 1 d5 ie lm high.eq U o;exact jLb fun A=>q0 JX 1 d5 ie lm high.eq U o;rcases h.ubv high.toHigh53 with ⟨J,o⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0,a8⟩|⟨J,o,a3,a0,a8⟩;linarith only[d4,d6,d7,d5,d2,un,yn,high.eq,high.w2,I,F,N,J];rcases ubS h.q.hp (by decide) (10) with K|K;linarith only[d4,d5,d2,d3,un,yn,lm,high.eq,high.w2,I,F,N,K];linarith only[d4,d6,d7,d2,d3,un,yn,high.eq,I,F,D,N,K];linarith only[d4,d7,d2,d3,un,yn,lm,high.eq,I,F,D,N,o];exact jLb fun A=>q0 JX 2 d5 ie lm high.eq N o;exact jLb fun A=>q0 JX 2 d5 ie lm high.eq N o;exact jLb fun A=>y0 J0 0 U N
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with N|N|N;rcases h.ubv high.toHigh53 with ⟨J,o⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0,a8⟩|⟨J,o,a3,a0,a8⟩;exact jLb fun A=>y0 J0 1 U J;linarith only[d4,d7,d2,d3,un,ay,high.eq,I,F,D,W,t,o];linarith only[d4,d7,d2,d3,un,ay,high.eq,I,F,D,W,t,o];rcases ubS h.q.hp (by decide) (11) with K|K;exact jLb fun A=>q0 JX 3 d5 hg ie high.eq W t o K;linarith only[d4,d6,d2,d3,un,ay,ie,high.eq,I,F,D,t,K];rcases ubS h.q.hp (by decide) (11) with K|K;exact jLb fun A=>q0 JX 3 d5 hg ie high.eq W t o K;linarith only[d4,d6,d2,d3,un,ay,ie,high.eq,I,F,D,t,K];exact jLb fun A=>y0 J0 2 W N;linarith only[d4,d6,d2,d3,un,ay,ie,high.eq,I,F,D,t,N]
     ·rcases h.ubv high.toHigh53 with ⟨N,s⟩|⟨N,s,a9,b2⟩|⟨N,s,a9,b2⟩|⟨N,s,a9,b2,b8⟩|⟨N,s,a9,b2,b8⟩
      ·exact jLb fun A=>y0 J0 1 U N
      ·linarith only[d4,d7,d2,d3,un,ay,high.eq,I,F,D,W,s,a9]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with J|J|J;rcases step53 a (3) with K|K;rcases step53 p (53) with S|S;rcases step53 k (26) with M|M;exact jLb fun A=>j0 J7 2 d9 lm high.eq I F D s M;linarith only[d4,d9,d2,d3,un,ay,lm,high.eq,F,D,a5,K,S,M];rcases step53 e (0) with M|M;exact jLb fun A=>FQ.f3 Be 0 d7 D s M;linarith only[d4,d2,d3,un,ay,lm,high.eq,high.w5,I,F,D,K,M];rcases ubS (ubj a) (by decide) (1) with S|S;exact jLb fun A=>w0 JV 1 ay K S;rcases step53 r (23) with M|M;exact jLb fun A=>l0 J6 1 d9 hg lm D s K M;rcases step53 p (35) with Q|Q;rcases ubS h.q.hp (by decide) (11) with O|O;exact jLb fun A=>w0 JV 2 d9 M O;linarith only[d4,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,J,O];rcases ubS h.q.hp (by decide) (11) with O|O;exact jLb fun A=>w0 JV 2 d9 M O;linarith only[d4,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,J,O];exact jLb fun A=>y0 J0 2 W J;rcases ubS (ubj a) (by decide) (1) with K|K;exact jLb fun A=>w0 JV 3 ay J K;rcases ubS h.q.hp (by decide) (11) with S|S;exact jLb fun A=>l0 J6 2 d9 hg lm D s J S;rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with M|M|M;linarith only[d4,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,S,M];exact jLb fun A=>q0 JX 4 d7 high.eq F D t s S M;linarith only[d4,d7,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,M]
      ·rcases ubS (ubj a) (by decide) (1) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases step53 k (26) with S|S;linarith only[d4,d2,d3,un,ay,ie,lm,high.eq,I,F,D,J,S];rcases ubS h.q.hp (by decide) (11) with M|M;linarith only[d4,d2,d3,un,ay,high.eq,F,D,W,s,K,S,M];exact jLb fun A=>l0 J6 3 d6 ay high.eq F s J M;exact jLb fun A=>y0 J0 2 W K;exact jLb fun A=>w0 JV 4 ay J K;rcases ubS h.q.hp (by decide) (11) with K|K;linarith only[d4,d2,d3,un,ya,ie,high.eq,high.w5,I,F,D,J,K];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 e (0) with M|M;rcases step53 k (27) with Q|Q;exact jLb fun A=>j0 J7 3 d5 ie I F U K S M Q;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,I,F,D,S,Q];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,K,M];exact jLb fun A=>FQ.f5 J9 1 d6 high.eq F s K S;rcases ubS (ubj a) (by decide) (3) with M|M;exact jLb fun A=>w0 JV 5 ay S M;rcases step53 r (25) with Q|Q;exact jLb fun A=>q0 JX 5 d5 e1 hg ie high.eq high.w5 S Q;rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with O|O|O;rcases step53 e (0) with V|V;linarith only[d4,d2,d3,un,ie,I,F,D,M,Q,O,V];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,Q,V];linarith only[d4,d6,d7,d2,d3,un,high.eq,I,F,D,M,Q,O];rcases ubS (ubj a) (by decide) (5) with V|V;exact jLb fun A=>w0 JV 6 ay O V;rcases step53 k (27) with j|j;linarith only[d4,d2,d3,un,ie,high.eq,high.w5,I,F,D,O,V,j];rcases ubS (ubj a) (by decide) (7) with l|l;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,high.w5,F,D,j,l];linarith only[d4,d6,d7,d2,d3,un,high.w5,I,F,D,j,l]
      ·rcases ubS (ubj a) (by decide) (1) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases step53 k (26) with S|S;linarith only[d4,d2,d3,un,ay,ie,lm,high.eq,I,F,D,J,S];rcases ubS h.q.hp (by decide) (11) with M|M;linarith only[d4,d2,d3,un,ay,high.eq,F,D,W,s,K,S,M];exact jLb fun A=>l0 J6 3 d6 ay high.eq F s J M;exact jLb fun A=>y0 J0 2 W K;exact jLb fun A=>w0 JV 4 ay J K;rcases ubS h.q.hp (by decide) (11) with K|K;linarith only[d4,d2,d3,un,ya,ie,high.eq,high.w5,I,F,D,J,K];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 e (0) with M|M;rcases step53 k (27) with Q|Q;exact jLb fun A=>j0 J7 3 d5 ie I F U K S M Q;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,I,F,D,S,Q];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,K,M];exact jLb fun A=>FQ.f5 J9 1 d6 high.eq F s K S;rcases ubS (ubj a) (by decide) (3) with M|M;exact jLb fun A=>w0 JV 5 ay S M;rcases step53 r (25) with Q|Q;exact jLb fun A=>q0 JX 5 d5 e1 hg ie high.eq high.w5 S Q;rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with O|O|O;rcases step53 e (0) with V|V;linarith only[d4,d2,d3,un,ie,I,F,D,M,Q,O,V];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,Q,V];linarith only[d4,d6,d7,d2,d3,un,high.eq,I,F,D,M,Q,O];rcases ubS (ubj a) (by decide) (5) with V|V;exact jLb fun A=>w0 JV 6 ay O V;rcases step53 k (27) with j|j;linarith only[d4,d2,d3,un,ie,high.eq,high.w5,I,F,D,O,V,j];rcases ubS (ubj a) (by decide) (7) with l|l;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,high.w5,F,D,j,l];linarith only[d4,d6,d7,d2,d3,un,high.w5,I,F,D,j,l]
    ·linarith only[d4,d7,d2,d3,un,yn,ie,high.eq,high.w2,I,F,D,a7]
   ·linarith only[d6,d5,h.b0,d2,d8,un,ut,yn,lm,high.eq,high.w2,F,B]
   ·linarith only[d6,d5,h.b0,d2,d8,un,ut,yn,lm,high.eq,high.w2,F,B]
   ·linarith only[d6,d7,d5,d2,d8,un,ut,yn,cm,lm,high.eq,high.w2,B]
theorem uCnq:EvenRules53 32 ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.q.hv.1
  have d4:=h.bi
  have d5:=h.so
  have d6:=h.pay.pole.1
  have d8:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with I|I|I;rcases h.ucJ with ⟨F,B⟩|⟨F,B⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩;linarith only[d2,d3,h.b0,d4,d5,un,yn,ay,erz,az,I,F];rcases step53 w (0) with D|D;linarith only[d2,h.q.he.1,h.q.hi,d4,d6,un,yn,ezr,kwz,I,D];rcases ubS h.q.hp (by decide) (0) with U|U;linarith only[d2,d3,d5,d6,un,ay,ez,erz,I,B,D,U];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ay,erz,B,U];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,I,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,I,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,I,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,I,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,I,B,D];linarith only[d2,h.q.he.1,d3,h.b0,d4,d5,un,ut,ay,erz,az,I];linarith only[d2,d8,d3,h.b0,d4,d5,un,ut,yn,kz,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,un,ut,ue,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.bi
  have d3:=h.pay.pole.1
  have d4:=h.q.hc
  have d5:=h.q.hv.1
  have d6:=h.q.he.1
  have d7:=h.q.hi
  have d8:=h.so
  have d9:=h.b0
  have e0:=h.q.he.2
  have e1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with I|I
  ·rcases step53 w (38) with F|F;rcases ubV hb0 (by decide) (1) with D|D;linarith only[d5,h.q.ha,d9,d8,un,ut,yn,cm,hg,ie,hw,high.eq,D];linarith only[d7,d2,d8,un,ut,av,yn,cm,hg,ie,high.eq,F,D];rcases h.ueM high.toHigh53 with ⟨D,a7⟩|D|⟨D,a7,b1,b4⟩|⟨D,a7,b1,b4⟩;linarith only[d6,d5,d9,d2,d8,un,ay,cm,hg,high.eq,I,F,D];rcases h.bucket hg with U|⟨U,W⟩|⟨U,W⟩|⟨U,W⟩;rcases step53 e (0) with N|N;exact jLb fun A=>FQ.f9 Bf 0 d5 d9 d8 ie high.eq I F D U N;rcases ubS h.q.hp (by decide) (12) with J|J;linarith only[d4,d5,d8,un,ut,yn,hg,la,high.eq,I,F,N,J];exact jLb fun A=>FQ.f5 J9 0 high.eq F D U N J;linarith only[d5,h.q.ha,d9,d8,un,ut,yn,ie,hw,high.eq,I,U,W];exact jLb fun A=>j0 J7 0 d5 e1 h.q.ha d9 d8 hw high.eq I U;exact jLb fun A=>j0 J7 1 d5 e1 h.q.ha d9 d8 hw high.eq I U;rcases ubS (ubj a) (by decide) (0) with U|U;exact jLb fun A=>w0 JV 0 ay a7 U;rcases ubS h.q.hp (by decide) (13) with N|N;rcases step53 k (19) with J|J;linarith only[d5,d9,d8,d3,un,cm,hg,ie,high.eq,I,a7,U,J];rcases h.vCases with K|⟨K,c2,c6,c7,c8,c9⟩;linarith only[e0,d7,d2,d3,un,cm,hg,I,U,N,J,K];exact jLb fun A=>y0 J0 3 a7 c2;rcases ubS (ubj a) (by decide) (1) with J|J;linarith only[d6,d5,d9,d2,d8,d3,un,ay,cm,high.eq,I,N,J];linarith only[d6,d5,d9,d2,d8,d3,un,cm,hg,I,N,J];linarith only[e0,d5,d9,d2,d8,d3,un,ay,cm,hg,high.eq,I,b1]
  ·rcases h.bucket hg with F|⟨F,B⟩|⟨F,B⟩|⟨F,B⟩
   ·rcases h.vCases with D|⟨D,a7,b1,b4,b9,c0⟩
    ·rcases h.ueM high.toHigh53 with ⟨U,W⟩|U|⟨U,W,t,a5⟩|⟨U,W,t,a5⟩
     ·linarith only[d4,d6,d2,un,ay,ie,lm,high.eq,high.w5,I,F,D,U]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with N|N|N;rcases h.ubv high.toHigh53 with ⟨J,o⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0,a8⟩|⟨J,o,a3,a0,a8⟩;linarith only[d4,d6,d7,d2,un,yn,lm,high.eq,I,F,D,U,J];rcases ubS h.q.hp (by decide) (10) with K|K;linarith only[d4,h.q.ha,d2,d3,un,yn,lm,high.eq,I,F,D,o,K];linarith only[d4,d7,d2,d3,un,yn,high.eq,I,F,D,U,o,K];rcases ubS h.q.hp (by decide) (10) with K|K;exact jLb fun A=>l0 J6 0 e0 h.q.ha hg lm D o K;exact jLb fun A=>q0 JX 0 d7 high.eq F D U o a3 K;exact jLb fun A=>q0 JX 1 d5 ie lm high.eq U o;exact jLb fun A=>q0 JX 1 d5 ie lm high.eq U o;rcases h.ubv high.toHigh53 with ⟨J,o⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0,a8⟩|⟨J,o,a3,a0,a8⟩;linarith only[d4,d6,d7,d5,d2,un,yn,high.eq,high.w2,I,F,N,J];rcases ubS h.q.hp (by decide) (10) with K|K;linarith only[d4,d2,d3,un,yn,lm,high.eq,high.w2,I,F,D,N,K];linarith only[d4,d6,d7,d2,d3,un,yn,high.eq,I,F,D,N,K];linarith only[d4,d7,d2,d3,un,yn,lm,high.eq,I,F,D,N,o];exact jLb fun A=>q0 JX 2 d5 ie lm high.eq N o;exact jLb fun A=>q0 JX 2 d5 ie lm high.eq N o;exact jLb fun A=>y0 J0 0 U N
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with N|N|N;rcases h.ubv high.toHigh53 with ⟨J,o⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0,a8⟩|⟨J,o,a3,a0,a8⟩;exact jLb fun A=>y0 J0 1 U J;linarith only[d4,d7,d2,d3,un,ay,high.eq,I,F,D,W,t,o];linarith only[d4,d7,d2,d3,un,ay,high.eq,I,F,D,W,t,o];rcases ubS h.q.hp (by decide) (11) with K|K;exact jLb fun A=>q0 JX 3 d5 hg ie high.eq W t o K;linarith only[d4,d6,d2,d3,un,ay,ie,high.eq,I,F,D,t,K];rcases ubS h.q.hp (by decide) (11) with K|K;exact jLb fun A=>q0 JX 3 d5 hg ie high.eq W t o K;linarith only[d4,d6,d2,d3,un,ay,ie,high.eq,I,F,D,t,K];exact jLb fun A=>y0 J0 2 W N;linarith only[d4,d6,d2,d3,un,ay,ie,high.eq,I,F,D,t,N]
     ·rcases h.ubv high.toHigh53 with ⟨N,s⟩|⟨N,s,a9,b2⟩|⟨N,s,a9,b2⟩|⟨N,s,a9,b2,b8⟩|⟨N,s,a9,b2,b8⟩
      ·exact jLb fun A=>y0 J0 1 U N
      ·linarith only[d4,d7,d2,d3,un,ay,high.eq,I,F,D,W,s,a9]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with J|J|J;rcases step53 a (3) with K|K;rcases step53 p (53) with S|S;rcases step53 k (26) with M|M;exact jLb fun A=>j0 J7 2 e0 lm high.eq I F D s M;linarith only[d4,e0,d2,d3,un,ay,lm,high.eq,F,D,a5,K,S,M];rcases step53 e (0) with M|M;exact jLb fun A=>FQ.f3 Be 0 d7 D s M;linarith only[d4,d2,d3,un,ay,lm,high.eq,high.w5,I,F,D,K,M];rcases ubS (ubj a) (by decide) (1) with S|S;exact jLb fun A=>w0 JV 1 ay K S;rcases step53 r (23) with M|M;exact jLb fun A=>l0 J6 1 e0 hg lm D s K M;rcases step53 p (35) with Q|Q;rcases ubS h.q.hp (by decide) (11) with O|O;exact jLb fun A=>w0 JV 2 e0 M O;linarith only[d4,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,J,O];rcases ubS h.q.hp (by decide) (11) with O|O;exact jLb fun A=>w0 JV 2 e0 M O;linarith only[d4,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,J,O];exact jLb fun A=>y0 J0 2 W J;rcases ubS (ubj a) (by decide) (1) with K|K;exact jLb fun A=>w0 JV 3 ay J K;rcases ubS h.q.hp (by decide) (11) with S|S;exact jLb fun A=>l0 J6 2 e0 hg lm D s J S;rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with M|M|M;linarith only[d4,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,S,M];exact jLb fun A=>q0 JX 4 d7 high.eq F D t s S M;linarith only[d4,d7,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,M]
      ·rcases ubS (ubj a) (by decide) (1) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases step53 k (26) with S|S;linarith only[d4,d2,d3,un,ay,ie,lm,high.eq,I,F,D,J,S];rcases ubS h.q.hp (by decide) (11) with M|M;linarith only[d4,d2,d3,un,ay,high.eq,F,D,W,s,K,S,M];exact jLb fun A=>l0 J6 3 d6 ay high.eq F s J M;exact jLb fun A=>y0 J0 2 W K;exact jLb fun A=>w0 JV 4 ay J K;rcases ubS h.q.hp (by decide) (11) with K|K;linarith only[d4,d2,d3,un,ya,ie,high.eq,high.w5,I,F,D,J,K];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 e (0) with M|M;rcases step53 k (27) with Q|Q;exact jLb fun A=>j0 J7 3 d5 ie I F U K S M Q;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,I,F,D,S,Q];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,K,M];exact jLb fun A=>FQ.f5 J9 1 d6 high.eq F s K S;rcases ubS (ubj a) (by decide) (3) with M|M;exact jLb fun A=>w0 JV 5 ay S M;rcases step53 r (25) with Q|Q;exact jLb fun A=>q0 JX 5 d5 e1 hg ie high.eq high.w5 S Q;rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with O|O|O;rcases step53 e (0) with V|V;linarith only[d4,d2,d3,un,ie,I,F,D,M,Q,O,V];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,Q,V];linarith only[d4,d6,d7,d2,d3,un,high.eq,I,F,D,M,Q,O];rcases ubS (ubj a) (by decide) (5) with V|V;exact jLb fun A=>w0 JV 6 ay O V;rcases step53 k (27) with j|j;linarith only[d4,d2,d3,un,ie,high.eq,high.w5,I,F,D,O,V,j];rcases ubS (ubj a) (by decide) (7) with l|l;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,high.w5,F,D,j,l];linarith only[d4,d6,d7,d2,d3,un,high.w5,I,F,D,j,l]
      ·rcases ubS (ubj a) (by decide) (1) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases step53 k (26) with S|S;linarith only[d4,d2,d3,un,ay,ie,lm,high.eq,I,F,D,J,S];rcases ubS h.q.hp (by decide) (11) with M|M;linarith only[d4,d2,d3,un,ay,high.eq,F,D,W,s,K,S,M];exact jLb fun A=>l0 J6 3 d6 ay high.eq F s J M;exact jLb fun A=>y0 J0 2 W K;exact jLb fun A=>w0 JV 4 ay J K;rcases ubS h.q.hp (by decide) (11) with K|K;linarith only[d4,d2,d3,un,ya,ie,high.eq,high.w5,I,F,D,J,K];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 e (0) with M|M;rcases step53 k (27) with Q|Q;exact jLb fun A=>j0 J7 3 d5 ie I F U K S M Q;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,I,F,D,S,Q];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,K,M];exact jLb fun A=>FQ.f5 J9 1 d6 high.eq F s K S;rcases ubS (ubj a) (by decide) (3) with M|M;exact jLb fun A=>w0 JV 5 ay S M;rcases step53 r (25) with Q|Q;exact jLb fun A=>q0 JX 5 d5 e1 hg ie high.eq high.w5 S Q;rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with O|O|O;rcases step53 e (0) with V|V;linarith only[d4,d2,d3,un,ie,I,F,D,M,Q,O,V];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,Q,V];linarith only[d4,d6,d7,d2,d3,un,high.eq,I,F,D,M,Q,O];rcases ubS (ubj a) (by decide) (5) with V|V;exact jLb fun A=>w0 JV 6 ay O V;rcases step53 k (27) with j|j;linarith only[d4,d2,d3,un,ie,high.eq,high.w5,I,F,D,O,V,j];rcases ubS (ubj a) (by decide) (7) with l|l;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,high.w5,F,D,j,l];linarith only[d4,d6,d7,d2,d3,un,high.w5,I,F,D,j,l]
    ·linarith only[d4,d7,d2,d3,un,yn,ie,high.eq,high.w2,I,F,D,a7]
   ·linarith only[d6,d5,d9,d2,d8,un,ut,yn,lm,high.eq,high.w2,F,B]
   ·linarith only[d6,d5,d9,d2,d8,un,ut,yn,lm,high.eq,high.w2,F,B]
   ·linarith only[d6,d7,d5,d2,d8,un,ut,yn,cm,lm,high.eq,high.w2,B]
theorem uCnr:EvenRules53 32 ⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.q.hv.1
  have d4:=h.bi
  have d5:=h.so
  have d6:=h.pay.pole.1
  have d8:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with I|I|I;rcases h.ucJ with ⟨F,B⟩|⟨F,B⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩;linarith only[d2,d3,h.b0,d4,d5,un,yn,ay,erz,az,I,F];rcases step53 w (0) with D|D;linarith only[d2,h.q.he.1,h.q.hi,d4,d6,un,yn,ezr,kwz,I,D];rcases ubS h.q.hp (by decide) (0) with U|U;linarith only[d2,d3,d5,d6,un,ay,ez,erz,I,B,D,U];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ay,erz,B,U];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,erz,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,erz,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,erz,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,erz,B,D];rcases ubS (ubj a) (by decide) (1) with D|D;linarith only[d2,d3,d4,d5,d6,un,ay,erz,az,I,B,D];linarith only[d2,d8,d3,h.b0,d4,d5,d6,un,ya,erz,B,D];linarith only[d2,h.q.he.1,d3,h.b0,d4,d5,un,ut,ay,erz,az,I];linarith only[d2,d8,d3,h.b0,d4,d5,un,ut,yn,kz,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,un,ut,ue,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.bi
  have d3:=h.pay.pole.1
  have d4:=h.q.hc
  have d5:=h.q.hv.1
  have d6:=h.q.he.1
  have d7:=h.q.hi
  have d8:=h.so
  have d9:=h.q.he.2
  have e1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with I|I
  ·rcases step53 w (38) with F|F;rcases ubV hb0 (by decide) (1) with D|D;linarith only[d9,d5,d8,un,ut,yn,cm,hg,ie,la,hw,high.eq,D];linarith only[d7,d2,d8,un,ut,av,yn,cm,hg,ie,high.eq,F,D];rcases h.ueM high.toHigh53 with ⟨D,a7⟩|D|⟨D,a7,b1,b4⟩|⟨D,a7,b1,b4⟩;linarith only[d6,d5,h.b0,d2,d8,un,ay,cm,hg,high.eq,I,F,D];rcases h.bucket hg with U|⟨U,W⟩|⟨U,W⟩|⟨U,W⟩;rcases step53 e (0) with N|N;exact jLb fun A=>FQ.f9 Bf 0 d5 h.b0 d8 ie high.eq I F D U N;rcases ubS h.q.hp (by decide) (12) with J|J;linarith only[d4,d9,d5,e1,d8,un,ut,yn,hg,la,high.eq,I,J];exact jLb fun A=>FQ.f5 J9 0 high.eq F D U N J;linarith only[d9,d5,d8,un,ut,yn,ie,la,hw,high.eq,I,U,W];exact jLb fun A=>j0 J7 0 d5 e1 h.q.ha h.b0 d8 hw high.eq I U;exact jLb fun A=>j0 J7 1 d5 e1 h.q.ha h.b0 d8 hw high.eq I U;rcases ubS (ubj a) (by decide) (0) with U|U;exact jLb fun A=>w0 JV 0 ay a7 U;rcases ubS h.q.hp (by decide) (13) with N|N;rcases step53 k (19) with J|J;linarith only[d5,d2,d8,d3,un,cm,hg,ie,high.eq,I,a7,U,J];rcases h.vCases with K|⟨K,c2,c6,c7,c8,c9⟩;linarith only[d9,d7,d2,d3,un,cm,hg,I,U,N,J,K];exact jLb fun A=>y0 J0 3 a7 c2;rcases ubS (ubj a) (by decide) (1) with J|J;linarith only[d6,d5,h.b0,d2,d8,d3,un,ay,cm,high.eq,I,N,J];linarith only[d6,d5,h.b0,d2,d8,d3,un,cm,hg,I,N,J];linarith only[d9,d5,h.b0,d2,d8,d3,un,ay,cm,hg,high.eq,I,b1]
  ·rcases h.bucket hg with F|⟨F,B⟩|⟨F,B⟩|⟨F,B⟩
   ·rcases h.vCases with D|⟨D,a7,b1,b4,b9,c0⟩
    ·rcases h.ueM high.toHigh53 with ⟨U,W⟩|U|⟨U,W,t,a5⟩|⟨U,W,t,a5⟩
     ·linarith only[d4,d6,d2,un,ay,ie,lm,high.eq,high.w5,I,F,D,U]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with N|N|N;rcases h.ubv high.toHigh53 with ⟨J,o⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0,a8⟩|⟨J,o,a3,a0,a8⟩;linarith only[d4,d6,d7,d2,un,yn,lm,high.eq,I,F,D,U,J];rcases ubS h.q.hp (by decide) (10) with K|K;linarith only[d4,h.q.ha,d2,d3,un,yn,lm,high.eq,I,F,D,o,K];linarith only[d4,d7,d2,d3,un,yn,high.eq,I,F,D,U,o,K];rcases ubS h.q.hp (by decide) (10) with K|K;exact jLb fun A=>l0 J6 0 d9 h.q.ha hg lm D o K;exact jLb fun A=>q0 JX 0 d7 high.eq F D U o a3 K;exact jLb fun A=>q0 JX 1 d5 ie lm high.eq U o;exact jLb fun A=>q0 JX 1 d5 ie lm high.eq U o;rcases h.ubv high.toHigh53 with ⟨J,o⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0,a8⟩|⟨J,o,a3,a0,a8⟩;linarith only[d4,d6,d7,d5,d2,un,yn,high.eq,high.w2,I,F,N,J];rcases ubS h.q.hp (by decide) (10) with K|K;linarith only[d4,d2,d3,un,yn,lm,high.eq,high.w2,I,F,D,N,K];linarith only[d4,d6,d7,d2,d3,un,yn,high.eq,I,F,D,N,K];linarith only[d4,d7,d2,d3,un,yn,lm,high.eq,I,F,D,N,o];exact jLb fun A=>q0 JX 2 d5 ie lm high.eq N o;exact jLb fun A=>q0 JX 2 d5 ie lm high.eq N o;exact jLb fun A=>y0 J0 0 U N
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with N|N|N;rcases h.ubv high.toHigh53 with ⟨J,o⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩|⟨J,o,a3,a0,a8⟩|⟨J,o,a3,a0,a8⟩;exact jLb fun A=>y0 J0 1 U J;linarith only[d4,d7,d2,d3,un,ay,high.eq,I,F,D,W,t,o];linarith only[d4,d7,d2,d3,un,ay,high.eq,I,F,D,W,t,o];rcases ubS h.q.hp (by decide) (11) with K|K;exact jLb fun A=>q0 JX 3 d5 hg ie high.eq W t o K;linarith only[d4,d6,d2,d3,un,ay,ie,high.eq,I,F,D,t,K];rcases ubS h.q.hp (by decide) (11) with K|K;exact jLb fun A=>q0 JX 3 d5 hg ie high.eq W t o K;linarith only[d4,d6,d2,d3,un,ay,ie,high.eq,I,F,D,t,K];exact jLb fun A=>y0 J0 2 W N;linarith only[d4,d6,d2,d3,un,ay,ie,high.eq,I,F,D,t,N]
     ·rcases h.ubv high.toHigh53 with ⟨N,s⟩|⟨N,s,a9,b2⟩|⟨N,s,a9,b2⟩|⟨N,s,a9,b2,b8⟩|⟨N,s,a9,b2,b8⟩
      ·exact jLb fun A=>y0 J0 1 U N
      ·linarith only[d4,d7,d2,d3,un,ay,high.eq,I,F,D,W,s,a9]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with J|J|J;rcases step53 a (3) with K|K;rcases step53 p (53) with S|S;rcases step53 k (26) with M|M;exact jLb fun A=>j0 J7 2 d9 lm high.eq I F D s M;linarith only[d4,d9,d2,d3,un,ay,lm,high.eq,F,D,a5,K,S,M];rcases step53 e (0) with M|M;exact jLb fun A=>FQ.f3 Be 0 d7 D s M;linarith only[d4,d2,d3,un,ay,lm,high.eq,high.w5,I,F,D,K,M];rcases ubS (ubj a) (by decide) (1) with S|S;exact jLb fun A=>w0 JV 1 ay K S;rcases step53 r (23) with M|M;exact jLb fun A=>l0 J6 1 d9 hg lm D s K M;rcases step53 p (35) with Q|Q;rcases ubS h.q.hp (by decide) (11) with O|O;exact jLb fun A=>w0 JV 2 d9 M O;linarith only[d4,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,J,O];rcases ubS h.q.hp (by decide) (11) with O|O;exact jLb fun A=>w0 JV 2 d9 M O;linarith only[d4,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,J,O];exact jLb fun A=>y0 J0 2 W J;rcases ubS (ubj a) (by decide) (1) with K|K;exact jLb fun A=>w0 JV 3 ay J K;rcases ubS h.q.hp (by decide) (11) with S|S;exact jLb fun A=>l0 J6 2 d9 hg lm D s J S;rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with M|M|M;linarith only[d4,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,S,M];exact jLb fun A=>q0 JX 4 d7 high.eq F D t s S M;linarith only[d4,d7,d2,d3,un,ay,high.eq,high.w5,I,F,D,s,M]
      ·rcases ubS (ubj a) (by decide) (1) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases step53 k (26) with S|S;linarith only[d4,d2,d3,un,ay,ie,lm,high.eq,I,F,D,J,S];rcases ubS h.q.hp (by decide) (11) with M|M;linarith only[d4,d2,d3,un,ay,high.eq,F,D,W,s,K,S,M];exact jLb fun A=>l0 J6 3 d6 ay high.eq F s J M;exact jLb fun A=>y0 J0 2 W K;exact jLb fun A=>w0 JV 4 ay J K;rcases ubS h.q.hp (by decide) (11) with K|K;linarith only[d4,d2,d3,un,ya,ie,high.eq,high.w5,I,F,D,J,K];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 e (0) with M|M;rcases step53 k (27) with Q|Q;exact jLb fun A=>j0 J7 3 d5 ie I F U K S M Q;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,I,F,D,S,Q];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,K,M];exact jLb fun A=>FQ.f5 J9 1 d6 high.eq F s K S;rcases ubS (ubj a) (by decide) (3) with M|M;exact jLb fun A=>w0 JV 5 ay S M;rcases step53 r (25) with Q|Q;exact jLb fun A=>q0 JX 5 d5 e1 hg ie high.eq high.w5 S Q;rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with O|O|O;rcases step53 e (0) with V|V;linarith only[d4,d2,d3,un,ie,I,F,D,M,Q,O,V];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,Q,V];linarith only[d4,d6,d7,d2,d3,un,high.eq,I,F,D,M,Q,O];rcases ubS (ubj a) (by decide) (5) with V|V;exact jLb fun A=>w0 JV 6 ay O V;rcases step53 k (27) with j|j;linarith only[d4,d2,d3,un,ie,high.eq,high.w5,I,F,D,O,V,j];rcases ubS (ubj a) (by decide) (7) with l|l;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,high.w5,F,D,j,l];linarith only[d4,d6,d7,d2,d3,un,high.w5,I,F,D,j,l]
      ·rcases ubS (ubj a) (by decide) (1) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases step53 k (26) with S|S;linarith only[d4,d2,d3,un,ay,ie,lm,high.eq,I,F,D,J,S];rcases ubS h.q.hp (by decide) (11) with M|M;linarith only[d4,d2,d3,un,ay,high.eq,F,D,W,s,K,S,M];exact jLb fun A=>l0 J6 3 d6 ay high.eq F s J M;exact jLb fun A=>y0 J0 2 W K;exact jLb fun A=>w0 JV 4 ay J K;rcases ubS h.q.hp (by decide) (11) with K|K;linarith only[d4,d2,d3,un,ya,ie,high.eq,high.w5,I,F,D,J,K];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 e (0) with M|M;rcases step53 k (27) with Q|Q;exact jLb fun A=>j0 J7 3 d5 ie I F U K S M Q;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,I,F,D,S,Q];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,K,M];exact jLb fun A=>FQ.f5 J9 1 d6 high.eq F s K S;rcases ubS (ubj a) (by decide) (3) with M|M;exact jLb fun A=>w0 JV 5 ay S M;rcases step53 r (25) with Q|Q;exact jLb fun A=>q0 JX 5 d5 e1 hg ie high.eq high.w5 S Q;rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with O|O|O;rcases step53 e (0) with V|V;linarith only[d4,d2,d3,un,ie,I,F,D,M,Q,O,V];linarith only[d4,e1,d2,d3,un,ay,high.eq,high.w5,I,F,D,Q,V];linarith only[d4,d6,d7,d2,d3,un,high.eq,I,F,D,M,Q,O];rcases ubS (ubj a) (by decide) (5) with V|V;exact jLb fun A=>w0 JV 6 ay O V;rcases step53 k (27) with j|j;linarith only[d4,d2,d3,un,ie,high.eq,high.w5,I,F,D,O,V,j];rcases ubS (ubj a) (by decide) (7) with l|l;linarith only[d4,d6,d7,d2,d3,un,ay,high.eq,high.w5,F,D,j,l];linarith only[d4,d6,d7,d2,d3,un,high.w5,I,F,D,j,l]
    ·linarith only[d4,d7,d2,d3,un,yn,ie,high.eq,high.w2,I,F,D,a7]
   ·linarith only[d6,d5,h.b0,d2,d8,un,ut,yn,lm,high.eq,high.w2,F,B]
   ·linarith only[d6,d5,h.b0,d2,d8,un,ut,yn,lm,high.eq,high.w2,F,B]
   ·linarith only[d6,d7,d5,d2,d8,un,ut,yn,cm,lm,high.eq,high.w2,B]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsBranchE32Cert0x66
section ProofsBranchE64Cert0x66
namespace ProximityPrize.SubmissionBinaryLower
private def Yx:FQ.R:=.le (.sub (.sub (.sub ZVO QlG) QAg) Zge) Vc
private def JC:FQ.R:=.le QQ (.k 146)
private def JD:FQ.R:=.le Q3 (.k 87)
private def YU:FQ.R:=.le XKr QSB
private def Ys:FQ.R:=.le Qid (.mul 2 QFb)
private def YV:FQ.R:=.le (.add (.k 90) Q1) Q3
private def YW:FQ.R:=.le (.add QJX Qbv) QF
private def YX:FQ.R:=.le XgF Q3
private def Yt:FQ.R:=.le (.sub (.sub (.sub ZVO QlG) QAg) Zge) XL
private def Yu:FQ.R:=.le Q3A (.mul 2 Qbv)
private def YY:FQ.R:=.le Q8 (.k 122)
private def Yv:FQ.R:=.le (.mul 2 WxO) QjD
private def YZ:FQ.R:=.le Q8 (.k 126)
private def Y0:FQ.R:=.le (.add (.k 54) Q1) QJ
private def Y1:FQ.R:=.le Q8 (.k 119)
private def Y2:FQ.R:=.le Ze7 QH
private def Y3:FQ.R:=.le Qqr (.add (.add (.add Qcz Qcm) (.mul 7 Q5)) V5)
private def Y4:FQ.R:=.le Q5 QSe
private def Y5:FQ.R:=.le Wlg WN
private def Y6:FQ.R:=.le WQ1 QSB
private def Y7:FQ.R:=.le Zga WN
private def Yp:FQ.R:=.le (.sub (.sub (.add VdJ (.mul 35 QW)) QnZ) Q0f) QQ
private def Y8:FQ.R:=.le (.add W24 Qbv) QF
private def Y9:FQ.R:=.le QjD (.mul 2 QFb)
private def Ja:FQ.R:=.le QQ (.k 374)
private def Jb:FQ.R:=.le Q3 (.k 89)
private def Jc:FQ.R:=.le Xgz QH
private def Jd:FQ.R:=.le (.mul 2 WxO) WN
private def Je:FQ.R:=.le QH Zyu
private def Jf:FQ.R:=.le (.add (.mul 4 Qbv) Qbv) Q3
private def Jg:FQ.R:=.le QQ (.k 390)
private def Jh:FQ.R:=.le QF ZVj
private def Jj:FQ.R:=.le QF Qbv
private def Jk:FQ.R:=.le Q3 Qbv
private def Jm:FQ.R:=.le QF W24
private def Jo:FQ.R:=.le (.mul 64 Wbz) WGG
private def Jp:FQ.R:=.le Q3n ZVv
private def Jq:FQ.R:=.le Q0e ZVv
private def Jr:FQ.R:=.le ZTn QF
private def Js:FQ.R:=.le WD WQ3
private def Jt:FQ.R:=.le QF Wk6
private def Ju:FQ.R:=.le QH QFe
private def Jv:FQ.R:=.le WqR QH
private def Jw:FQ.R:=.le WqR Q5
private def YS:FQ.R:=.le QQ (.k 375)
private def Jx:FQ.R:=.le WQj QJ
private def Jy:FQ.R:=.le Q3 (.k 88)
private def JA:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub QIw Qea) Q9) Q3)) (.mul 35 Q3)) QnZ) Q0f) Q8
private def JB:FQ.R:=.le Q8 (.k 377)
private abbrev Bg:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩,⟨[WE5,W9],[1,1]⟩]
private theorem Bb:FQ.allOk 1 Bg=true:=by decide +kernel
private abbrev Bh:List FQ.C:=[⟨[QJI,W9,QLo],[1,1,1]⟩,⟨[Y4,Qa3,Y5],[1,1,1]⟩,⟨[QJI,Qmn,QLo],[1,1,1]⟩,⟨[XM,WP,Qgx],[1,1,1]⟩,⟨[Qjd,Vi,Qgx],[1,1,1]⟩,⟨[QbV,XEK,XF7],[1,1,1]⟩]
private theorem J8:FQ.allOk 2 Bh=true:=by decide +kernel
private abbrev Br:List FQ.C:=[⟨[Qa,WP,QBe,Qr],[2,1,1,3]⟩]
private theorem Bc:FQ.allOk 3 Br=true:=by decide +kernel
private abbrev Bs:List FQ.C:=[⟨[Xo,Qb,Qr,QZw,Qa3],[3,2,1,1,2]⟩,⟨[Qc3,QnH,Jq,Qdc,Q2R],[2,1,1,3,2]⟩,⟨[Qc3,VmQ,Jw,WFH,Vte],[2,2,2,2,1]⟩]
private theorem J5:FQ.allOk 4 Bs=true:=by decide +kernel
private abbrev Bt:List FQ.C:=[⟨[Qk,WjT,Qqc,Wkq,Y7,VcJ],[4,1,2,1,3,2]⟩,⟨[Qk,WjT,Qqc,Wkq,Jd,Je],[4,1,2,1,3,2]⟩,⟨[Qc3,W0h,ZdH,ZdI,Q2R],[1,2,2,1,1]⟩,⟨[Qk,Xe,QLH,Wbr,Zeg],[2,2,2,2,1]⟩,⟨[Xe,QLH,Wbr,Qax,Zeg],[2,2,2,(-2),1]⟩,⟨[Xe,QLH,XfE,Qax,Zeg],[2,2,2,(-2),1]⟩]
private theorem J4:FQ.allOk 5 Bt=true:=by decide +kernel
private abbrev Bu:List FQ.C:=[⟨[Xo,Wxl,QuH,WP,Qgt,VaQ,ZSv],[19,2,8,5,5,10,8]⟩,⟨[Xo,Wxl,QuH,WP,Qgt,ZSv,VaQ],[19,2,8,5,5,8,10]⟩,⟨[Xo,Qtx,QlY,WP,Qgt,Vna,WFX],[7,8,2,3,3,6,12]⟩,⟨[Qk,Xe,Qtx,Qew,QlY,WFX,Vna],[3,2,4,1,1,6,3]⟩,⟨[Xo,Qk,Xe,Wxl,QuH,Ys,QnE],[2,5,5,1,4,4,5]⟩,⟨[Qk,Zei,ZeJ,Qgw,We,ZeG,Jo],[12,2,12,12,10,22,7]⟩,⟨[Xo,Qk,Xe,Qw,Qtx,QlY,Wbk],[5,3,3,3,4,1,6]⟩,⟨[Xo,Qk,Xe,Qw,QlY,WwI,ZvO],[5,3,3,3,1,(-4),6]⟩,⟨[Xo,Qtx,QlY,WP,Qgt,QaB,Qqn],[19,8,2,3,3,6,12]⟩]
private theorem J2:FQ.allOk 6 Bu=true:=by decide +kernel
private abbrev Bv:List FQ.C:=[⟨[Qd4,QwJ,Qvf,QlW,WP,QhH,WwS,QJL],[11,2,5,8,5,5,2,10]⟩,⟨[Qd4,QwJ,Qvf,QlW,WP,QhH,YV,ZSO],[11,2,4,8,5,5,2,8]⟩,⟨[Xo,QdO,Qhj,Q2O,WP,Qgt,YX,Ys],[29,12,(-10),2,5,5,10,18]⟩,⟨[Qk,Xe,QdO,Qew,QkY,Qhj,Qk9,Qqn],[6,4,2,2,2,3,3,3]⟩,⟨[Qk,Xe,Wkz,QdO,Qew,Zdl,WFX,VbA],[3,2,3,4,1,1,6,3]⟩,⟨[Qk,Qew,QkY,Qhj,Qk9,XGL],[3,3,1,2,2,1]⟩,⟨[Qk,Xe,Qgw,QwJ,Qvf,QlW,XFC,QJL],[10,4,6,2,5,8,2,10]⟩,⟨[Qk,Xe,Qgw,QwJ,Qvf,QlW,Jc,QJL],[10,6,4,2,5,8,2,10]⟩,⟨[Qk,Xe,Qgw,QwJ,Qvf,QlW,Yv,QJL],[10,4,6,2,5,8,2,10]⟩,⟨[Qk,Xe,QdO,Qew,Qhj,Q2O,Jf,QJL],[5,3,6,2,(-5),1,5,9]⟩,⟨[Xo,QdO,Qhj,Q2O,WP,Qgt,ZSv,VaK],[29,12,(-10),2,5,5,18,10]⟩,⟨[Xo,Qhj,Q2O,QlW,WP,Qgt,Jk,VaQ],[11,8,2,24,5,5,8,18]⟩,⟨[Qd4,QwJ,Qvf,QlW,WP,QhH,Yv,ZSO],[9,2,5,8,5,5,2,10]⟩,⟨[We,Qj,Qp,Qk,QcZ,Jp,VaC,WPI],[2,7,3,1,1,1,3,2]⟩,⟨[We,Qj,Qp,Qk,QcZ,WPb,Jr,Js],[2,7,3,1,1,1,3,2]⟩,⟨[Xo,QkY,Qhj,WP,Qgt,XdU,QlW,We],[7,2,12,3,3,12,16,6]⟩,⟨[Qk,Xe,QwJ,QhH,QlW,Q2C,ZSM,Qvf],[4,6,2,2,8,2,10,5]⟩,⟨[Xo,Qk,Xe,Wkz,QdO,Zdl,Zve,Qqn],[5,3,3,3,4,1,3,6]⟩,⟨[Qk,Xe,Qgw,QwJ,Qvf,QlW,Q2C,ZSN],[10,4,6,2,5,8,2,10]⟩,⟨[Qk,Xe,Qew,QkY,Qhj,Zdk,ZuB,Vcz],[3,2,1,1,3,2,3,3]⟩,⟨[Xo,Xe,Qhj,Qdm,Qax,Vd,Zdk,XGh],[3,1,(-1),1,(-5),(-1),(-2),3]⟩]
private theorem JM:FQ.allOk 7 Bv=true:=by decide +kernel
private abbrev Bw:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,VbK,Zuo],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,VbK,WPm],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[Qd4,QEL,Qtp,Qvf,QJn,WP,QhH,QJL],[7,2,6,3,4,3,3,6]⟩,⟨[Xo,QUs,Qsn,Qsj,ZSe,WP,Qgt,YU,Ys],[29,10,12,(-10),2,5,5,10,18]⟩,⟨[Qd4,Qtp,Zvp,Qvf,QJn,WP,QhH,YW,QJL],[22,(-2),4,9,12,10,10,2,18]⟩,⟨[Qk,Qsn,Qew,Qsj,Zv,Qk9,WFX,Y3,Qb2],[14,2,14,(-5),4,5,3,2,9]⟩,⟨[Xo,Qk,Xe,QUs,Qsn,Qsj,ZSe,ZSv,Y6],[7,5,5,5,6,(-5),1,9,5]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Qk9,Wbn],[3,1,3,1,2,2,1]⟩]
private theorem JZ:FQ.allOk 8 Bw=true:=by decide +kernel
private abbrev Bx:List FQ.C:=[⟨[Qd4,Qsn,Qtp,Qvf,WP,QhH,Yx,WwS,JC,JD],[43,20,(-10),20,21,1,1,30,2,70]⟩,⟨[Qk,Qsn,Qgw,Qtp,Qvf,Yp,Y8,Y9,Ja,Jb],[21,118,21,(-59),20,1,64,19,1,119]⟩,⟨[Qw,Qk,Qgw,Qtp,Qvf,QJn,Yp,Jg,QaA,Jh],[19,21,21,60,20,120,1,1,100,55]⟩,⟨[Qd4,Qtp,QJn,WP,QhH,Yx,WwS,W0I,VuT,Jj],[43,20,40,21,1,1,20,40,2,30]⟩,⟨[Qd4,Qtp,QJn,WP,QhH,Yx,W0I,Jm,ZeN,WwS],[43,20,40,21,1,1,40,30,2,20]⟩,⟨[We,Qa,Qj,Qk,QcZ,Wp9,Qmo,Wxq,Jt,WPb],[4,1,2,1,1,4,(-2),2,1,1]⟩,⟨[We,Qj,Qk,QcZ,Wp9,Qmo,QH0,Wxq,Ju,WPb],[7,5,2,2,4,(-2),1,2,2,1]⟩,⟨[We,Qa,Qk,QcZ,WkM,Wxq,VmR,Jv,Zet,WPb],[8,5,1,1,4,4,5,6,4,4]⟩,⟨[Qk,Qgw,QEL,Qtp,Zvp,Yp,Qvf,QJn,YS,Qg3],[228,228,5,30,30,3,60,160,3,43]⟩,⟨[Qk,Qgw,Qtp,Yp,QJn,Q2C,Jx,Jy,YS,Qdx],[21,21,5,1,10,5,40,15,1,24]⟩]
private theorem J3:FQ.allOk 9 Bx=true:=by decide +kernel
private abbrev By:List FQ.C:=[⟨[Qa,Wbv,QsG,Qvf,Q5S,WP,QhH,Yt,Yu,YY,Yv],[38,70,60,20,120,40,20,1,70,2,100]⟩,⟨[Qd4,Wbv,QsG,Zef,Q5S,WP,QhH,Yt,Yu,YZ,Y0],[497,170,80,20,240,239,59,9,170,18,360]⟩,⟨[Qd4,Wbv,QsG,Qvf,Q5S,WP,QhH,Yt,Y1,Yu,Y2],[43,70,60,20,120,21,1,1,2,70,100]⟩,⟨[Qj,Qb,Qnk,Qmo,JA,Q5S,Qlf,W1S,QfZ,JB,Qa3],[40,19,40,5,1,10,40,15,5,1,19]⟩]
private theorem Ba:FQ.allOk 10 By=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem uCnu:EvenRules53 64 ⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.so,h.oddLimit,un,ut,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (0) with I|I;linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.oddLimit,re,un,ut,hg,hw,I];rcases h.vCases with F|⟨F,B,a4,a6,c3,c1⟩;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hg,hw,I,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,hg,hw,F,B,a4]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.pay.pole.1
  have d4:=h.bi
  have d5:=h.q.hv.1
  have d6:=h.q.he.2
  have d7:=h.q.hi
  have d8:=h.q.hv.2
  have d9:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with I|I
  ·rcases ubS (ubj a) (by decide) (0) with F|F;rcases ubS h.q.hp (by decide) (25) with D|D;linarith only[d6,d5,d8,h.so,un,ut,cm,hg,la,high.eq,I,F,D];rcases h.bucket hg with U|⟨U,W⟩|⟨U,W⟩|⟨U,W⟩;linarith only[d2,d9,d5,h.b0,d4,h.so,un,ut,ay,high.eq,F,D,U];linarith only[d5,d8,h.so,un,ut,ie,la,hw,high.eq,I,F,U,W];exact jLb fun A=>j0 JZ 0 d5 d8 h.q.ha h.b0 h.so hw high.eq I U;exact jLb fun A=>j0 JZ 1 d5 d8 h.q.ha h.b0 h.so hw high.eq I U;rcases step53 r (52) with D|D;linarith only[d6,d5,d4,h.so,un,ut,ya,cm,hg,high.eq,I,F,D];rcases ubS (ubj a) (by decide) (1) with U|U;linarith only[d6,d5,h.b0,d4,h.so,un,ut,cm,hg,I,D,U];linarith only[d6,d7,d5,d4,h.so,un,ut,ya,cm,hg,high.eq,I,U]
  ·rcases h.bucket hg with F|⟨F,B⟩|⟨F,B⟩|⟨F,B⟩
   ·rcases h.vCases with D|⟨D,a7,b1,b4,b9,c0⟩
    ·rcases h.ubv high.toHigh53 with ⟨U,W⟩|⟨U,W,t,a5⟩|⟨U,W,t,a5⟩|⟨U,W,t,a5,b5⟩|⟨U,W,t,a5,b5⟩
     ·linarith only[d2,d9,d4,un,ya,ie,lm,high.eq,high.w5,I,F,D,U]
     ·rcases ubS (ubj a) (by decide) (0) with N|N;rcases ubS h.q.hp (by decide) (21) with J|J;linarith only[d2,d4,d3,un,lm,high.eq,high.w2,I,F,D,W,N,J];linarith only[d2,d9,d7,d4,d3,un,ay,high.eq,I,F,D,N,J];linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,W,t,N]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with N|N|N
      ·rcases h.ueM high.toHigh53 with ⟨J,o⟩|J|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩;exact jLb fun A=>y0 Bb 0 U J;rcases ubS (ubj a) (by decide) (0) with K|K;rcases step53 k (53) with S|S;exact jLb fun A=>j0 JZ 2 d6 lm high.eq I F D W S;linarith only[d2,d7,d4,d3,un,lm,high.eq,F,D,W,J,K,S];exact jLb fun A=>w0 J8 0 ya J K;linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,W,o,a3];rcases step53 r (44) with K|K;rcases step53 k (53) with S|S;exact jLb fun A=>j0 JZ 2 d6 lm high.eq I F D W S;linarith only[d2,d7,d4,d3,un,ya,lm,high.eq,F,D,N,K,S];rcases step53 p (146) with S|S;rcases step53 w (87) with M|M;exact jLb fun A=>FQ.f9 J3 0 d6 hg high.eq I D W a0 K S M;rcases ubS h.q.hp (by decide) (22) with Q|Q;exact jLb fun A=>l0 J2 0 d6 high.w5 F D W M Q;rcases step53 a (7) with O|O;linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,W,Q,O];rcases step53 b (0) with V|V;rcases step53 k (54) with j|j;linarith only[d2,d3,un,ya,high.eq,high.w5,I,F,D,N,O,V,j];linarith only[d2,d7,d3,un,ya,high.eq,high.w5,I,F,D,N,V,j];exact jLb fun A=>FQ.f4 J5 0 d6 d4 D W V;rcases step53 k (53) with M|M;exact jLb fun A=>q0 JM 0 d6 high.w5 I F D W K M;rcases ubS (ubj a) (by decide) (4) with Q|Q;rcases step53 b (0) with O|O;rcases ubS h.q.hp (by decide) (22) with V|V;rcases step53 p (156) with j|j;linarith only[d2,d6,d3,un,ya,high.eq,high.w5,F,D,a0,M,O,V,j];rcases step53 w (87) with l|l;linarith only[d2,d6,d7,d3,un,ya,hg,high.eq,I,D,K,O,l];exact jLb fun A=>l0 J2 1 d6 high.w5 F D W V l;rcases step53 a (7) with j|j;linarith only[d2,d7,d3,un,ya,high.eq,I,F,D,W,O,V,j];rcases step53 k (54) with l|l;linarith only[d2,d3,un,high.eq,high.w5,I,F,D,N,Q,O,j,l];linarith only[d2,d7,d3,un,ay,high.eq,high.w5,F,D,N,Q,O,l];exact jLb fun A=>FQ.f4 J5 0 d6 d4 D W O;rcases ubS h.q.hp (by decide) (23) with O|O;exact jLb fun A=>j0 JZ 3 d6 ya hg high.eq high.w5 D W Q O;rcases step53 w (90) with V|V;linarith only[d2,d7,d4,d3,un,ya,hg,high.eq,I,D,W,O,V];rcases step53 k (54) with j|j;exact jLb fun A=>q0 JM 1 d6 high.w5 I F D W V j;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,W,N,j]
      ·linarith only[d2,d7,d4,d3,un,ya,lm,high.eq,I,F,D,W,N]
      ·rcases h.ueM high.toHigh53 with ⟨J,o⟩|J|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩;exact jLb fun A=>y0 Bb 0 U J;exact jLb fun A=>y0 Bb 1 N J;linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,W,N,a3];rcases step53 k (53) with K|K;exact jLb fun A=>j0 JZ 4 d6 high.eq high.w5 I F D W N K;rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases ubS (ubj a) (by decide) (4) with M|M;rcases step53 p (122) with Q|Q;rcases step53 b (0) with O|O;rcases step53 a (8) with V|V;linarith only[d2,d3,un,ya,high.eq,high.w5,I,F,D,a0,K,Q,O,V];rcases ubS h.q.hp (by decide) (23) with j|j;exact jLb fun A=>q0 JM 2 d6 hg high.eq high.w5 D W V j;exact jLb fun A=>FQ.f10 Ba 0 d7 ay high.eq I F D W a0 M Q j;exact jLb fun A=>FQ.f4 J5 0 d6 d4 D W O;rcases step53 b (0) with O|O;rcases ubS h.q.hp (by decide) (22) with V|V;rcases step53 p (156) with j|j;linarith only[d2,d6,d3,un,ya,high.eq,high.w5,F,D,a0,K,O,V,j];rcases step53 w (87) with l|l;linarith only[d2,d6,d7,d3,un,ya,hg,high.eq,D,N,K,O,l];exact jLb fun A=>l0 J2 1 d6 high.w5 F D W V l;rcases step53 p (126) with j|j;rcases step53 k (54) with l|l;linarith only[d2,d3,un,ya,high.eq,high.w5,I,F,D,S,O,V,l];exact jLb fun A=>FQ.f10 Ba 1 d6 ay high.eq high.w5 F D W a0 M j l;rcases step53 a (7) with l|l;linarith only[d2,d7,d3,un,ya,high.eq,I,F,D,W,O,V,l];rcases step53 k (54) with a2|a2;linarith only[d2,d3,un,high.eq,high.w5,I,F,D,S,M,O,l,a2];linarith only[d2,d6,d7,d3,un,ay,high.eq,F,D,S,M,O,a2];exact jLb fun A=>FQ.f4 J5 0 d6 d4 D W O;rcases ubS h.q.hp (by decide) (23) with Q|Q;exact jLb fun A=>j0 JZ 3 d6 ya hg high.eq high.w5 D W M Q;rcases step53 w (90) with O|O;linarith only[d2,d7,d4,d3,un,ya,hg,high.eq,I,D,W,Q,O];rcases step53 k (54) with V|V;exact jLb fun A=>q0 JM 1 d6 high.w5 I F D W O V;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,W,S,V];rcases step53 e (0) with M|M;exact jLb fun A=>FQ.f3 Bc 0 d7 D W M;rcases step53 p (158) with Q|Q;linarith only[d2,d6,d4,d3,un,ya,high.eq,high.w5,F,D,a0,K,S,Q];rcases step53 r (44) with O|O;exact jLb fun A=>l0 J2 2 d6 hg lm D W N O;linarith only[d2,d6,d7,d4,d3,un,ya,high.eq,I,F,D,S,O];rcases step53 e (0) with M|M;exact jLb fun A=>FQ.f3 Bc 0 d7 D W M;rcases step53 p (119) with Q|Q;rcases step53 b (0) with O|O;rcases ubS (ubj a) (by decide) (4) with V|V;rcases step53 r (47) with j|j;linarith only[d2,d6,d3,un,high.eq,high.w5,F,D,a0,K,Q,O,V,j];exact jLb fun A=>FQ.f10 Ba 2 d6 ay high.eq I F D W a0 Q V j;rcases ubS h.q.hp (by decide) (23) with j|j;exact jLb fun A=>j0 JZ 3 d6 ya hg high.eq high.w5 D W V j;linarith only[d2,d7,d3,un,ya,high.eq,high.w5,I,F,D,M,O,j];exact jLb fun A=>FQ.f4 J5 0 d6 d4 D W O;rcases step53 b (0) with O|O;rcases step53 k (54) with V|V;linarith only[d2,d3,un,ya,high.eq,high.w5,I,F,D,S,M,O,V];linarith only[d2,d7,d3,un,ya,high.eq,high.w5,I,F,D,M,O,V];exact jLb fun A=>FQ.f4 J5 0 d6 d4 D W O
     ·rcases ubS h.q.hp (by decide) (22) with N|N
      ·rcases step53 r (44) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases ubS (ubj a) (by decide) (1) with S|S;rcases step53 e (0) with M|M;exact jLb fun A=>j0 JZ 5 d5 hg ie high.eq U W J K M;rcases ubS h.q.hp (by decide) (21) with Q|Q;exact jLb fun A=>q0 JM 3 d5 d8 hg ie lm high.eq W Q;exact jLb fun A=>w0 J8 1 J M Q;exact jLb fun A=>q0 JM 4 d5 d8 ya hg ie lm J S;exact jLb fun A=>q0 JM 5 d5 ie lm high.eq W K;exact jLb fun A=>l0 J2 3 d5 d8 hg ie lm J K;rcases ubS (ubj a) (by decide) (2) with K|K;linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,t,N,J,K];exact jLb fun A=>j0 JZ 6 d6 d5 d8 ya hg high.eq high.w5 N K
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with J|J|J
       ·rcases step53 r (46) with K|K;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,N,J,K];rcases step53 k (53) with S|S;exact jLb fun A=>q0 JM 6 d5 d8 ie high.w5 I F N S;rcases ubS h.q.hp (by decide) (24) with M|M;rcases ubS (ubj a) (by decide) (5) with Q|Q;rcases step53 r (48) with O|O;rcases step53 e (0) with V|V;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,K,V];linarith only[d2,d4,d3,un,high.w5,F,D,t,S,Q,O,V];linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,t,M,Q,O];linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,S,M,Q];rcases step53 r (50) with Q|Q;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,M,Q];rcases step53 e (0) with O|O;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,Q,O];linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,t,S,O]
       ·exact jLb fun A=>FQ.f5 J4 0 d9 high.eq F W N J
       ·rcases ubS h.q.hp (by decide) (23) with K|K;rcases step53 p (374) with S|S;rcases step53 w (89) with M|M;exact jLb fun A=>FQ.f9 J3 1 d5 hg ie high.eq I a5 J K S M;exact jLb fun A=>l0 J2 4 d6 d5 d8 high.w5 F K M;rcases step53 k (53) with M|M;exact jLb fun A=>q0 JM 6 d5 d8 ie high.w5 I F N M;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,J,K,M];rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 r (48) with M|M;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,K,S,M];rcases step53 e (0) with Q|Q;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,S,M,Q];rcases step53 k (53) with O|O;exact jLb fun A=>q0 JM 7 d5 d8 ie high.w5 I F M O;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,t,Q,O];exact jLb fun A=>FQ.f5 J4 1 d9 high.eq F W K S;rcases ubS h.q.hp (by decide) (24) with M|M;rcases step53 k (53) with Q|Q;exact jLb fun A=>q0 JM 8 d5 d8 ie high.w5 I F K Q;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,S,M,Q];rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with Q|Q|Q;rcases step53 r (50) with O|O;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,M,Q,O];rcases step53 e (0) with V|V;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,Q,O,V];linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,O,V];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,I,F,D,M,Q];rcases ubS h.q.hp (by decide) (25) with O|O;linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,Q,O];rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with V|V|V;rcases step53 r (52) with j|j;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,O,V,j];rcases step53 e (0) with l|l;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,V,j,l];linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,j,l];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,I,F,D,O,V];rcases step53 p (390) with j|j;rcases step53 r (53) with l|l;exact jLb fun A=>q0 JM 9 d5 d8 hg ie high.eq high.w5 V l;rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with a2|a2|a2;rcases ubS (ubj a) (by decide) (10) with a1|a1;linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,a5,j,l,a2,a1];linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];exact jLb fun A=>FQ.f9 J3 2 d9 d5 ie high.eq I F a5 j l a2;rcases step53 k (55) with a1|a1;linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d5,d4,d3,un,ya,ie,high.eq,high.w5,I,F,a5,j,a1];rcases step53 r (53) with l|l;exact jLb fun A=>q0 JM 9 d5 d8 hg ie high.eq high.w5 V l;rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with a2|a2|a2;rcases ubS (ubj a) (by decide) (10) with a1|a1;linarith only[d2,d4,d3,un,ay,high.eq,high.w5,I,F,D,l,a2,a1];linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,t,l,a2];rcases step53 k (55) with a1|a1;linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,high.w5,I,F,D,a1]
     ·rcases ubS h.q.hp (by decide) (22) with N|N
      ·rcases step53 r (44) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases ubS (ubj a) (by decide) (1) with S|S;rcases step53 e (0) with M|M;exact jLb fun A=>j0 JZ 5 d5 hg ie high.eq U W J K M;rcases ubS h.q.hp (by decide) (21) with Q|Q;exact jLb fun A=>q0 JM 3 d5 d8 hg ie lm high.eq W Q;exact jLb fun A=>w0 J8 1 J M Q;exact jLb fun A=>q0 JM 4 d5 d8 ya hg ie lm J S;exact jLb fun A=>q0 JM 5 d5 ie lm high.eq W K;exact jLb fun A=>l0 J2 3 d5 d8 hg ie lm J K;rcases ubS (ubj a) (by decide) (2) with K|K;linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,t,N,J,K];exact jLb fun A=>j0 JZ 6 d6 d5 d8 ya hg high.eq high.w5 N K
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with J|J|J
       ·rcases step53 r (46) with K|K;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,N,J,K];rcases step53 k (53) with S|S;exact jLb fun A=>q0 JM 6 d5 d8 ie high.w5 I F N S;rcases ubS h.q.hp (by decide) (24) with M|M;rcases ubS (ubj a) (by decide) (5) with Q|Q;rcases step53 r (48) with O|O;rcases step53 e (0) with V|V;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,K,V];linarith only[d2,d4,d3,un,high.w5,F,D,t,S,Q,O,V];linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,t,M,Q,O];linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,S,M,Q];rcases step53 r (50) with Q|Q;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,M,Q];rcases step53 e (0) with O|O;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,Q,O];linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,t,S,O]
       ·exact jLb fun A=>FQ.f5 J4 0 d9 high.eq F W N J
       ·rcases ubS h.q.hp (by decide) (23) with K|K;rcases step53 p (374) with S|S;rcases step53 w (89) with M|M;exact jLb fun A=>FQ.f9 J3 1 d5 hg ie high.eq I a5 J K S M;exact jLb fun A=>l0 J2 4 d6 d5 d8 high.w5 F K M;rcases step53 k (53) with M|M;exact jLb fun A=>q0 JM 6 d5 d8 ie high.w5 I F N M;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,J,K,M];rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 r (48) with M|M;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,K,S,M];rcases step53 e (0) with Q|Q;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,S,M,Q];rcases step53 k (53) with O|O;exact jLb fun A=>q0 JM 7 d5 d8 ie high.w5 I F M O;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,t,Q,O];exact jLb fun A=>FQ.f5 J4 1 d9 high.eq F W K S;rcases ubS h.q.hp (by decide) (24) with M|M;rcases step53 k (53) with Q|Q;exact jLb fun A=>q0 JM 8 d5 d8 ie high.w5 I F K Q;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,S,M,Q];rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with Q|Q|Q;rcases step53 r (50) with O|O;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,M,Q,O];rcases step53 e (0) with V|V;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,Q,O,V];linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,O,V];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,I,F,D,M,Q];rcases ubS h.q.hp (by decide) (25) with O|O;linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,Q,O];rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with V|V|V;rcases step53 r (52) with j|j;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,O,V,j];rcases step53 e (0) with l|l;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,V,j,l];linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,j,l];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,I,F,D,O,V];rcases step53 p (390) with j|j;rcases step53 r (53) with l|l;exact jLb fun A=>q0 JM 9 d5 d8 hg ie high.eq high.w5 V l;rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with a2|a2|a2;rcases ubS (ubj a) (by decide) (10) with a1|a1;linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,a5,j,l,a2,a1];linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];exact jLb fun A=>FQ.f9 J3 2 d9 d5 ie high.eq I F a5 j l a2;rcases step53 k (55) with a1|a1;linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d5,d4,d3,un,ya,ie,high.eq,high.w5,I,F,a5,j,a1];rcases step53 r (53) with l|l;exact jLb fun A=>q0 JM 9 d5 d8 hg ie high.eq high.w5 V l;rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with a2|a2|a2;rcases ubS (ubj a) (by decide) (10) with a1|a1;linarith only[d2,d4,d3,un,ay,high.eq,high.w5,I,F,D,l,a2,a1];linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,t,l,a2];rcases step53 k (55) with a1|a1;linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,high.w5,I,F,D,a1]
    ·linarith only[d2,d6,d7,d4,d3,un,ya,high.eq,high.w2,I,F,D,a7]
   ·linarith only[d5,h.q.ha,h.b0,d4,h.so,un,ut,ya,lm,la,high.eq,F,B]
   ·linarith only[d5,h.q.ha,h.b0,d4,h.so,un,ut,ya,lm,la,high.eq,F,B]
   ·linarith only[d7,d5,d4,h.so,un,ut,ya,cm,lm,la,high.eq,high.w2,B]
theorem uCnv:EvenRules53 64 ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with I|⟨I,b6,c4,c5,d0,b7⟩;rcases step53 k (0) with F|F;linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.oddLimit,re,un,ut,hg,hw,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hg,hw,I,F];rcases ubS (ubj a) (by decide) (0) with F|F;rcases step53 k (2) with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,I,c4,c5,F,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,hw,I,F,D];exact jLb fun A=>w0 J8 2 ya b6 F
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.pay.pole.1
  have d4:=h.bi
  have d5:=h.q.he.2
  have d6:=h.q.hv.1
  have d7:=h.q.hi
  have d8:=h.q.hv.2
  have d9:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with I|I
  ·rcases ubS (ubj a) (by decide) (0) with F|F;rcases ubS h.q.hp (by decide) (25) with D|D;linarith only[d5,d6,d8,d4,un,ut,cm,hg,la,high.eq,I,F,D];rcases h.bucket hg with U|⟨U,W⟩|⟨U,W⟩|⟨U,W⟩;linarith only[d2,d9,h.b0,d4,h.so,un,ut,ay,ie,high.eq,F,D,U];linarith only[d6,d8,h.so,un,ut,ie,la,hw,high.eq,I,F,U,W];exact jLb fun A=>j0 JZ 0 d6 d8 h.q.ha h.b0 h.so hw high.eq I U;exact jLb fun A=>j0 JZ 1 d6 d8 h.q.ha h.b0 h.so hw high.eq I U;rcases step53 r (52) with D|D;linarith only[d5,d6,d4,h.so,un,ut,ya,cm,hg,high.eq,I,F,D];rcases ubS (ubj a) (by decide) (1) with U|U;linarith only[d5,d7,d6,d4,h.so,un,ut,cm,hg,I,D,U];linarith only[d5,d7,d6,d4,h.so,un,ut,ya,cm,hg,high.eq,I,U]
  ·rcases h.bucket hg with F|⟨F,B⟩|⟨F,B⟩|⟨F,B⟩
   ·rcases h.vCases with D|⟨D,a7,b1,b4,b9,c0⟩
    ·rcases h.ubv high.toHigh53 with ⟨U,W⟩|⟨U,W,t,a5⟩|⟨U,W,t,a5⟩|⟨U,W,t,a5,b5⟩|⟨U,W,t,a5,b5⟩
     ·linarith only[d2,d9,d4,un,ya,ie,lm,high.eq,high.w5,I,F,D,U]
     ·rcases ubS (ubj a) (by decide) (0) with N|N;rcases ubS h.q.hp (by decide) (21) with J|J;linarith only[d2,d4,d3,un,lm,high.eq,high.w2,I,F,D,W,N,J];linarith only[d2,d9,d7,d4,d3,un,ay,high.eq,I,F,D,N,J];linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,W,t,N]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with N|N|N
      ·rcases h.ueM high.toHigh53 with ⟨J,o⟩|J|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩;exact jLb fun A=>y0 Bb 0 U J;rcases ubS (ubj a) (by decide) (0) with K|K;rcases step53 k (53) with S|S;exact jLb fun A=>j0 JZ 2 d5 lm high.eq I F D W S;linarith only[d2,d7,d4,d3,un,lm,high.eq,F,D,W,J,K,S];exact jLb fun A=>w0 J8 0 ya J K;linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,W,o,a3];rcases step53 r (44) with K|K;rcases step53 k (53) with S|S;exact jLb fun A=>j0 JZ 2 d5 lm high.eq I F D W S;linarith only[d2,d7,d4,d3,un,ya,lm,high.eq,F,D,N,K,S];rcases step53 p (146) with S|S;rcases step53 w (87) with M|M;exact jLb fun A=>FQ.f9 J3 0 d5 hg high.eq I D W a0 K S M;rcases ubS h.q.hp (by decide) (22) with Q|Q;exact jLb fun A=>l0 J2 0 d5 high.w5 F D W M Q;rcases step53 a (7) with O|O;linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,W,Q,O];rcases step53 b (0) with V|V;rcases step53 k (54) with j|j;linarith only[d2,d3,un,ya,high.eq,high.w5,I,F,D,N,O,V,j];linarith only[d2,d7,d3,un,ya,high.eq,high.w5,I,F,D,N,V,j];exact jLb fun A=>FQ.f4 J5 0 d5 d4 D W V;rcases step53 k (53) with M|M;exact jLb fun A=>q0 JM 0 d5 high.w5 I F D W K M;rcases ubS (ubj a) (by decide) (4) with Q|Q;rcases step53 b (0) with O|O;rcases ubS h.q.hp (by decide) (22) with V|V;rcases step53 p (156) with j|j;rcases step53 a (4) with l|l;exact jLb fun A=>FQ.f9 J3 3 d5 high.eq F D W a0 K M j l;exact jLb fun A=>q0 JM 10 d5 hg high.eq high.w5 D W V l;rcases step53 w (87) with l|l;linarith only[d2,d5,d7,d3,un,ya,hg,high.eq,I,D,K,O,l];exact jLb fun A=>l0 J2 1 d5 high.w5 F D W V l;rcases step53 k (54) with j|j;linarith only[d2,d3,un,ya,high.eq,I,F,D,W,N,O,V,j];linarith only[d2,d7,d3,un,ay,high.eq,high.w5,F,D,N,Q,O,j];exact jLb fun A=>FQ.f4 J5 0 d5 d4 D W O;rcases ubS h.q.hp (by decide) (23) with O|O;exact jLb fun A=>j0 JZ 3 d5 ya hg high.eq high.w5 D W Q O;rcases step53 w (90) with V|V;linarith only[d2,d7,d4,d3,un,ya,hg,high.eq,I,D,W,O,V];rcases step53 k (54) with j|j;exact jLb fun A=>q0 JM 1 d5 high.w5 I F D W V j;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,W,N,j]
      ·linarith only[d2,d7,d4,d3,un,ya,lm,high.eq,I,F,D,W,N]
      ·rcases h.ueM high.toHigh53 with ⟨J,o⟩|J|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩
       ·exact jLb fun A=>y0 Bb 0 U J
       ·exact jLb fun A=>y0 Bb 1 N J
       ·linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,W,N,a3]
       ·rcases step53 k (53) with K|K;exact jLb fun A=>j0 JZ 4 d5 high.eq high.w5 I F D W N K;rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases ubS (ubj a) (by decide) (4) with M|M;rcases step53 p (122) with Q|Q;rcases step53 b (0) with O|O;rcases step53 a (8) with V|V;linarith only[d2,d5,d3,un,ya,high.eq,high.w5,I,F,D,a0,Q,O,V];rcases ubS h.q.hp (by decide) (23) with j|j;exact jLb fun A=>q0 JM 2 d5 hg high.eq high.w5 D W V j;exact jLb fun A=>FQ.f10 Ba 0 d7 ay high.eq I F D W a0 M Q j;exact jLb fun A=>FQ.f4 J5 0 d5 d4 D W O;rcases step53 b (0) with O|O;rcases ubS h.q.hp (by decide) (22) with V|V;rcases step53 p (156) with j|j;rcases step53 a (4) with l|l;linarith only[d2,d5,d3,un,ya,high.eq,high.w5,F,D,a0,K,O,j,l];exact jLb fun A=>q0 JM 10 d5 hg high.eq high.w5 D W V l;rcases step53 a (4) with l|l;rcases step53 p (158) with a2|a2;linarith only[d2,d5,d3,un,ya,high.eq,high.w5,F,D,a0,K,O,l,a2];rcases step53 w (87) with a1|a1;linarith only[d2,d5,d7,d3,un,ya,hg,high.eq,D,N,K,O,a1];exact jLb fun A=>q0 JM 11 d5 high.eq high.w5 F D W l a1;exact jLb fun A=>q0 JM 10 d5 hg high.eq high.w5 D W V l;rcases step53 p (126) with j|j;rcases step53 k (54) with l|l;linarith only[d2,d3,un,ya,high.eq,I,F,D,a0,S,O,V,j,l];exact jLb fun A=>FQ.f10 Ba 1 d5 ay high.eq high.w5 F D W a0 M j l;rcases step53 k (54) with l|l;linarith only[d2,d3,un,ya,high.eq,I,F,D,W,S,O,V,l];linarith only[d2,d7,d3,un,ay,high.eq,high.w5,F,D,S,M,O,l];exact jLb fun A=>FQ.f4 J5 0 d5 d4 D W O;rcases ubS h.q.hp (by decide) (23) with Q|Q;exact jLb fun A=>j0 JZ 3 d5 ya hg high.eq high.w5 D W M Q;rcases step53 w (90) with O|O;linarith only[d2,d7,d4,d3,un,ya,hg,high.eq,I,D,W,Q,O];rcases step53 k (54) with V|V;exact jLb fun A=>q0 JM 1 d5 high.w5 I F D W O V;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,W,S,V];rcases step53 e (0) with M|M;exact jLb fun A=>FQ.f3 Bc 0 d7 D W M;rcases step53 p (158) with Q|Q;rcases step53 r (44) with O|O;exact jLb fun A=>l0 J2 2 d5 hg lm D W N O;exact jLb fun A=>FQ.f9 J3 4 d5 high.eq F D W a0 K S Q O;rcases step53 r (44) with O|O;exact jLb fun A=>l0 J2 2 d5 hg lm D W N O;linarith only[d2,d5,d7,d4,d3,un,ya,high.eq,I,F,D,S,O];rcases step53 e (0) with M|M;exact jLb fun A=>FQ.f3 Bc 0 d7 D W M;rcases step53 p (119) with Q|Q;rcases step53 b (0) with O|O;rcases ubS (ubj a) (by decide) (4) with V|V;rcases step53 r (47) with j|j;linarith only[d2,d5,d3,un,high.eq,high.w5,F,D,a0,K,Q,O,V,j];exact jLb fun A=>FQ.f10 Ba 2 d5 ay high.eq I F D W a0 Q V j;rcases ubS h.q.hp (by decide) (23) with j|j;exact jLb fun A=>j0 JZ 3 d5 ya hg high.eq high.w5 D W V j;rcases step53 k (54) with l|l;exact jLb fun A=>q0 JM 12 d5 high.w5 I F D W j l;linarith only[d2,d7,d3,un,ya,high.eq,high.w5,I,F,D,M,O,l];exact jLb fun A=>FQ.f4 J5 0 d5 d4 D W O;rcases step53 b (0) with O|O;rcases step53 k (54) with V|V;linarith only[d2,d3,un,ya,high.eq,high.w5,I,F,D,S,M,O,V];linarith only[d2,d7,d3,un,ya,high.eq,high.w5,I,F,D,M,O,V];exact jLb fun A=>FQ.f4 J5 0 d5 d4 D W O
     ·rcases ubS h.q.hp (by decide) (22) with N|N
      ·rcases step53 r (44) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases ubS (ubj a) (by decide) (1) with S|S;rcases step53 e (0) with M|M;exact jLb fun A=>j0 JZ 5 d6 hg ie high.eq U W J K M;rcases ubS h.q.hp (by decide) (21) with Q|Q;exact jLb fun A=>q0 JM 3 d6 d8 hg ie lm high.eq W Q;exact jLb fun A=>w0 J8 1 J M Q;exact jLb fun A=>q0 JM 4 d6 d8 ya hg ie lm J S;exact jLb fun A=>q0 JM 5 d6 ie lm high.eq W K;exact jLb fun A=>l0 J2 3 d6 d8 hg ie lm J K;rcases ubS (ubj a) (by decide) (2) with K|K;linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,t,N,J,K];exact jLb fun A=>j0 JZ 6 d5 d6 d8 ya hg high.eq high.w5 N K
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with J|J|J
       ·rcases step53 r (46) with K|K;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,N,J,K];rcases step53 k (53) with S|S;exact jLb fun A=>q0 JM 6 d6 d8 ie high.w5 I F N S;rcases ubS h.q.hp (by decide) (24) with M|M;rcases ubS (ubj a) (by decide) (5) with Q|Q;rcases step53 r (48) with O|O;rcases step53 e (0) with V|V;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,K,V];linarith only[d2,d4,d3,un,high.w5,F,D,t,S,Q,O,V];linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,t,M,Q,O];linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,S,M,Q];rcases step53 r (50) with Q|Q;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,M,Q];rcases step53 e (0) with O|O;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,Q,O];linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,t,S,O]
       ·exact jLb fun A=>FQ.f5 J4 0 d9 high.eq F W N J
       ·rcases ubS h.q.hp (by decide) (23) with K|K;rcases step53 p (374) with S|S;rcases step53 w (89) with M|M;exact jLb fun A=>FQ.f9 J3 1 d6 hg ie high.eq I a5 J K S M;exact jLb fun A=>l0 J2 4 d5 d6 d8 high.w5 F K M;rcases step53 k (53) with M|M;exact jLb fun A=>q0 JM 6 d6 d8 ie high.w5 I F N M;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,J,K,M];rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 r (48) with M|M;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,K,S,M];rcases step53 e (0) with Q|Q;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,S,M,Q];rcases step53 k (53) with O|O;exact jLb fun A=>q0 JM 7 d6 d8 ie high.w5 I F M O;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,t,Q,O];exact jLb fun A=>FQ.f5 J4 1 d9 high.eq F W K S;rcases ubS h.q.hp (by decide) (24) with M|M;rcases step53 k (53) with Q|Q;exact jLb fun A=>q0 JM 8 d6 d8 ie high.w5 I F K Q;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,S,M,Q];rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with Q|Q|Q;rcases step53 r (50) with O|O;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,M,Q,O];rcases step53 e (0) with V|V;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,Q,O,V];linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,O,V];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,I,F,D,M,Q];rcases ubS h.q.hp (by decide) (25) with O|O;linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,Q,O];rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with V|V|V;rcases step53 r (52) with j|j;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,O,V,j];rcases step53 e (0) with l|l;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,V,j,l];linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,j,l];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,I,F,D,O,V];rcases step53 p (390) with j|j;rcases step53 r (53) with l|l;exact jLb fun A=>q0 JM 9 d6 d8 hg ie high.eq high.w5 V l;rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with a2|a2|a2;rcases ubS (ubj a) (by decide) (10) with a1|a1;linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,a5,j,l,a2,a1];linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];exact jLb fun A=>FQ.f9 J3 2 d9 d6 ie high.eq I F a5 j l a2;rcases step53 k (55) with a1|a1;linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d6,d4,d3,un,ya,ie,high.eq,high.w5,I,F,a5,j,a1];rcases step53 r (53) with l|l;exact jLb fun A=>q0 JM 9 d6 d8 hg ie high.eq high.w5 V l;rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with a2|a2|a2;rcases ubS (ubj a) (by decide) (10) with a1|a1;linarith only[d2,d4,d3,un,ay,high.eq,high.w5,I,F,D,l,a2,a1];linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,t,l,a2];rcases step53 k (55) with a1|a1;linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,high.w5,I,F,D,a1]
     ·rcases ubS h.q.hp (by decide) (22) with N|N
      ·rcases step53 r (44) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases ubS (ubj a) (by decide) (1) with S|S;rcases step53 e (0) with M|M;exact jLb fun A=>j0 JZ 5 d6 hg ie high.eq U W J K M;rcases ubS h.q.hp (by decide) (21) with Q|Q;exact jLb fun A=>q0 JM 3 d6 d8 hg ie lm high.eq W Q;exact jLb fun A=>w0 J8 1 J M Q;exact jLb fun A=>q0 JM 4 d6 d8 ya hg ie lm J S;exact jLb fun A=>q0 JM 5 d6 ie lm high.eq W K;exact jLb fun A=>l0 J2 3 d6 d8 hg ie lm J K;rcases ubS (ubj a) (by decide) (2) with K|K;linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,t,N,J,K];exact jLb fun A=>j0 JZ 6 d5 d6 d8 ya hg high.eq high.w5 N K
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with J|J|J
       ·rcases step53 r (46) with K|K;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,N,J,K];rcases step53 k (53) with S|S;exact jLb fun A=>q0 JM 6 d6 d8 ie high.w5 I F N S;rcases ubS h.q.hp (by decide) (24) with M|M;rcases ubS (ubj a) (by decide) (5) with Q|Q;rcases step53 r (48) with O|O;rcases step53 e (0) with V|V;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,K,V];linarith only[d2,d4,d3,un,high.w5,F,D,t,S,Q,O,V];linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,t,M,Q,O];linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,S,M,Q];rcases step53 r (50) with Q|Q;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,M,Q];rcases step53 e (0) with O|O;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,J,Q,O];linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,t,S,O]
       ·exact jLb fun A=>FQ.f5 J4 0 d9 high.eq F W N J
       ·rcases ubS h.q.hp (by decide) (23) with K|K;rcases step53 p (374) with S|S;rcases step53 w (89) with M|M;exact jLb fun A=>FQ.f9 J3 1 d6 hg ie high.eq I a5 J K S M;exact jLb fun A=>l0 J2 4 d5 d6 d8 high.w5 F K M;rcases step53 k (53) with M|M;exact jLb fun A=>q0 JM 6 d6 d8 ie high.w5 I F N M;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,J,K,M];rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 r (48) with M|M;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,K,S,M];rcases step53 e (0) with Q|Q;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,S,M,Q];rcases step53 k (53) with O|O;exact jLb fun A=>q0 JM 7 d6 d8 ie high.w5 I F M O;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,I,F,D,t,Q,O];exact jLb fun A=>FQ.f5 J4 1 d9 high.eq F W K S;rcases ubS h.q.hp (by decide) (24) with M|M;rcases step53 k (53) with Q|Q;exact jLb fun A=>q0 JM 8 d6 d8 ie high.w5 I F K Q;linarith only[d2,d4,d3,un,ya,high.eq,high.w5,F,D,t,S,M,Q];rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with Q|Q|Q;rcases step53 r (50) with O|O;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,M,Q,O];rcases step53 e (0) with V|V;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,Q,O,V];linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,O,V];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,I,F,D,M,Q];rcases ubS h.q.hp (by decide) (25) with O|O;linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,Q,O];rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with V|V|V;rcases step53 r (52) with j|j;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,O,V,j];rcases step53 e (0) with l|l;linarith only[d2,d4,d3,un,ya,ie,high.eq,I,F,D,V,j,l];linarith only[d2,d8,d4,d3,un,ya,high.eq,high.w5,I,F,D,j,l];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,I,F,D,O,V];rcases step53 p (390) with j|j;rcases step53 r (53) with l|l;exact jLb fun A=>q0 JM 9 d6 d8 hg ie high.eq high.w5 V l;rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with a2|a2|a2;rcases ubS (ubj a) (by decide) (10) with a1|a1;linarith only[d2,d4,d3,un,ay,high.eq,I,F,D,a5,j,l,a2,a1];linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];exact jLb fun A=>FQ.f9 J3 2 d9 d6 ie high.eq I F a5 j l a2;rcases step53 k (55) with a1|a1;linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d6,d4,d3,un,ya,ie,high.eq,high.w5,I,F,a5,j,a1];rcases step53 r (53) with l|l;exact jLb fun A=>q0 JM 9 d6 d8 hg ie high.eq high.w5 V l;rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with a2|a2|a2;rcases ubS (ubj a) (by decide) (10) with a1|a1;linarith only[d2,d4,d3,un,ay,high.eq,high.w5,I,F,D,l,a2,a1];linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d7,d4,d3,un,ya,high.eq,I,F,D,t,l,a2];rcases step53 k (55) with a1|a1;linarith only[d2,d4,d3,un,ya,ie,high.eq,high.w5,I,F,D,a2,a1];linarith only[d2,d9,d7,d4,d3,un,ya,high.eq,high.w5,I,F,D,a1]
    ·linarith only[d2,d5,d7,d4,d3,un,ya,high.eq,high.w2,I,F,D,a7]
   ·linarith only[d7,d6,d4,h.so,un,ut,ya,lm,la,high.eq,high.w2,F,B]
   ·linarith only[d7,d6,d4,h.so,un,ut,ya,lm,la,high.eq,high.w2,F,B]
   ·linarith only[d7,d6,d4,h.so,un,ut,ya,cm,lm,la,high.eq,high.w2,B]
theorem uCrR:EvenRules53 64 ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.bi
  have d4:=h.pay.pole.1
  have d5:=h.so
  have d6:=h.q.he.2
  have d7:=h.q.hv.1
  have d8:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with I|I|I
  ·rcases h.ucJ with ⟨F,B⟩|⟨F,B⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩
   ·linarith only[d2,d7,d3,d5,re,yn,ez,ezr,erz,I,F]
   ·rcases step53 r (0) with D|D;rcases step53 k (-1) with U|U;linarith only[d2,h.q.he.1,d7,h.q.hr,d5,d4,ut,ay,ez,I,B,U];linarith only[d2,h.q.hi,d3,d4,un,yn,ezr,I,D,U];rcases ubS (ubj a) (by decide) (0) with U|U;linarith only[d2,d3,d4,un,ay,ezr,erz,I,B,D,U];rcases step53 e (0) with N|N;rcases ubS h.q.hp (by decide) (0) with J|J;exact jLb fun A=>w0 J8 3 D N J;linarith only[d2,d8,d3,d5,d4,ut,ay,I,B,U,N,J];linarith only[d2,d7,d3,d4,ut,ay,ez,erz,I,B,U,N]
   ·rcases step53 k (0) with D|D
    ·linarith only[d2,d7,d3,d5,d4,ut,ay,ez,I,B,a4,D]
    ·rcases h.vCases with U|⟨U,W,t,a5,b5,b3⟩
     ·rcases ubS h.q.hp (by decide) (0) with N|N;exact jLb fun A=>FQ.f5 J4 2 d6 I B a4 N;rcases ubS (ubj a) (by decide) (1) with J|J;linarith only[d2,d3,d4,ut,ay,az,I,a4,D,U,N,J];linarith only[d2,d6,d3,d5,d4,ut,ez,I,D,U,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
      linarith only[d2,d8,d3,d4,yn,kz,U,b3,ve,vr,vw]
   ·rcases step53 k (0) with D|D
    ·linarith only[d2,d7,d3,d5,d4,ut,ay,ez,I,B,a4,D]
    ·rcases h.vCases with U|⟨U,W,t,a5,b5,b3⟩
     ·rcases ubS h.q.hp (by decide) (0) with N|N;exact jLb fun A=>FQ.f5 J4 2 d6 I B a4 N;rcases ubS (ubj a) (by decide) (1) with J|J;linarith only[d2,d3,d4,ut,ay,az,I,a4,D,U,N,J];linarith only[d2,d6,d3,d5,d4,ut,ez,I,D,U,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
      linarith only[d2,d8,d3,d4,yn,kz,U,b3,ve,vr,vw]
   ·rcases step53 k (0) with D|D
    ·linarith only[d2,d7,d3,d5,d4,ut,ay,ez,I,B,a4,D]
    ·rcases h.vCases with U|⟨U,W,t,a5,b5,b3⟩
     ·rcases ubS h.q.hp (by decide) (0) with N|N;exact jLb fun A=>FQ.f5 J4 2 d6 I B a4 N;rcases ubS (ubj a) (by decide) (1) with J|J;linarith only[d2,d3,d4,ut,ay,az,I,a4,D,U,N,J];linarith only[d2,d6,d3,d5,d4,ut,ez,I,D,U,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
      linarith only[d2,d8,d3,d4,yn,kz,U,b3,ve,vr,vw]
   ·rcases step53 k (0) with D|D
    ·linarith only[d2,d7,d3,d5,d4,ut,ay,ez,I,B,a4,D]
    ·rcases h.vCases with U|⟨U,W,t,a5,b5,b3⟩
     ·rcases ubS h.q.hp (by decide) (0) with N|N;exact jLb fun A=>FQ.f5 J4 2 d6 I B a4 N;rcases ubS (ubj a) (by decide) (1) with J|J;linarith only[d2,d3,d4,ut,ay,az,I,a4,D,U,N,J];linarith only[d2,d6,d3,d5,d4,ut,ez,I,D,U,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
      linarith only[d2,d8,d3,d4,yn,kz,U,b3,ve,vr,vw]
   ·rcases step53 k (0) with D|D
    ·linarith only[d2,d7,d3,d5,d4,ut,ay,ez,I,B,a4,D]
    ·rcases h.vCases with U|⟨U,W,t,a5,b5,b3⟩
     ·rcases ubS h.q.hp (by decide) (0) with N|N;exact jLb fun A=>FQ.f5 J4 2 d6 I B a4 N;rcases ubS (ubj a) (by decide) (1) with J|J;linarith only[d2,d3,d4,ut,ay,az,I,a4,D,U,N,J];linarith only[d2,d6,d3,d5,d4,ut,ez,I,D,U,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
      linarith only[d2,d8,d3,d4,yn,kz,U,b3,ve,vr,vw]
  ·linarith only[d2,h.q.he.1,d7,d8,d3,un,ut,yn,ay,erz,az,I]
  ·linarith only[d2,d6,d7,d3,d5,un,ut,yn,ez,kwz,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.bi
  have d4:=h.q.he.2
  have d5:=h.q.hv.2
  have d7:=h.q.hi
  have d8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with I|I;rcases h.vCases with F|⟨F,B,a4,a6,c3,c1⟩;rcases ubV hb0 (by decide) (0) with D|D;rcases step53 w (1) with U|U;rcases step53 k (-1) with N|N;rcases ubV hb0 (by decide) (-1) with J|J;linarith only[d2,d4,d5,h.q.hK,d3,h.so,un,ut,yn,hg,F,J];exact jLb fun A=>l0 J2 5 h.q.hv.1 h.q.hs re ie U N J;rcases step53 b (0) with J|J;linarith only[d2,d7,h.so,un,ut,ue,yn,hg,hw,F,N,J];linarith only[d2,d3,re,un,ut,yn,hg,ie,F,U,N,J];rcases ubS h.q.hp (by decide) (0) with N|N;exact jLb fun A=>q0 JM 13 d4 h.q.hv.1 d5 h.b0 h.so D U N;linarith only[d2,h.q.hv.1,d5,d3,h.so,un,ut,yn,hg,ie,D,N];exact jLb fun A=>FQ.f5 J4 3 h.q.hv.1 d5 hw I D;rcases ubV hb0 (by decide) (0) with D|D;rcases step53 w (-1) with U|U;rcases step53 k (1) with N|N;linarith only[d2,d4,d7,d3,d8,yn,hg,F,a4,a6,c1,N];linarith only[d2,d4,d7,d3,d8,yn,hg,F,a4,c1,U,N];rcases ubS h.q.hp (by decide) (0) with N|N;exact jLb fun A=>FQ.f4 J5 1 d4 a6 D U N;linarith only[d2,d5,d3,h.so,d8,yn,hg,ie,I,F,c1,N];exact jLb fun A=>FQ.f5 J4 4 d5 hw I F D;rcases ubS h.q.hp (by decide) (0) with F|F;rcases ubV hb0 (by decide) (0) with D|D;linarith only[d2,d4,d7,d3,un,ut,uv,yn,hg,I,F,D];linarith only[d2,d4,d5,d3,un,ut,uv,yn,hg,hw,F,D];rcases step53 k (3) with D|D;rcases h.vCases with U|⟨U,W,t,a5,b5,b3⟩;linarith only[d2,d4,d5,d3,h.so,un,ut,yn,hg,hw,I,U];rcases ubV hb0 (by decide) (0) with N|N;linarith only[d2,d4,d7,d3,d8,yn,hg,I,U,a5,b3,N];exact jLb fun A=>FQ.f5 J4 5 d5 hw D U N;rcases ubS h.q.hp (by decide) (1) with U|U;rcases ubV hb0 (by decide) (0) with N|N;linarith only[d2,d4,d7,d3,un,ut,uv,yn,hg,D,U,N];linarith only[d2,d4,d5,d3,un,ut,uv,yn,hg,hw,U,N];rcases step53 k (4) with N|N;rcases h.vCases with J|⟨J,o,a3,a0,a8,d1⟩;linarith only[d2,d4,d5,d3,h.so,un,ut,yn,hg,hw,D,J];linarith only[d2,d7,d3,d8,yn,hg,ie,U,N,J,a0,d1];rcases ubS h.q.hp (by decide) (2) with J|J;linarith only[d2,d4,d5,d3,un,ut,uv,yn,hg,hw,N,J];linarith only[d2,d5,d3,h.so,un,ut,uv,yn,hg,ie,hw,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.pay.pole.1
  have d3:=h.q.hv.2
  have d4:=h.bi
  have d5:=h.q.he.2
  have d6:=h.so
  have d7:=h.q.hv.1
  have d8:=h.q.hc
  have d9:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with I|⟨I,b6,c4,c5,d0,b7⟩
  ·rcases h.ubv high.toHigh53 with ⟨F,B⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6⟩|⟨F,B,a4,a6,c3⟩|⟨F,B,a4,a6,c3⟩
   ·linarith only[d3,d4,d6,av,yn,cm,hg,ie,lm,la,high.eq,I,F]
   ·rcases ubV hb0 (by decide) (2) with D|D;rcases step53 w (77) with U|U;linarith only[d3,d4,d2,ut,yn,cm,hg,ie,la,high.eq,I,D,U];rcases h.bucket hg with N|⟨N,s⟩|⟨N,s⟩|⟨N,s⟩;rcases ubS h.q.hp (by decide) (25) with J|J;exact jLb fun A=>q0 JM 14 d5 d7 d3 h.b0 d6 D U J;linarith only[d8,d3,d4,d6,d2,ut,ay,ie,high.eq,I,D,N,J];linarith only[d7,d3,d6,d2,ut,yn,ie,la,hw,high.eq,D,N,s];exact jLb fun A=>j0 JZ 0 d7 d3 h.q.ha h.b0 d6 hw high.eq D N;exact jLb fun A=>j0 JZ 1 d7 d3 h.q.ha h.b0 d6 hw high.eq D N;rcases h.bucket hg with U|⟨U,W⟩|⟨U,W⟩|⟨U,W⟩;rcases ubS h.q.hp (by decide) (20) with N|N;exact jLb fun A=>l0 J2 6 d5 d7 d3 h.q.ha hg lm N;linarith only[d8,d5,d4,d2,ut,yn,high.eq,I,B,a4,D,U,N];linarith only[d5,d3,d4,d6,d2,ut,ay,la,high.eq,I,B,U,W];rcases ubS h.q.hp (by decide) (63) with N|N;exact jLb fun A=>l0 J2 7 d5 d7 d3 h.q.ha lm U N;rcases ubS (ubj a) (by decide) (0) with J|J;rcases step53 r (128) with K|K;linarith only[d7,d4,d2,ut,yn,ie,lm,la,high.w2,U,W,N,K];rcases ubV hb0 (by decide) (7) with S|S;linarith only[d7,d3,d4,d6,d2,ut,yn,ie,la,high.eq,U,W,S];linarith only[d5,d9,d4,d2,ut,ay,high.eq,I,U,W,J,K,S];rcases step53 k (127) with K|K;linarith only[d5,d7,d3,d4,d6,d2,ut,ya,high.eq,U,W,J,K];linarith only[d4,d2,ut,ya,ie,high.eq,I,B,a4,U,W,J,K];linarith only[d5,d3,d4,d6,d2,ut,yn,cm,la,high.eq,I,B,W]
   ·rcases step53 b (0) with D|D;rcases step53 w (85) with U|U;rcases ubV hb0 (by decide) (2) with N|N;exact jLb fun A=>FQ.f9 J3 5 d5 d9 d7 h.b0 d6 hg high.eq a4 U N;linarith only[d5,d9,h.q.ha,d2,ut,yn,cm,hg,high.eq,I,D,U,N];rcases h.bucket hg with N|⟨N,s⟩|⟨N,s⟩|⟨N,s⟩;rcases h.ueM high.toHigh53 with ⟨J,o⟩|J|⟨J,o,a3,a0⟩|⟨J,o,a3,a0⟩;exact jLb fun A=>y0 Bb 0 F J;exact jLb fun A=>q0 JM 15 d5 lm high.eq I B U N J;rcases ubV hb0 (by decide) (2) with K|K;linarith only[d8,d5,d9,d7,d6,d2,ut,ay,hg,high.eq,a4,D,K];linarith only[d8,d9,d2,ut,ay,high.eq,I,B,D,U,N,a3,K];rcases ubS (ubj a) (by decide) (0) with K|K;exact jLb fun A=>w0 J8 4 ay o K;rcases ubS h.q.hp (by decide) (21) with S|S;exact jLb fun A=>l0 J2 8 d5 hg lm I B o S;rcases step53 k (43) with M|M;rcases ubV hb0 (by decide) (2) with Q|Q;exact jLb fun A=>FQ.f9 J3 6 d5 d7 h.b0 d6 hg high.eq B a4 M Q;exact jLb fun A=>q0 JM 16 d7 d3 high.w5 B N S M Q;rcases ubS (ubj a) (by decide) (1) with Q|Q;rcases ubV hb0 (by decide) (2) with O|O;exact jLb fun A=>FQ.f9 J3 7 d5 d9 h.b0 d6 ay a4 U M Q O;linarith only[d8,d9,d2,ut,ay,high.eq,I,B,D,N,S,Q,O];rcases ubS h.q.hp (by decide) (22) with O|O;rcases ubV hb0 (by decide) (2) with V|V;exact jLb fun A=>FQ.f4 J5 2 d5 U M O V;linarith only[d8,d9,d2,ut,ya,high.eq,high.w5,I,D,N,Q,O,V];rcases ubV hb0 (by decide) (2) with V|V;linarith only[d8,d5,d9,d7,d6,d2,ut,ay,hg,high.eq,a4,D,V];linarith only[d8,d9,d2,ut,ay,high.eq,high.w5,I,B,D,N,O,V];linarith only[d9,d6,d2,ut,yn,lm,la,high.eq,I,B,D,N,s];linarith only[d9,d6,d2,ut,yn,lm,la,high.eq,I,B,D,N,s];linarith only[d9,d6,d2,ut,yn,cm,lm,la,high.eq,I,B,D,s];exact jLb fun A=>FQ.f4 J5 0 d5 d4 I B D
   ·rcases ubS (ubj a) (by decide) (0) with D|D;exact jLb fun A=>j0 JZ 7 d7 ay ie lm high.eq B D;rcases ubV hb0 (by decide) (2) with U|U;linarith only[d7,d3,d6,d2,ut,ay,cm,hg,ie,hw,high.eq,B,U];rcases h.bucket hg with N|⟨N,s⟩|⟨N,s⟩|⟨N,s⟩;rcases ubS h.q.hp (by decide) (21) with J|J;exact jLb fun A=>q0 JM 17 d5 d7 d3 ya hg lm D J;rcases step53 k (52) with K|K;exact jLb fun A=>q0 JM 18 d7 d3 ie high.w5 U N J K;rcases step53 w (88) with S|S;rcases step53 p (375) with M|M;rcases step53 e (0) with Q|Q;exact jLb fun A=>FQ.f9 J3 8 d7 ie lm high.eq high.w5 a6 U N M Q;exact jLb fun A=>FQ.f9 J3 9 d7 ie high.eq a6 N J K S M Q;rcases step53 r (44) with Q|Q;linarith only[d8,d4,d2,ut,ie,lm,high.eq,I,D,U,N,J,Q];rcases step53 p (377) with O|O;rcases step53 b (0) with V|V;linarith only[d8,d7,d2,ut,ay,ie,high.eq,high.w5,a6,U,N,Q,O,V];exact jLb fun A=>FQ.f10 Ba 3 d7 d4 ie high.eq a6 N K S Q O V;rcases step53 b (0) with V|V;linarith only[d8,h.q.he.1,d9,d2,ut,ay,high.eq,high.w5,I,U,N,Q,V];linarith only[d8,d5,d4,d2,ut,ay,high.eq,I,U,N,S,Q,V];linarith only[d8,d3,d4,d2,ut,ay,ie,high.eq,high.w5,I,N,K,S];linarith only[d5,d3,d4,d6,d2,ut,ya,lm,high.eq,I,D,N,s];rcases step53 w (257) with J|J;linarith only[d4,d6,d2,ut,ya,ie,high.eq,I,B,D,N,s,J];rcases step53 r (129) with K|K;exact jLb fun A=>q0 JM 19 d7 d3 ie lm high.eq N J K;rcases ubS h.q.hp (by decide) (64) with S|S;exact jLb fun A=>w0 J8 5 d5 K S;linarith only[d3,d4,d6,d2,ut,ay,ie,high.eq,high.w5,I,N,s,S];linarith only[d5,d3,d4,d6,d2,ut,ya,cm,lm,high.eq,I,D,s]
   ·rcases ubS (ubj a) (by decide) (0) with D|D;exact jLb fun A=>j0 JZ 7 d7 ay ie lm high.eq B D;rcases ubV hb0 (by decide) (2) with U|U;linarith only[d7,d3,d6,d2,ut,ay,cm,hg,ie,hw,high.eq,B,U];rcases h.bucket hg with N|⟨N,s⟩|⟨N,s⟩|⟨N,s⟩;rcases ubS h.q.hp (by decide) (21) with J|J;exact jLb fun A=>q0 JM 17 d5 d7 d3 ya hg lm D J;rcases step53 k (52) with K|K;exact jLb fun A=>q0 JM 18 d7 d3 ie high.w5 U N J K;rcases step53 w (88) with S|S;rcases step53 p (375) with M|M;rcases step53 e (0) with Q|Q;exact jLb fun A=>FQ.f9 J3 8 d7 ie lm high.eq high.w5 a6 U N M Q;exact jLb fun A=>FQ.f9 J3 9 d7 ie high.eq a6 N J K S M Q;rcases step53 r (44) with Q|Q;linarith only[d8,d4,d2,ut,ie,lm,high.eq,I,D,U,N,J,Q];rcases step53 p (377) with O|O;rcases step53 b (0) with V|V;linarith only[d8,d7,d2,ut,ay,ie,high.eq,high.w5,a6,U,N,Q,O,V];exact jLb fun A=>FQ.f10 Ba 3 d7 d4 ie high.eq a6 N K S Q O V;rcases step53 b (0) with V|V;linarith only[d8,h.q.he.1,d9,d2,ut,ay,high.eq,high.w5,I,U,N,Q,V];linarith only[d8,d5,d4,d2,ut,ay,high.eq,I,U,N,S,Q,V];linarith only[d8,d3,d4,d2,ut,ay,ie,high.eq,high.w5,I,N,K,S];linarith only[d5,d3,d4,d6,d2,ut,ya,lm,high.eq,I,D,N,s];rcases step53 w (257) with J|J;linarith only[d4,d6,d2,ut,ya,ie,high.eq,I,B,D,N,s,J];rcases step53 r (129) with K|K;exact jLb fun A=>q0 JM 19 d7 d3 ie lm high.eq N J K;rcases ubS h.q.hp (by decide) (64) with S|S;exact jLb fun A=>w0 J8 5 d5 K S;linarith only[d3,d4,d6,d2,ut,ay,ie,high.eq,high.w5,I,N,s,S];linarith only[d5,d3,d4,d6,d2,ut,ya,cm,lm,high.eq,I,D,s]
  ·rcases ubV hb0 (by decide) (2) with F|F;linarith only[d5,d3,d4,d6,d2,yn,cm,hg,high.eq,I,b6,b7,F];rcases h.bucket hg with D|⟨D,a7⟩|⟨D,a7⟩|⟨D,a7⟩;linarith only[d8,d5,d3,d4,d2,yn,high.eq,high.w2,I,b6,b7,F,D];linarith only[d5,d3,d4,d6,d2,yn,high.eq,high.w2,I,b6,b7,D,a7];rcases ubS h.q.hp (by decide) (64) with U|U;exact jLb fun A=>q0 JM 20 d5 d3 high.eq high.w2 I b6 D U;linarith only[d9,d4,d6,d2,yn,ie,high.eq,I,b6,b7,D,a7,U];linarith only[d5,d3,d4,d6,d2,yn,cm,high.eq,high.w2,I,b6,b7,a7]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsBranchE64Cert0x66
end
section
section ProofsSpRateF73
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure weh (m:Mode53) (P:ℤ) (d:Line53) (u73:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w)->
  Zero53 k r e w v i->m.zero H (k-r+w) z L xT yT->
  0<=d.price k r e w a 0 c b v i p T u z L xT yT 0
 far:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w)->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r)->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w))->
  m.far H (k-r+w) G a k r w i xT yT->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+u73*sp
 near:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L→-H<=xT->
  Near m.spec G H a r w i L xT yT->0<=d.price k r e w a G c b v i p T u z L xT yT e+u73*sp
 main:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w)->
  High53 k r e w a H G b v i->m.main H (k-r+w) G L xT yT->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+u73*sp
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsSpRateF73
section ProofsScoreGUpper70
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem VOF {P:ℤ} (hp0:128<=P):Rules53 .g P ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨m,W,um,I,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,C,D,j,F,J,s,S,_,_,_,N,Q,_,_,l,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,x,K⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·rcases h.ucJ with ⟨R,E⟩|⟨R,E⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,J,N,l,F,S,D,m,ezr,A,B,K,R]
   ·obtain d|d:=step53 k (-1)
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,J,N,l,S,D,Q,m,I,A,B,K,d]
    ·rcases h.vCases with V|⟨V,n,A0,B0,C0,o⟩
     ·obtain f|f:=step53 e 0
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,s,l,F,D,Q,I,A,B,K,d,V,f]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,J,F,D,Q,m,I,ez,erz,A,B,K,f]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
      linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,s,F,D,Q,A,B,K,E,V,n,o,ve,vr]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,j,J,N,l,F,D,W,I,hmin,erz,hz.hw,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,j,J,N,F,D,W,I,hmin,ez,ezr,hz.hw,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,j,J,N,F,D,W,I,hmin,ez,ezr,hz.hw,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,j,J,N,F,S,D,W,I,hmin,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,F,um,I,x,av,uk,ur,ue,yn,ya,ay,U,rb⟩,W,J,K,O,Q,C0,N,D,_,_,E,_,B0,_,_,_,S,_,_,E0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,d⟩|⟨A,B,d⟩|⟨A,B⟩
  ·rcases hf with C|C
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[W,K,D,E,E0,O,N,J,F,I,x,hmin,hg,B,C]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[W,K,D,Q,E,S,O,N,J,F,I,hmin,hg,A,B,C]
  ·rcases hf with C|C
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[W,K,D,Q,E,O,N,J,F,I,hmin,hg,A,B,C]
   ·rcases h.far1 hg more A with A0|A0
    ·obtain f|f:=ubV hwke (by decide) 85
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[D,Q,E,S,B0,N,hmin,hg,A,C,f]
     ·obtain j|j:=h.byH74 8
      ·rcases h.bucket hg with R|⟨R,V⟩|⟨R,V⟩|⟨R,V⟩
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[W,K,Q,E,O,N,J,F,I,ie,A,B,f,j,R]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,hmin,A,B,C,R,V]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,hmin,A,B,C,R,V]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,hmin,A,B,C,R,V]
      ·obtain R|R:=ubV hwke (by decide) 96
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[D,Q,E,S,B0,N,hg,A,C,j,R]
       ·obtain l|l:=h.byH74 9
        ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,A,B,C,R,l]
        ·obtain m|m:=ubV hwke (by decide) 107
         ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[D,Q,E,S,B0,N,hg,A,C,l,m]
         ·obtain n|n:=h.byH74 10
          ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,A,B,C,m,n]
          ·obtain o|o:=step53 k 78
           ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[W,K,D,Q,E,S,N,J,F,I,hg,A,B,C,n,o]
           ·obtain s|s:=h.byH74 11
            ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,D,E,O,N,J,F,I,av,U,hg,A,B,C,o,s]
            ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[W,K,D,Q,E,S,O,N,J,F,I,hg,A,B,C,s]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,hmin,A,B,C,A0]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,D,E,O,J,F,I,U,hmin,ef,gr,her,hw,A,d]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,D,C0,O,J,F,I,x,U,hmin,gr,her,hw,A,d]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,D,C0,O,J,F,I,x,U,hmin,gr,her,hw,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨f,E,um,F,uv,av,n,ur,ue,yn,ya,ay,j,rb⟩,J,C,_,D,O,_,I,K,_,_,Q,B0,_,_,m,_,d,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=m;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,R⟩|⟨B,R,S,U⟩|⟨B,R,S,U⟩|⟨B,R,S⟩
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,K,O,d,D,I,C,E,F,hmin,hg,ie,hk,lmu,B,R,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hg,hk,lmu,B,R,A]
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,K,O,Q,d,D,I,C,E,F,hmin,hg,hk,B,R,U,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hg,hk,B,R,U,A]
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,K,O,Q,d,D,I,C,E,F,hmin,hg,hk,lmu,B,U,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hg,hk,lmu,B,U,A]
   ·obtain A|A:=step53 w 1
    ·rcases h.vCases with V|⟨V,o,s,x,A0,l⟩
     ·obtain W|W:=step53 e 0
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,m,D,C,E,F,n,hmin,ie,hs,N,B,S,V,W]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,D,I,C,f,E,F,hmin,hk,N,B,S,A,V,W]
     ·have vr:=hv V
      linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,K,Q,D,I,C,B0,hmin,hs,N,B,S,V,l,vr]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hk,N,B,S,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,O,Q,d,D,I,C,E,F,j,hmin,hk,hL,lmu,N,y,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,O,Q,D,I,C,f,E,F,j,hmin,hk,lmu,N,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,O,um,E,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,d,D,K,I,F,_,U,N,_,J0,C,j,E0,_,_,_,l,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,S⟩|⟨A,S⟩|⟨A,S⟩
  ·specialize one A
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,Q,V,C0⟩|⟨J,Q,V⟩|⟨J,Q,V⟩|⟨J,Q⟩|⟨J,Q,V,C0⟩|⟨J,Q,V⟩|⟨J,Q,V,_⟩|⟨J,Q⟩
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[F,C,l,E0,U,hmin,hg,hw,high.eq,J]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[F,C,l,E0,U,hmin,hg,hw,high.eq,J]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[d,F,C,U,D,O,E,hmin,hg,ie,la,hw,high.eq,J,Q,V]
   ·obtain B|B:=ubV hgre (by decide) (-44)
    ·obtain R|R:=h.byH74 8
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[d,K,F,C,I,U,D,O,E,ie,high.eq,A,J,Q,B,R]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[d,K,N,F,C,I,U,D,O,E,hg,la,high.eq,J,Q,R]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[d,K,N,F,C,I,D,O,E,hmin,hg,la,high.eq,J,Q,B]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[d,N,F,C,I,U,D,O,E,hmin,hg,la,high.eq,J,Q,C0]
   ·obtain B|B:=ubV hrp (by decide) (-20)
    ·obtain R|R:=h.byH74 8
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[d,K,N,F,C,D,O,E,yn,ya,la,high.eq,A,J,V,B,R]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[d,K,N,F,C,I,U,D,O,E,hg,la,high.eq,J,V,R]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[d,K,F,C,I,U,D,O,E,hmin,hg,ie,J,V,B]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[d,N,F,C,I,D,O,E,hmin,lm,high.eq,high.w2,A,J,Q,V]
   ·rcases se A J with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[d,K,N,F,C,I,D,O,E,hmin,lm,high.eq,high.w2,A,J,y7]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[d,K,N,F,C,I,D,O,E,hmin,lm,high.eq,high.w2,A,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 A with B|⟨B,m⟩|B
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,N,F,C,I,U,D,O,E,hmin,la,high.eq,A,S,y,B]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,F,C,I,U,D,O,E,hmin,la,high.eq,A,S,y,B,m]
   ·rcases h.ubv high with ⟨R,W⟩|⟨R,W,f,n⟩|⟨R,W,f,n⟩|⟨R,W,f,n,D0⟩|⟨R,W,f,n,D0⟩
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,N,F,C,I,D,av,hmin,lm,high.eq,high.w2,A,S,y,B,R]
    ·obtain o|o:=ubV hkpe (by decide) 45
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J0,l,hmin,high.eq,A,B,W,o]
     ·obtain s|s:=h.byH74 8
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,N,C,I,D,j,E,high.eq,high.w2,A,S,y,B,f,o,s]
      ·obtain x|x:=ubV hrp (by decide) (-49)
       ·obtain A0|A0:=h.byH74 9
        ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,F,C,l,lm,A,x,A0]
        ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,N,C,l,I,D,j,E,high.eq,high.w2,A,S,y,B,W,A0]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,I,D,j,E,ie,high.eq,high.w2,A,S,y,B,W,f,s,x]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,N,C,I,D,j,E,hmin,lm,high.eq,high.w2,A,S,y,B,W]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,F,C,I,D,j,E,hmin,ie,lm,high.eq,A,S,y,B,W]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,F,C,I,D,j,E,hmin,ie,lm,high.eq,A,S,y,B,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 A with B|⟨B,m,I0⟩|B
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,N,F,C,I,U,D,O,E,cm,hmin,la,high.eq,A,y,B]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,F,C,I,U,D,O,E,cm,hmin,la,high.eq,A,y,B,m]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,N,F,C,I,D,O,E,cm,hmin,lm,high.eq,high.w2,A,y,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,N,F,C,I,D,O,E,hmin,lm,la,high.eq,high.w2,A,S,y]
theorem uAYx {P:ℤ} (hp0:128<=P):Rules53 .g P ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨V,C,W,D,d,f,j,l,m,n,o,s,x,rb⟩,E,F,K,I,R,J,S,_,_,N,_,_,_,_,U,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,Q,O⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,J,R,I,F,C,D,ezr,erz,kz,A,B,O]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,N,J,U,I,F,C,D,hmin,ezr,erz,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,N,J,I,F,C,D,hmin,ezr,erz,hz.hw,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,N,J,I,F,C,D,hmin,ezr,erz,hz.hw,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,J,I,S,F,C,D,hmin,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨f,D,j,E,N,U,l,m,n,o,s,x,R,rb⟩,S,F,K,I,_,J,Q,_,_,W,_,_,_,_,_,_,_,_,_,d⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩
  ·rcases hf with A|A
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[S,K,J,d,I,Q,F,D,E,N,hmin,hg,ie,C,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[S,K,W,J,I,Q,F,D,E,U,hmin,hg,ie,B,C,A]
  ·rcases hf with A|A
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[S,K,J,I,Q,F,D,E,N,hmin,hg,ie,B,C,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[S,K,W,J,I,Q,F,D,E,U,hmin,hg,ie,B,C,A]
  ·rcases id hp with A|⟨A,V⟩|A
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[hmin,B,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,I,Q,F,D,E,N,R,hmin,ie,gr,her,B,O,V]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,J,I,F,D,E,N,R,hmin,ie,gr,her,hw,O,A]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,J,I,F,D,E,N,R,hmin,ie,gr,her,hw,B,O]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,J,I,F,D,E,N,R,hmin,ie,gr,her,hw,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨j,C,l,D,R,S,m,n,o,s,x,ay,W,rb⟩,N,E,_,F,_,I,J,_,_,V,_,_,_,_,d,_,f,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=d;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,K⟩|⟨B,K,U,Q⟩|⟨B,K,U,Q⟩|⟨B,K,U⟩
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,V,I,F,J,E,C,D,S,hmin,hg,ie,hs,hL,B,K,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,I,F,J,E,C,D,R,hmin,hg,ie,hk,hL,B,K,A]
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,V,I,F,J,E,C,D,S,hmin,hg,ie,hs,B,K,Q,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,I,F,J,E,C,D,R,hmin,hg,ie,hk,B,K,Q,A]
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,V,I,F,J,E,C,D,S,hmin,hg,ie,hs,lmu,B,Q,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,I,F,J,E,C,D,R,hmin,hg,ie,hk,lmu,B,Q,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,V,I,d,F,J,E,C,D,hmin,hs,rv,O,B,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[I,f,F,J,E,C,D,S,W,hmin,ie,hs,hL,lmu,O,y,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[I,F,J,E,C,D,R,W,hmin,ie,hs,rv,lmu,O,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,U,um,J,uv,j,uk,ur,ue,yn,ya,ay,cm,rb⟩,O,E,R,F,F0,C,V,G0,_,f,H0,W,I0,_,_,_,C0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,l⟩|⟨A,l⟩|⟨A,l⟩
  ·specialize one A
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,N,S,E0⟩|⟨B,N,S⟩|⟨B,N,S⟩|⟨B,N⟩|⟨B,N,S,E0⟩|⟨B,N,S⟩|⟨B,N,S,_⟩|⟨B,N⟩
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[F0,H0,C0,I0,V,hmin,hg,hw,high.eq,B]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[F0,H0,C0,I0,V,hmin,hg,hw,high.eq,B]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,F0,V,E,U,J,j,hmin,hg,ie,la,hw,high.eq,B,N,S]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,R,f,C,F,V,E,U,J,j,hmin,hg,ie,high.eq,B,N]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,f,C,F,V,E,U,J,j,hmin,hg,ie,high.eq,B,N,E0]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,R,f,C,F,V,E,U,J,j,hmin,hg,ie,high.eq,B,S]
   ·rcases h.ubv high with ⟨D,I⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m,B0⟩|⟨D,I,Q,m,B0⟩
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,C,F,E,uv,hmin,ie,lm,high.eq,high.w2,high.w5,A,B,N,S,D]
    ·rcases h.vCases with K|⟨K,d,o,s,x,n⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,f,C,F,E,W,J,hmin,high.eq,high.w2,A,B,N,S,I,K]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,C,F,E,W,hmin,ie,high.eq,high.w2,A,B,N,S,K,d,n]
    ·rcases h.vCases with K|⟨K,d,o,s,x,n⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,C,C0,F,E,W,J,hmin,lm,high.eq,A,B,N,S,I,K]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[G0,C,high.w2,Q,K,d]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,N,S,I,Q]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,N,S,I,Q]
   ·rcases se A B with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨D,I⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m,B0⟩|⟨D,I,Q,m,B0⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,R,C,F,E,uv,hmin,ie,lm,high.eq,high.w2,high.w5,A,B,y7,D]
     ·rcases h.vCases with K|⟨K,d,o,s,x,n⟩
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,R,f,C,F,E,W,J,hmin,high.eq,high.w2,A,B,y7,I,K]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,R,C,F,E,W,hmin,ie,high.eq,high.w2,A,B,y7,K,d,n]
     ·rcases h.vCases with K|⟨K,d,o,s,x,n⟩
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,R,C,C0,F,E,W,J,hmin,lm,high.eq,A,B,y7,I,K]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[G0,C,high.w2,Q,K,d]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,R,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,y7,I,Q]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,R,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,y7,I,Q]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,R,C,F,E,U,J,uv,hmin,ie,high.w2,high.w5,A,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 A with D|⟨D,I⟩|D
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,f,C,F,V,E,U,J,j,hmin,ie,high.eq,A,l,y,D]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[f,C,F,V,E,U,J,j,hmin,ie,high.eq,A,l,y,D,I]
   ·rcases h.vCases with K|⟨K,d,o,s,x,n⟩
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,f,C,F,E,U,J,hmin,lm,high.eq,high.w2,A,l,y,D,K]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,C,F,E,W,hmin,ie,high.eq,high.w2,A,l,y,D,K,d,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 A with D|⟨D,I,Q⟩|D
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,f,C,F,V,E,U,J,j,cm,hmin,ie,high.eq,A,y,D]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[C,F,V,E,U,J,j,cm,hmin,ie,lm,high.w2,A,y,D,I]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,C,F,E,U,J,uv,cm,hmin,ie,high.w2,high.w5,A,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,f,C,F,V,E,U,J,j,hmin,ie,high.eq,high.w2,A,l,y]
theorem uDBG:Rules53 .g 128 ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,C,W,D,Q,d,f,j,l,m,n,o,s,x⟩,E,F,K,I,_,J,S,_,_,N,_,_,_,_,O,_,_,_,U,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,R,P⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,N,J,U,I,S,F,C,D,ezr,A,B,P]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,N,J,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,N,J,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,N,J,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,J,I,F,C,D,Q,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨n,D,o,E,U,s,x,ur,ue,yn,ya,ay,O,rb⟩,j,F,K,I,l,J,N,_,_,R,_,_,_,_,_,_,S,_,_,m⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,V⟩|⟨A,C,V⟩|⟨A,C⟩
  ·rcases hf with B|B
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,J,m,I,N,F,D,E,U,O,hg,ie,C,B]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,R,J,S,I,N,F,D,E,O,hg,ie,A,C,B]
  ·rcases hf with B|B
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,J,I,N,F,D,E,U,O,hg,ie,A,C,B]
   ·rcases h.far1 hg more A with d|d
    ·obtain W|W:=h.byR74 70
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,J,l,S,I,N,F,D,E,O,hg,A,C,B,W]
     ·rcases h.bucket hg with P|⟨P,Q⟩|⟨P,Q⟩|⟨P,Q⟩
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[j,K,R,J,I,N,F,D,E,ie,A,C,W,P]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,R,J,S,I,N,F,D,E,ie,A,C,B,P,Q]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,R,J,S,I,N,F,D,E,ie,A,C,B,P,Q]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,R,J,S,I,N,F,D,E,ie,A,C,B,P,Q]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,R,J,S,I,N,F,D,E,O,ie,A,C,B,d]
  ·rcases id hp with B|⟨B,f⟩|B
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[A,B]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,I,N,F,D,E,O,hg,ie,gr,her,A,V,f]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,J,I,F,D,E,U,O,ie,gr,her,hw,V,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,J,I,F,D,E,U,O,ie,gr,her,hw,A,V]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[K,J,I,F,D,E,U,O,ie,gr,her,hw,A,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,D,l,E,U,m,n,o,d,s,x,ay,V,rb⟩,N,F,_,I,_,J,K,_,_,Q,_,_,_,_,W,_,S,_,f,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=W;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,R,P⟩|⟨B,C,R,P⟩|⟨B,C,R⟩
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,Q,J,S,I,K,F,D,E,hg,ie,hk,hL,B,C,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,J,I,K,F,D,E,U,hg,ie,hk,hL,B,C,A]
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,Q,J,S,I,K,F,D,E,hg,ie,hk,B,C,P,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,J,I,K,F,D,E,U,hg,ie,hk,B,C,P,A]
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,Q,J,S,I,K,F,D,E,hg,ie,hk,B,C,P,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,J,I,K,F,D,E,U,hg,ie,hk,B,C,P,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,Q,J,W,I,K,F,D,E,hk,rv,O,B,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[Q,J,S,I,K,F,D,E,V,ie,hk,hL,lmu,O,y,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[J,f,I,K,F,D,E,d,V,ie,hs,lmu,O,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,d,um,I,uv,l,uk,ur,ue,yn,ya,ay,cm,rb⟩,N,C,R,F,V,O,f,D0,_,j,L0,W,J0,_,_,_,C0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,P,S,K0⟩|⟨B,P,S⟩|⟨B,P,S⟩|⟨B,P⟩|⟨B,P,S,K0⟩|⟨B,P,S⟩|⟨B,P,S,_⟩|⟨B,P⟩
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[V,L0,C0,J0,f,hg,hw,high.eq,B]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[V,L0,C0,J0,f,hg,hw,high.eq,B]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,V,f,C,d,I,l,hg,ie,la,hw,high.eq,B,P,S]
   ·obtain D|D:=h.byR74 57
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,V,f,C,d,I,l,hg,ie,la,high.eq,B,P,D]
    ·rcases h.ueM high with ⟨A,U⟩|A|⟨A,U,o,s⟩|⟨A,U,o,s⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,j,O,F,f,C,l,ie,high.eq,E,B,P,D,A]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,j,O,F,C,d,I,ie,high.eq,E,B,P,D,A]
     ·obtain J|J:=byA74 a 0
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[ay,U,J]
      ·obtain Q|Q:=step53 r 116
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[V,J0,f,hg,ie,high.eq,B,D,U,Q]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,O,F,f,C,W,I,ie,high.eq,E,B,P,U,Q]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[D0,V,L0,J0,f,hg,hw,high.eq,B,o]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,j,O,F,f,C,d,I,l,hg,ie,high.eq,B,P,K0]
   ·obtain D|D:=step53 r 89
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,D0,V,f,C,d,I,l,hg,ie,high.eq,B,S,D]
    ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
     ·obtain J|J:=step53 a 0
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,j,O,F,C,d,I,high.eq,E,B,S,D,A,J]
      ·obtain Q|Q:=step53 k 83
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,V,F,f,C,d,I,ie,E,B,S,D,Q]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,j,O,F,C,d,I,high.eq,E,B,S,A,J,Q]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,O,F,f,C,W,hg,ie,high.eq,B,S,A,U,x]
   ·rcases h.ubv high with ⟨D,K⟩|⟨D,K,m,A0⟩|⟨D,K,m,A0⟩|⟨D,K,m,A0,G0⟩|⟨D,K,m,A0,G0⟩
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,O,F,C,uv,l,ie,lm,high.eq,high.w2,E,B,P,S,D]
    ·obtain A|A:=h.byR74 42
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,D0,V,C0,F,C,W,I,hg,high.eq,high.w2,B,P,S,A]
     ·rcases h.vCases with J|⟨J,H0,N0,O0,P0,I0⟩
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,j,O,F,C,W,I,high.eq,E,B,P,S,K,A,J]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,O,F,C,W,ie,high.eq,E,B,P,S,A,J,H0,I0]
    ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,O,C0,F,C,W,I,lm,high.eq,E,B,P,S,K,A]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[D0,O,high.w2,m,A,U]
    ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
     ·obtain J|J:=byA74 a 0
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[V,ay,ie,lm,high.eq,K,J]
      ·obtain Q|Q:=step53 k 106
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,V,F,C,W,I,ya,ie,lm,high.eq,E,B,P,S,J,Q]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,j,O,F,C,W,I,hg,high.eq,B,P,S,K,A,Q]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[ie,high.w2,K,A,U]
    ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
     ·obtain J|J:=byA74 a 0
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[V,ay,ie,lm,high.eq,K,J]
      ·obtain Q|Q:=step53 k 106
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,V,F,C,W,I,ya,ie,lm,high.eq,E,B,P,S,J,Q]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,j,O,F,C,W,I,hg,high.eq,B,P,S,K,A,Q]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[ie,high.w2,K,A,U]
   ·rcases se E B with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,K⟩|⟨D,K,m,A0⟩|⟨D,K,m,A0⟩|⟨D,K,m,A0,G0⟩|⟨D,K,m,A0,G0⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,O,F,C,uv,l,ie,lm,high.eq,high.w2,E,B,y7,D]
     ·obtain A|A:=h.byR74 42
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,D0,V,C0,F,C,W,I,hg,high.eq,high.w2,B,y7,A]
      ·rcases h.vCases with J|⟨J,H0,N0,O0,P0,I0⟩
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,j,O,F,C,W,I,high.eq,E,B,y7,K,A,J]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,O,F,C,W,ie,high.eq,E,B,y7,A,J,H0,I0]
     ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,O,C0,F,C,W,I,lm,high.eq,E,B,y7,K,A]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[D0,O,high.w2,m,A,U]
     ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
      ·obtain J|J:=byA74 a 0
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[V,ay,ie,lm,high.eq,K,J]
       ·obtain Q|Q:=step53 k 138
        ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,V,F,C,W,I,ya,ie,lm,high.eq,E,B,y7,J,Q]
        ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,j,O,F,C,W,I,hg,high.eq,eq7,y7,K,A,Q]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[ie,high.w2,K,A,U]
     ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
      ·obtain J|J:=byA74 a 0
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[V,ay,ie,lm,high.eq,K,J]
       ·obtain Q|Q:=step53 k 138
        ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,V,F,C,W,I,ya,ie,lm,high.eq,E,B,y7,J,Q]
        ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,j,O,F,C,W,I,hg,high.eq,eq7,y7,K,A,Q]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[ie,high.w2,K,A,U]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,R,O,F,C,d,I,l,ie,lm,high.eq,high.w2,E,P,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 E with D|⟨D,K⟩|D
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,j,O,F,f,C,d,I,l,ie,high.eq,E,n,y,D]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[j,O,F,f,C,d,I,l,ie,high.eq,E,n,y,D,K]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,O,F,C,d,I,l,ie,lm,high.eq,high.w2,E,n,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 E with D|⟨D,K,m⟩|D
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,j,O,F,f,C,d,I,l,ie,high.eq,E,n,y,D]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[j,O,F,f,C,d,I,l,ie,lm,E,n,y,D,K]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,O,F,C,d,I,l,ie,lm,high.eq,high.w2,E,n,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,j,O,C0,F,C,d,I,ie,lm,la,high.w2,E,n,y]
theorem uDBH:Rules53 .g 256 ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨S,C,U,D,V,W,d,f,j,l,m,n,o,s⟩,E,F,K,I,N,J,Q,_,_,_,_,_,_,_,O,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,R,P⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,J,N,I,Q,F,C,D,ezr,erz,A,B,P]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,J,N,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,J,N,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,J,N,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[E,K,J,I,Q,F,C,D,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,D,d,E,F,S,f,j,l,m,n,o,I,s⟩,_,J,P,K,_,N,R,O,_,_,_,_,_,_,_,_,_,_,_,V⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,Q⟩|⟨B,C,Q⟩|⟨B,C⟩
  ·rcases hf with A|A
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,O,N,V,K,R,J,D,E,F,I,hg,C,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,O,N,K,R,J,D,E,F,S,I,hg,B,C,A]
  ·rcases hf with A|A
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,O,N,K,R,J,D,E,F,I,hg,B,C,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,O,N,K,R,J,D,E,F,S,I,hg,B,C,A]
  ·rcases id hp with A|⟨A,U⟩|A
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[B,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[O,N,K,R,J,D,E,F,I,gr,her,B,Q,U]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,O,N,K,J,D,E,F,I,gr,her,hw,Q,A]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,O,N,K,J,D,E,F,I,gr,her,hw,B,Q]
  ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,O,N,K,J,D,E,F,I,gr,her,hw,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,I,um,J,O,U,uk,ur,j,yn,ya,ay,W,rb⟩,P,D,_,E,_,F,K,N,_,_,_,s,_,_,f,_,_,_,x,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=f;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,S,R⟩|⟨B,C,S,R⟩|⟨B,C,S⟩
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,N,F,E,K,D,I,J,O,U,hg,hk,hL,B,C,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,N,F,E,K,D,I,J,O,hg,hk,hL,B,C,A]
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,N,F,E,K,D,I,J,O,U,hg,hk,B,C,R,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,N,F,E,K,D,I,J,O,hg,hk,B,C,R,A]
   ·rcases nu with A|A
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,N,F,E,K,D,I,J,O,U,hg,hk,B,C,R,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,N,F,E,K,D,I,J,O,hg,hk,B,C,R,A]
   ·rcases h.vCases with A|⟨A,l,m,n,o,d⟩
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,F,f,x,E,D,I,J,j,hk,Q,B,S,A]
    ·have vr:=hv A
     obtain V|V:=h.byR74 0
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,vr,V]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[P,F,E,K,D,s,ie,hk,Q,B,S,A,d,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,F,E,K,D,I,J,O,U,W,hk,hL,lmu,Q,y,A]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,F,E,K,D,I,J,O,W,hs,rv,lmu,Q,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,l,um,O,n,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,R,E,Q,I,G0,K,s,N,_,D0,B0,V,J0,_,_,_,x,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,d⟩|⟨B,d⟩|⟨B,d⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,S,W,H0⟩|⟨F,S,W⟩|⟨F,S,W⟩|⟨F,S⟩|⟨F,S,W,H0⟩|⟨F,S,W⟩|⟨F,S,W,_⟩|⟨F,S⟩
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[G0,B0,x,J0,s,hg,hw,high.eq,F]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[G0,B0,x,J0,s,hg,hw,high.eq,F]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,G0,B0,s,E,l,O,hg,ie,la,hw,high.eq,F,S,W]
   ·obtain C|C:=h.byR74 115
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,N,K,I,E,l,O,av,hg,la,high.eq,F,S,C]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,K,I,s,E,l,O,n,ie,B,F,S,C]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,N,K,I,s,E,l,O,n,av,hg,high.eq,F,S,H0]
   ·obtain C|C:=step53 r 180
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·obtain D|D:=h.byR74 89
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,N,G0,x,J0,E,l,O,hg,la,high.eq,F,W,D]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,D0,K,I,s,E,l,O,B,F,W,A,D]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[hg,high.eq,F,C,J,f]
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,N,K,I,s,E,l,O,B,F,W,C,A]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,N,K,I,E,V,high.eq,B,F,W,C,A,J,j]
   ·rcases h.ubv high with ⟨C,P⟩|⟨C,P,o,A0⟩|⟨C,P,o,A0⟩|⟨C,P,o,A0,E0⟩|⟨C,P,o,A0,E0⟩
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,N,K,B0,I,E,n,high.w2,high.w5,B,F,S,W,C]
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·obtain D|D:=step53 k 213
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,x,I,E,V,O,lm,high.eq,high.w2,B,F,S,W,A,D]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,N,K,x,I,E,V,O,high.eq,B,F,S,W,A,D]
     ·obtain D|D:=h.byR74 85
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,B0,hg,high.eq,high.w2,A,J,D]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,K,I,E,V,ie,high.eq,B,F,S,W,A,J,j,D]
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·obtain D|D:=step53 k 213
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,lm,high.eq,B,F,P,A,D]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,N,K,x,I,E,V,O,high.eq,B,F,S,W,A,D]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,K,high.w2,o,A,J]
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,D0,I,E,V,O,ie,lm,high.eq,B,F,S,W,P,A]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[ie,high.w2,P,A,J]
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,D0,I,E,V,O,ie,lm,high.eq,B,F,S,W,P,A]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[ie,high.w2,P,A,J]
   ·rcases se B F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨C,P⟩|⟨C,P,o,A0⟩|⟨C,P,o,A0⟩|⟨C,P,o,A0,E0⟩|⟨C,P,o,A0,E0⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,N,K,B0,I,E,n,high.w2,high.w5,B,F,y7,C]
     ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
      ·obtain D|D:=step53 k 277
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,x,I,E,V,O,lm,high.eq,high.w2,B,F,y7,A,D]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,N,K,x,I,E,V,O,high.eq,B,eq7,y7,A,D]
      ·obtain D|D:=h.byR74 85
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,B0,hg,high.eq,high.w2,A,J,D]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,K,I,E,V,ie,high.eq,B,F,y7,A,J,j,D]
     ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
      ·obtain D|D:=step53 k 277
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,lm,high.eq,B,F,P,A,D]
       ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,N,K,x,I,E,V,O,high.eq,B,eq7,y7,A,D]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,K,high.w2,o,A,J]
     ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,D0,I,E,V,O,ie,lm,high.eq,B,F,y7,P,A]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[ie,high.w2,P,A,J]
     ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,D0,I,E,V,O,ie,lm,high.eq,B,F,y7,P,A]
      ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[ie,high.w2,P,A,J]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[R,Q,N,K,I,E,l,O,n,high.w2,high.w5,B,S,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 B with C|⟨C,P⟩|C
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[Q,N,K,I,s,E,l,O,n,av,high.eq,B,d,y,C]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,K,I,s,E,l,O,n,av,high.eq,B,d,y,C,P]
   ·rcases h.ubv high with ⟨A,J⟩|⟨A,J,U,f⟩|⟨A,J,U,f⟩|⟨A,J,U,f,m⟩|⟨A,J,U,f,m⟩
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[Q,N,K,B0,I,E,n,high.w2,high.w5,B,d,y,C,A]
    ·rcases h.vCases with D|⟨D,F0,K0,L0,M0,I0⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[Q,K,I,E,V,O,yn,ya,lm,high.eq,B,d,y,C,U,D]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[Q,N,K,I,E,V,high.eq,high.w2,B,d,y,C,D,F0,I0]
    ·rcases h.vCases with D|⟨D,F0,K0,L0,M0,I0⟩
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[Q,N,K,x,I,E,V,O,lm,high.eq,B,d,y,C,D]
     ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,K,high.w2,U,D,F0]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[Q,K,I,E,V,O,ie,lm,high.eq,B,d,y,C,J,U]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[Q,K,I,E,V,O,ie,lm,high.eq,B,d,y,C,J,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with C|⟨C,P,o⟩|C
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[Q,N,K,I,s,E,l,O,n,av,high.eq,B,d,y,C]
   ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,K,I,E,l,O,lm,la,high.eq,B,d,y,C,P,A]
    ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[N,K,I,E,V,high.eq,high.w2,B,d,y,C,P,A,J,j]
   ·linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[Q,N,K,I,E,l,O,n,high.w2,high.w5,B,d,y,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger»:=by first | (clear * -;grind only;done) | ring1) only[Q,N,K,I,s,E,l,O,n,av,high.eq,high.w2,B,d,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsScoreGUpper70
end
