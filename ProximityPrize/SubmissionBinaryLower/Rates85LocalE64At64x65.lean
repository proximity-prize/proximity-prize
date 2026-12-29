import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f12 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → r0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → t0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → j1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f4 → p1
private def qA8:Int:=2346015690
private def qB3:Int:=10732406830
private def qB4:Int:=1173007845
private def qB5:Int:=5366203415
private def qB6:Int:=205723773
private def qG7:Int:=213138988
private def qH0:Int:=1234342638
private def qH1:Int:=1278833928
private def qH5:Int:=426277976
private def qI4:Int:=7038047070
private def qI9:Int:=411447546
private def qJ0:Int:=917137024
private def qJ6:Int:=2751411072
private def qJ7:Int:=6332539600
private def qL5:Int:=458568512
private def qM1:Int:=3024158158
private def qM2:Int:=1028618865
private def qN3:Int:=12665079200
private def qP0:Int:=617171319
private def qP1:Int:=4655734115
private def qQ4:Int:=32290536
private def qQ5:Int:=26831017075
private def qT6:Int:=3519023535
private def qT7:Int:=3958169247
private def qT8:Int:=5865039225
private def qT9:Int:=1392582201
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofE6463x524tr3
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xxb,X0,X5,X6,Xe,Xa,X2,Xl,X2e,Xb,X1ez,X1me,X8n],[2,qA8,16586783626,5857095359,4875311471,qI9,qL5,9750616942,12757901835,qQ4,11584896990,5792448495,5792453695]⟩,⟨[Xxb,X0,Xc,X6,Xa,X2,Xl,Xf,X2e,Xb,X1ez,X1me,Xn0],[3,qT6,1960849213,16098610245,qP0,687852768,6332533600,6332542600,5491342946,48435804,qJ6,1375705536,6917678477]⟩,⟨[Xxb,X0,X5,X6,Xa,X2,Xl,Xf,X2e,Xb,X1ez,X1me,Xn0],[2,qA8,1960849213,qB3,qI9,qL5,4875305471,4875311471,3007278893,qQ4,1834274048,qJ0,qT7]⟩,⟨[Xxb,X0,X5,X6,Xa,X2,Xl,Xf,X2e,Xb,X1ez,X399,Xn0],[10,11730078450,3269644769,53662034150,1598669218,2292842560,28618286091,18988377339,25010259601,161452680,18342740480,229284256,29764711371]⟩,⟨[Xxb,X0,Xd,X6,Xe,X2,Xl,X2e,Xb,X1ez,X1me,X2ht,X4g3],[6,qI4,3779869901,30184877123,2012343367,1375705536,26165994231,115960644085,96871608,144978303317,70377431305,qP0,38978551623]⟩,⟨[Xxb,X0,X5,X6,Xe,Xa,X2,Xl,X2e,Xb,X1ez,X2ht,X4g4],[63,73899494235,407792998098,211723060615,126347754530,10643614141,14444908128,301351974778,265751451370,1017151884,147128292133,1158491779,66033867603]⟩,⟨[Xxb,X0,X9,X5,Xd,X6,X1y1,X17,X2,X8l,Xf,X1y2,X2j1],[54,63342423630,98709509196,1080306574540,720246821368,289774984410,10967720844,4570946904,10378602168,47120966,351008445786,10967720844,82413022123]⟩,⟨[Xcd,X0,X9,Xg,X6k,X6,Xe,Xa,X8,X30,X2w,Xh,X16],[12,14076094140,372490112348,10302193645,804710633,57648369040,6746071940,2468685276,2557667856,qJ6,2400,49006187440,27934404690]⟩,⟨[Xcd,X0,X5,X7,Xe,Xa,X2w,Xh,Xo,X52,Xl2,X2j2,X3c5],[3,qT6,248340048403,24392287819,40490898064,qP0,600,105374074947,96871608,639416964,5224090005,41866603600,66355869515]⟩,⟨[Xcd,X0,X9,X1,X6,Xa,X2w,Xh,Xo,X52,Xl2,X2j2,X3c6],[1,qB4,28792152049,6332542600,qB5,qB6,200,qJ7,qQ4,qG7,1741363335,qL5,4875308871]⟩,⟨[Xcd,X0,X9,X1,X6,Xh,X2u,X2p,Xo,X1iy,X3c7,Xs9,X277],[5,qT8,150009076561,16541922210,qQ5,31662698000,qM1,12096631632,161452680,1065694940,qM2,6962911005,5317000718]⟩,⟨[Xcd,X0,X9,X1,X6,X2w,Xh,Xo,X16u,X1iy,Xs9,X278,X3c8],[1,qB4,32274878719,6332542600,qB5,200,qJ7,qQ4,3482726670,qG7,qT9,qB6,qM1]⟩,⟨[Xcd,X0,X9,X1,X6,Xh,X2u,X2p,Xo,X1iy,Xs9,X278,X3c9],[2,qA8,61067030768,3958268525,qB3,qN3,1741363335,6965452940,64581072,qH5,2785164402,qI9,2658500359]⟩,⟨[Xcd,X0,X9,X5,X6,Xe,Xa,X8,X2w,Xh,Xo,Xl2,X4g5],[6,qI4,204666098248,15005628708,23363739772,8833480718,qH0,qH1,1200,17666943436,qJ6,qP1,11584891790]⟩,⟨[Xcd,X0,X1,X8,X2w,Xo,Xi,X3ca,X1wu,X4g6,X2m,X2j3,X4g7],[1,qB4,5366206415,qG7,200,qL5,qJ7,35124691649,qT9,38607418319,qB5,qM1,qB6]⟩,⟨[Xcd,X0,X1,X8,X2u,X2p,Xo,Xi,X1mo,X3cb,X32,X2m,X1v2],[5,qT8,11710241285,1065694940,qM1,12096631632,2292842560,31662698000,6962911005,qM2,186988775279,qQ5,5317000718]⟩]
private theorem K3:FQ.allOk 12 C9=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgz:EvenRules53 512 ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.pay.pos
  have x:=h.q.hv.1
  have u3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with l|l|l;rcases h.ucJ with ⟨m,t⟩|⟨m,t⟩|⟨m,t,o,u1⟩|⟨m,t,o,u1⟩|⟨m,t,o,u1⟩|⟨m,t,o,u1⟩|⟨m,t,o,u1⟩;obtain j|j:=h.byT74 0;linarith only[ζ,n,h.q.he.2,x,h.bi,h.so,s,ez,ezr,l,m,j];obtain d|d:=step53 r 0;obtain y|y:=step53 k (-1);linarith only[ζ,n,h.q.he.1,x,h.q.hr,h.so,s,ez,ezr,l,j,y];linarith only[ζ,n,h.q.hi,h.bi,s,re,un,ezr,l,j,d,y];rcases h.uCases with y|⟨y,u4,u5,u6,u7⟩;obtain u0|u0:=step53 e 0;obtain u2|u2:=h.byR74 0;linarith only[d,u0,u2];linarith only[ζ,n,x,u3,h.bi,h.so,s,l,j,y,u0,u2];linarith only[ζ,n,x,h.bi,s,ez,erz,l,j,d,y,u0];linarith only[ζ,n,h.bi,s,uv,uk,ez,ezr,erz,l,j,y];obtain j|j:=step53 r 0;obtain d|d:=step53 k (-1);linarith only[ζ,n,h.q.he.1,x,h.q.hr,h.so,s,ut,ez,l,m,d];linarith only[ζ,n,h.q.hi,h.bi,s,h.pay.pole.1,re,un,ezr,l,j,d];obtain d|d:=ubS (ubj a) (by decide) 0;linarith only[ζ,n,x,h.bi,s,ut,ay,ez,erz,l,m,t,j,d];obtain y|y:=step53 e 0;obtain u0|u0:=h.byR74 0;linarith only[j,y,u0];linarith only[ζ,n,x,u3,h.bi,h.so,s,ut,l,m,y,u0];linarith only[ζ,n,x,h.bi,s,ut,ez,erz,l,m,j,y];obtain j|j:=step53 k 0;linarith only[ζ,n,x,h.bi,h.so,s,ut,ez,l,m,t,o,j];linarith only[ζ,n,h.q.he.2,h.bi,s,ut,ez,erz,l,m,t,o,j];obtain j|j:=step53 k 0;linarith only[ζ,n,x,h.bi,h.so,s,ut,ez,l,m,t,o,j];linarith only[ζ,n,x,h.bi,s,ut,ez,erz,l,m,t,o,j];obtain j|j:=step53 k 0;linarith only[ζ,n,x,h.bi,h.so,s,ut,ez,l,m,t,o,j];linarith only[ζ,n,x,h.bi,s,ut,ez,erz,l,m,t,o,j];obtain j|j:=step53 k 0;linarith only[ζ,n,x,h.bi,h.so,s,ut,ez,l,m,t,o,j];linarith only[ζ,n,x,h.bi,s,ut,ez,erz,l,m,t,u1,j];obtain j|j:=step53 a 2;linarith only[ζ,n,u3,h.bi,h.so,ut,ez,l,m,t,o,u1,j];linarith only[ζ,n,x,h.bi,h.so,s,ut,ez,l,m,t,u1,j];linarith only[ζ,n,h.q.he.1,x,u3,h.bi,h.pay.floor,um,ut,rb,erz,az,l];linarith only[ζ,n,h.q.he.2,h.bi,s,h.pay.pole.1,un,uk,ez,kz,kwz,l]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact LB fun ζ=>p0 K3 7 ζ h.q.hc h.q.he.1 h.q.hr h.q.hs h.bi h.so h.pay.pos h.pay.pole.1 ur hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have y:=h.q.hc
  have d:=high.w5
  have u0:=h.q.hv.1
  have u4:=h.q.he.2
  have v0:=h.q.he.1
  have v2:=h.q.hi
  have v5:=h.pay.floor
  have v6:=h.pay.pole.1
  have v7:=h.q.hv.2
  have y0:=h.q.hp
  have y5:=h.pay.pos
  have w6:=h.q.ha
  have w9:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  obtain y1|y1:=ubS y0 (by decide) 170
  ·obtain l|l:=ubV hb0 (by decide) 2;linarith only[u4,u0,v7,w6,h.b0,h.so,hg,m,y1,l];rcases h.ubv high.toHigh53 with ⟨u2,v9⟩|⟨u2,v9,y4,w7⟩|⟨u2,v9,y4,w7⟩|⟨u2,v9,y4,w7,k3⟩|⟨u2,v9,y4,w7,k3⟩;rcases h.cash67 with v4|⟨v4,y7⟩;exact r0 Y2c 0 u2 v4;linarith only[ζ,u0,w6,h.bi,v5,un,cm,hg,ie,lm,w9,y1,l,y7];linarith only[ζ,u0,w6,h.bi,ut,cm,hg,ie,m,y1,l,u2,y4,w7];linarith only[u4,w6,hg,lm,m,w9,y1,v9];linarith only[u0,v7,hg,ie,lm,m,y1,v9];linarith only[u0,v7,hg,ie,lm,m,y1,v9]
  ·rcases h.bucket hg with l|⟨l,w8⟩|⟨l,w8⟩|⟨l,w8⟩
   ·rcases h.uCases with u2|⟨u2,v9,y4,w7,k3⟩
    ·rcases h.ueM high.toHigh53 with ⟨v4,y7⟩|v4|⟨v4,y7,k0,y2⟩|⟨v4,y7,k0,y2⟩
     ·obtain v8|v8:=h.byT74 0;linarith only[u2,v4,v8];obtain t|t:=ubV hb0 (by decide) 2;obtain u7|u7:=step53 w 614;obtain j|j:=ubV hb0 (by decide) 1;linarith only[ζ,y,u0,h.b0,h.so,y5,hg,ie,la,hw,m,u2,v8,j];linarith only[ζ,y,v0,v2,w6,h.bi,y5,hg,ie,m,u2,v8,u7,j];obtain j|j:=step53 k 307;linarith only[ζ,y,u0,h.b0,h.so,y5,hg,ie,u2,v8,t,u7,j];linarith only[ζ,y,v0,v2,h.bi,y5,hg,ie,u2,v8,t,u7,j];rcases h.cash67 with u7|⟨u7,n⟩;exact r0 Y2c 0 v4 u7;obtain j|j:=ubS (ubj a) (by decide) 1;obtain u6|u6:=ubS y0 (by decide) 171;obtain u9|u9:=h.byT74 170;obtain x|x:=step53 p 658;linarith only[v0,u0,un,ie,lm,m,l,t,n,u6,u9,x];obtain o|o:=step53 k 426;linarith only[u0,ay,ie,lm,m,y1,l,t,j,o];linarith only[ζ,y,v0,v2,h.bi,un,ie,lm,m,l,n,u6,u9,o];obtain x|x:=step53 k 426;linarith only[u0,ay,ie,lm,m,y1,l,t,j,x];obtain o|o:=step53 T 685;obtain s|s:=step53 w 683;linarith only[ζ,y,v0,v2,h.bi,un,ie,m,y1,l,n,x,o,s];linarith only[ζ,y,u0,h.bi,un,ie,lm,m,l,n,u6,x,o,s];obtain s|s:=h.byT74 171;linarith only[u2,o,s];obtain u3|u3:=step53 w 683;linarith only[ζ,y,v0,u0,h.bi,v5,ie,m,y1,l,u2,x,s,u3];linarith only[ζ,y,u0,h.bi,v5,un,ie,lm,m,l,n,u6,x,u3];linarith only[ζ,y,v0,v2,h.bi,v5,un,ay,ie,m,l,t,n,j,u6];obtain u6|u6:=ubS y0 (by decide) 171;linarith only[ζ,y,u0,h.bi,v5,un,ya,hg,ie,m,d,t,n,j,u6];obtain u9|u9:=step53 T 680;obtain x|x:=step53 k 426;linarith only[u0,v7,ie,d,l,t,u6,x];obtain o|o:=ubS y0 (by decide) 172;linarith only[ζ,y,v0,v2,h.bi,un,ie,m,d,l,n,u9,x,o];linarith only[ζ,y,v0,v2,h.bi,un,ie,m,d,l,t,n,u9,o];obtain x|x:=h.byT74 170;linarith only[u2,u9,x];obtain o|o:=step53 p 644;obtain s|s:=step53 a 5;linarith only[ζ,y,u0,h.bi,v5,un,ie,m,l,t,n,u6,o,s];obtain u3|u3:=ubS (ubj a) (by decide) 2;linarith only[ay,s,u3];obtain u1|u1:=step53 r 344;linarith only[u0,hg,ie,m,d,u6,s,u1];linarith only[ζ,y,u0,h.bi,v5,ie,m,d,l,u2,t,x,o,u1];obtain s|s:=step53 k 426;linarith only[u0,v7,ie,d,l,t,u6,s];obtain u3|u3:=step53 p 646;obtain u1|u1:=ubS (ubj a) (by decide) 2;linarith only[ζ,y,u0,h.bi,v5,un,ay,ie,m,l,t,n,u6,u3,u1];obtain u5|u5:=step53 r 344;linarith only[u0,ya,hg,ie,m,d,u6,u1,u5];linarith only[ζ,y,v0,v2,h.bi,ie,d,l,u2,x,o,s,u5];obtain u1|u1:=step53 w 685;linarith only[ζ,y,v0,v2,h.bi,hg,ie,u2,u6,x,s,u3,u1];linarith only[ζ,y,v0,v2,h.bi,ie,d,l,u2,x,s,u3,u1]
     ·obtain v8|v8:=step53 k 341;obtain t|t:=ubV hb0 (by decide) 2;obtain u7|u7:=step53 w 614;obtain j|j:=ubV hb0 (by decide) 1;linarith only[ζ,y,u0,h.b0,h.so,y5,v6,hg,ie,la,hw,m,u2,j];linarith only[ζ,y,v0,v2,w6,h.bi,y5,v6,hg,ie,m,u2,u7,j];linarith only[ζ,y,u0,h.b0,h.so,y5,v6,ie,m,l,u2,v4,t,u7];linarith only[u0,v7,ie,d,y1,l,v8,t];obtain t|t:=ubV hb0 (by decide) 2;linarith only[ζ,y,v0,u0,w6,h.bi,v6,v5,ie,m,l,u2,v8,t];rcases h.ubv high.toHigh53 with ⟨u7,n⟩|⟨u7,n,y9,y8⟩|⟨u7,n,y9,y8⟩|⟨u7,n,y9,y8,k1⟩|⟨u7,n,y9,y8,k1⟩;rcases h.cash67 with j|⟨j,w3⟩;exact r0 Y2c 0 u7 j;linarith only[ζ,y,v0,v2,h.bi,v5,un,ie,m,y1,l,v4,t,w3];linarith only[ζ,y,v0,v2,h.bi,v6,ie,m,y1,l,u2,t,n,y8];linarith only[v2,m,w9,y1,l,v4,n,y9];linarith only[v0,m,y1,l,v4,n];linarith only[v0,m,y1,l,v4,n]
     ·obtain v8|v8:=ubS (ubj a) (by decide) 0;linarith only[ay,y7,v8];obtain t|t:=ubV hb0 (by decide) 2;obtain u7|u7:=ubS y0 (by decide) 205;linarith only[ζ,y,u0,h.b0,h.so,y5,v6,hg,ie,m,u2,y7,t,u7];linarith only[ζ,y,v0,u0,h.bi,h.so,y5,v6,hg,ie,u2,t,u7];linarith only[ζ,y,v0,u0,h.bi,v6,ie,m,l,u2,y7,k0,y2,t]
     ·obtain v8|v8:=ubS (ubj a) (by decide) 0
      ·linarith only[ay,y7,v8]
      ·obtain t|t:=ubV hb0 (by decide) 2
       ·linarith only[ζ,y,u0,h.b0,h.so,v6,v5,hg,ie,hw,m,u2,k0,t]
       ·rcases h.ubv high.toHigh53 with ⟨u7,n⟩|⟨u7,n,y9,y8⟩|⟨u7,n,y9,y8⟩|⟨u7,n,y9,y8,k1⟩|⟨u7,n,y9,y8,k1⟩
        ·exact r0 Y2c 1 v4 u7
        ·linarith only[ζ,y,v2,h.bi,v6,ie,m,l,u2,y7,k0,y2,t,n]
        ·rcases h.vCases with j|⟨j,w3,l1,l2,l3,l4⟩
         ·obtain u6|u6:=step53 p 663
          ·obtain u9|u9:=ubS y0 (by decide) 209;obtain x|x:=ubS (ubj a) (by decide) 69;obtain o|o:=step53 b 0;obtain s|s:=step53 i 0;linarith only[u4,ay,m,d,l,y2,t,j,u6,x,s];exact j1 Y2d 0 u4 n j s;exact p1 Y1i 0 u4 h.bi n j o;obtain o|o:=step53 b 0;obtain s|s:=step53 i 0;linarith only[u4,v5,ya,m,d,t,u6,u9,x,s];exact j1 Y2d 0 u4 n j s;exact p1 Y1i 0 u4 h.bi n j o;obtain x|x:=step53 k 442;linarith only[u4,d,l,t,n,j,u9,x];obtain o|o:=step53 w 746;obtain s|s:=step53 b 0;obtain u3|u3:=step53 i 0;linarith only[v5,m,l,n,j,u6,u9,x,o,u3];exact j1 Y2d 0 u4 n j u3;exact p1 Y1i 0 u4 h.bi n j s;obtain s|s:=step53 r 421;linarith only[u4,d,l,n,j,o,s];obtain u3|u3:=ubS y0 (by decide) 210;linarith only[u4,s,u3];obtain u1|u1:=step53 a 146;linarith only[ζ,y,h.bi,v6,v5,m,l,u2,t,n,j,u6,u3,u1];obtain u5|u5:=step53 e 0;exact j1 Y2d 1 v2 n j u5;obtain u8|u8:=step53 w 748;obtain v3|v3:=step53 b 0;obtain v1|v1:=step53 i 0;linarith only[v5,u6,x,u1,u5,u8,v1];exact j1 Y2d 0 u4 n j v1;exact p1 Y1i 0 u4 h.bi n j v3;obtain v3|v3:=step53 b 0;obtain v1|v1:=step53 i 0;linarith only[v5,m,d,l,t,u6,u5,u8,v1];exact j1 Y2d 0 u4 n j v1;exact p1 Y1i 0 u4 h.bi n j v3
          ·obtain u9|u9:=step53 a 140
           ·obtain x|x:=ubS (ubj a) (by decide) 69
            ·obtain o|o:=step53 w 744
             ·obtain s|s:=ubS y0 (by decide) 208;obtain u3|u3:=ubS (ubj a) (by decide) 67;obtain u1|u1:=step53 k 441;obtain u5|u5:=ubS y0 (by decide) 206;obtain u8|u8:=step53 a 128;obtain v3|v3:=ubS (ubj a) (by decide) 63;obtain v1|v1:=ubS y0 (by decide) 205;obtain y3|y3:=step53 k 440;obtain y6|y6:=step53 a 121;obtain w4|w4:=step53 w 736;obtain w0|w0:=ubS y0 (by decide) 203;obtain k2|k2:=ubS (ubj a) (by decide) 58;linarith only[ζ,y,v2,h.bi,v6,ay,m,d,l,u2,y2,t,n,j,k2];linarith only[ζ,y,h.bi,v6,ya,m,d,l,u2,y2,t,n,j,w0,k2];linarith only[v2,t,n,j,y3,w4,w0];linarith only[u4,m,d,l,n,j,y6,w4];obtain w4|w4:=ubS (ubj a) (by decide) 60;linarith only[ay,y6,w4];obtain w0|w0:=step53 e 0;exact j1 Y2d 1 v2 n j w0;linarith only[ζ,y,h.bi,v6,m,d,l,u2,y2,t,n,j,y3,w0];obtain y6|y6:=step53 e 0;exact j1 Y2d 1 v2 n j y6;linarith only[ζ,y,h.bi,v6,m,d,l,u2,y2,n,j,v1,y3,y6];linarith only[v2,ay,m,l,t,n,j,u1,v3,v1];obtain v1|v1:=step53 r 412;linarith only[u4,ya,hg,m,d,n,j,v3,v1];linarith only[m,l,t,u1,u8,v1];obtain v3|v3:=step53 k 440;linarith only[u4,m,d,l,t,n,j,u8,v3];obtain v1|v1:=step53 b 0;obtain y3|y3:=step53 i 0;linarith only[ζ,y,v6,hg,m,d,u2,y2,j,u5,u8,v3,v1,y3];exact j1 Y2d 0 u4 n j y3;exact p1 Y1i 0 u4 h.bi n j v1;obtain u8|u8:=step53 p 708;obtain v3|v3:=step53 b 0;obtain v1|v1:=step53 i 0;linarith only[m,d,l,y2,t,n,j,u1,u8,v1];exact j1 Y2d 0 u4 n j v1;exact p1 Y1i 0 u4 h.bi n j v3;obtain v3|v3:=step53 b 0;obtain v1|v1:=step53 i 0;linarith only[d,l,t,n,j,u1,u5,v1];exact j1 Y2d 0 u4 n j v1;exact p1 Y1i 0 u4 h.bi n j v3;obtain u5|u5:=step53 e 0;exact j1 Y2d 1 v2 n j u5;obtain u8|u8:=ubS y0 (by decide) 207;linarith only[ζ,y,h.bi,v6,m,d,l,u2,y2,n,j,u1,u5,u8];linarith only[ζ,y,h.bi,v6,ay,m,l,u2,y2,t,n,j,u3,u5,u8];obtain u1|u1:=step53 k 441;linarith only[u4,ya,m,d,l,t,n,j,u3,u1];obtain u5|u5:=step53 r 416;linarith only[u4,ya,hg,m,d,n,j,u3,u5];obtain u8|u8:=step53 b 0;obtain v3|v3:=step53 i 0;obtain v1|v1:=step53 p 696;linarith only[u4,m,d,l,y2,j,s,u1,v3,v1];obtain y3|y3:=step53 w 743;obtain y6|y6:=step53 p 699;linarith only[u4,hg,m,y2,t,j,u1,v3,y3,y6];linarith only[ζ,y,v2,v6,hg,u2,j,s,u1,u5,u8,y3,y6];linarith only[u4,d,l,s,v3,y3];exact j1 Y2d 0 u4 n j v3;exact p1 Y1i 0 u4 h.bi n j u8;obtain u3|u3:=step53 e 0;exact j1 Y2d 1 v2 n j u3;linarith only[ζ,y,h.bi,v6,hg,m,u2,y2,t,n,j,o,s,u3]
             ·linarith only[u4,ay,m,d,l,n,j,x,o]
            ·obtain o|o:=step53 e 0;exact j1 Y2d 1 v2 n j o;obtain s|s:=step53 b 0;obtain u3|u3:=step53 k 442;obtain u1|u1:=step53 i 0;linarith only[ya,m,d,l,t,x,o,u3,u1];exact j1 Y2d 0 u4 n j u1;obtain u1|u1:=step53 p 680;obtain u5|u5:=step53 i 0;linarith only[u4,m,d,l,y2,j,u9,u3,u1,u5];exact j1 Y2d 0 u4 n j u5;obtain u5|u5:=step53 r 419;obtain u8|u8:=step53 i 0;linarith only[ya,hg,m,d,x,o,u5,u8];exact j1 Y2d 0 u4 n j u8;linarith only[ζ,y,v2,v6,m,l,u2,y2,t,j,u9,o,s,u5];exact p1 Y1i 0 u4 h.bi n j s
           ·obtain x|x:=ubS y0 (by decide) 209;linarith only[u4,hg,m,d,n,j,u9,x];obtain o|o:=step53 k 442;linarith only[u4,d,l,t,n,j,x,o];obtain s|s:=step53 p 668;obtain u3|u3:=step53 e 0;exact j1 Y2d 1 v2 n j u3;obtain u1|u1:=ubS (ubj a) (by decide) 71;obtain u5|u5:=step53 b 0;obtain u8|u8:=step53 i 0;linarith only[v5,ay,m,l,x,o,s,u3,u1,u8];exact j1 Y2d 0 u4 n j u8;exact p1 Y1i 0 u4 h.bi n j u5;obtain u5|u5:=step53 b 0;obtain u8|u8:=step53 w 746;linarith only[u4,ya,hg,m,y2,t,n,j,s,u1,u8];obtain v3|v3:=step53 r 421;linarith only[u4,d,l,n,j,u8,v3];obtain v1|v1:=ubS y0 (by decide) 210;linarith only[u4,v3,v1];obtain y3|y3:=step53 a 147;linarith only[ζ,y,v6,v5,m,l,u2,j,u6,o,u3,u5,v1,y3];linarith only[ζ,y,v6,v5,m,d,l,u2,t,j,u6,u3,u5,y3];exact p1 Y1i 0 u4 h.bi n j u5;obtain u3|u3:=step53 e 0;exact j1 Y2d 1 v2 n j u3;obtain u1|u1:=ubS (ubj a) (by decide) 71;obtain u5|u5:=step53 b 0;linarith only[ζ,y,v6,v5,ay,m,l,u2,j,x,o,s,u3,u1,u5];exact p1 Y1i 0 u4 h.bi n j u5;obtain u5|u5:=step53 b 0;obtain u8|u8:=step53 r 421;linarith only[u4,ya,hg,m,d,n,j,u1,u8];obtain v3|v3:=ubS y0 (by decide) 210;linarith only[u4,u8,v3];linarith only[ζ,y,v2,v6,d,l,u2,j,o,s,u3,u5,v3];exact p1 Y1i 0 u4 h.bi n j u5
         ·exact r0 Y2c 2 y7 w3
        ·linarith only[ζ,y,v0,u0,h.bi,v6,ie,lm,m,d,l,u2,t,y8]
        ·linarith only[ζ,y,v0,u0,h.bi,v6,ie,lm,m,d,l,u2,t,y8]
    ·obtain v4|v4:=ubS y0 (by decide) 171
     ·obtain v8|v8:=step53 k 341;obtain t|t:=ubV hb0 (by decide) 2;linarith only[u4,u0,v7,h.b0,h.so,hg,m,y4,v4,t];linarith only[u0,v7,ie,d,y1,l,v8,t];rcases h.cash67 with t|⟨t,w1⟩;exact r0 Y2c 0 v9 t;obtain u7|u7:=ubV hb0 (by decide) 2;linarith only[u4,hg,m,y4,v4,v8,u7];linarith only[ζ,y,u0,h.bi,v5,hg,ie,lm,m,u2,y4,v4,w1,u7]
     ·obtain v8|v8:=step53 k 342
      ·obtain t|t:=ubS (ubj a) (by decide) 1
       ·obtain u7|u7:=step53 k 341;obtain j|j:=ubS y0 (by decide) 172;obtain u6|u6:=ubV hb0 (by decide) 2;linarith only[u4,u0,v7,h.b0,h.so,hg,m,y4,j,u6];linarith only[u0,v7,ie,d,l,v4,u7,u6];obtain u6|u6:=step53 k 340;obtain u9|u9:=ubS y0 (by decide) 173;obtain x|x:=ubV hb0 (by decide) 2;linarith only[u4,u0,v7,h.b0,h.so,hg,m,y4,u9,x];linarith only[u0,v7,ie,d,l,j,u6,x];obtain x|x:=step53 k 339;obtain o|o:=ubS y0 (by decide) 174;obtain s|s:=ubV hb0 (by decide) 2;linarith only[u4,u0,v7,h.b0,h.so,hg,m,y4,o,s];linarith only[u0,v7,ie,d,l,u9,x,s];obtain s|s:=step53 k 338;obtain u3|u3:=ubS y0 (by decide) 175;obtain u1|u1:=ubV hb0 (by decide) 2;linarith only[u4,u0,v7,h.b0,h.so,hg,m,y4,u3,u1];linarith only[u0,v7,ie,d,l,o,s,u1];obtain u1|u1:=ubV hb0 (by decide) 2;obtain u5|u5:=step53 r 411;linarith only[ζ,y,u0,h.b0,h.so,y5,um,hg,ie,m,v9,y4,u1,u5];linarith only[ζ,y,v0,h.bi,h.so,y5,uv,ay,ie,m,l,u2,v9,t,u5];linarith only[u0,v7,ie,d,l,s,u3,u1];rcases h.fix with u3|⟨u3,k4,l5⟩;exact r0 Y2c 0 v9 u3;rcases h.cash67 with u1|⟨u1,k5⟩;exact r0 Y2c 0 v9 u1;obtain u5|u5:=h.byT74 0;obtain u8|u8:=ubV hb0 (by decide) 2;linarith only[ζ,y,v0,v2,h.bi,ay,m,l,u2,t,s,k4,k5,u5,u8];linarith only[u0,v7,ie,d,l,x,o,u8];obtain u8|u8:=ubV hb0 (by decide) 2;linarith only[ζ,y,v0,h.bi,v5,ay,ie,m,l,u2,t,s,k4,k5,u8];linarith only[u0,v7,ie,d,l,x,o,u8];rcases h.fix with o|⟨o,k6,l6⟩;exact r0 Y2c 0 v9 o;rcases h.cash67 with s|⟨s,k7⟩;exact r0 Y2c 0 v9 s;obtain u3|u3:=h.byT74 0;obtain u1|u1:=ubV hb0 (by decide) 2;linarith only[ζ,y,v0,v2,h.bi,ay,m,l,u2,t,x,k6,k7,u3,u1];linarith only[u0,v7,ie,d,l,u6,u9,u1];obtain u1|u1:=ubV hb0 (by decide) 2;linarith only[ζ,y,v0,h.bi,v5,ay,ie,m,l,u2,t,x,k6,k7,u1];linarith only[u0,v7,ie,d,l,u6,u9,u1];rcases h.fix with u9|⟨u9,k8,l7⟩;exact r0 Y2c 0 v9 u9;rcases h.cash67 with x|⟨x,k9⟩;exact r0 Y2c 0 v9 x;obtain o|o:=h.byT74 0;obtain s|s:=ubV hb0 (by decide) 2;linarith only[ζ,y,v0,v2,h.bi,ay,m,l,u2,t,u6,k8,k9,o,s];linarith only[u0,v7,ie,d,l,u7,j,s];obtain s|s:=ubV hb0 (by decide) 2;linarith only[ζ,y,v0,h.bi,v5,ay,ie,m,l,u2,t,u6,k8,k9,s];linarith only[u0,v7,ie,d,l,u7,j,s];rcases h.fix with j|⟨j,w3,l1⟩;exact r0 Y2c 0 v9 j;rcases h.cash67 with u6|⟨u6,l0⟩;exact r0 Y2c 0 v9 u6;obtain u9|u9:=h.byT74 0;obtain x|x:=ubV hb0 (by decide) 2;linarith only[ζ,y,v0,v2,h.bi,ay,m,l,u2,t,u7,w3,l0,u9,x];linarith only[u0,v7,ie,d,l,v4,v8,x];obtain x|x:=ubV hb0 (by decide) 2;linarith only[ζ,y,v0,h.bi,v5,ay,ie,m,l,u2,t,u7,w3,l0,x];linarith only[u0,v7,ie,d,l,v4,v8,x]
       ·obtain u7|u7:=ubV hb0 (by decide) 2;linarith only[ζ,y,v0,u0,h.bi,h.so,y5,um,ya,hg,ie,m,v9,t,u7];linarith only[u0,v7,ie,d,l,v4,v8,u7]
      ·rcases h.fix with t|⟨t,w1,l8⟩;exact r0 Y2c 0 v9 t;rcases h.cash67 with u7|⟨u7,n⟩;exact r0 Y2c 0 v9 u7;obtain j|j:=ubV hb0 (by decide) 2;linarith only[ζ,y,v0,h.bi,h.so,v5,ie,m,l,u2,v8,w1,n,j];obtain u6|u6:=h.byT74 170;obtain u9|u9:=step53 k 426;linarith only[u0,v7,ie,d,l,v4,j,u9];linarith only[ζ,y,v0,v2,h.bi,m,d,l,u2,w1,n,j,u6,u9];obtain u9|u9:=step53 p 644;obtain x|x:=step53 a 5;linarith only[ζ,y,u0,h.bi,v5,ie,m,l,u2,v4,n,j,u9,x];obtain o|o:=ubS (ubj a) (by decide) 2;linarith only[ay,x,o];obtain s|s:=step53 r 344;linarith only[u0,hg,ie,m,d,v4,x,s];linarith only[ζ,y,u0,h.bi,v5,um,ie,m,d,l,j,u6,u9,s];obtain x|x:=step53 k 426;linarith only[u0,v7,ie,d,l,v4,j,x];obtain o|o:=step53 p 646;obtain s|s:=ubS (ubj a) (by decide) 2;linarith only[ζ,y,u0,h.bi,v5,ay,ie,m,l,u2,v4,n,j,o,s];obtain u3|u3:=step53 r 344;linarith only[u0,ya,hg,ie,m,d,v4,s,u3];linarith only[ζ,y,v0,h.bi,um,ie,d,l,w1,u6,u9,x,u3];obtain s|s:=step53 w 685;linarith only[ζ,y,v0,v2,h.bi,um,hg,v4,w1,u6,x,o,s];linarith only[ζ,y,v0,h.bi,um,ie,d,l,w1,u6,x,o,s]
   ·linarith only[ζ,v0,u0,h.bi,h.so,y5,v6,av,ie,lm,m,w9,l,w8]
   ·linarith only[ζ,v0,u0,h.bi,h.so,y5,v6,av,ie,lm,m,w9,l,w8]
   ·linarith only[ζ,v0,u0,h.bi,h.so,y5,ut,av,cm,ie,lm,m,w9,w8]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofE6463x524tr3

section ProofsLocalPay71PriceProofE6463x443p0r11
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
theorem uCgb:EvenRules53 512 ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.pay.pos
  have x:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with l|l|l;rcases h.ucJ with ⟨m,s⟩|⟨m,s⟩|⟨m,s,o,u0⟩|⟨m,s,o,u0⟩|⟨m,s,o,u0⟩|⟨m,s,o,u0⟩|⟨m,s,o,u0⟩;obtain j|j:=h.byT74 0;linarith only[ζ,n,x,h.bi,h.so,t,av,ay,ez,ezr,az,l,m,j];obtain d|d:=step53 r 0;obtain y|y:=step53 k (-1);linarith only[ζ,n,h.q.he.1,x,h.q.hr,h.so,t,yn,ez,ezr,l,j,y];linarith only[ζ,n,h.q.hi,h.bi,t,re,un,yn,ezr,l,j,d,y];rcases h.uCases with y|⟨y,u3,u2,u4,u5⟩;obtain u1|u1:=step53 e 0;linarith only[ζ,n,x,h.q.hv.2,h.bi,h.so,t,yn,l,j,d,y,u1];linarith only[ζ,n,x,h.bi,t,yn,ez,erz,l,j,d,y,u1];linarith only[ζ,n,h.bi,t,uv,uk,ay,ez,ezr,az,l,j,y,u2];obtain j|j:=step53 r 0;obtain d|d:=step53 k (-1);linarith only[ζ,n,h.q.he.1,x,h.q.hr,h.so,t,ut,ay,ez,l,m,s,d];linarith only[ζ,n,h.q.hi,h.bi,t,h.pay.pole.1,re,un,yn,ezr,l,j,d];obtain d|d:=ubS (ubj a) (by decide) 0;linarith only[ζ,n,x,h.bi,t,ut,ay,ez,erz,l,m,s,j,d];obtain y|y:=step53 e 0;obtain u1|u1:=h.byR74 0;linarith only[j,y,u1];linarith only[ζ,n,x,h.q.hv.2,h.bi,h.so,t,ut,ay,l,m,s,y,u1];linarith only[ζ,n,x,h.bi,t,ut,ez,erz,l,m,j,d,y];obtain j|j:=step53 k 0;linarith only[ζ,n,x,h.bi,h.so,t,ut,ay,ez,l,m,s,o,j];linarith only[ζ,n,h.q.he.2,h.bi,t,ut,ay,ez,erz,l,m,s,o,j];obtain j|j:=step53 k 0;linarith only[ζ,n,x,h.bi,h.so,t,ut,ay,ez,l,m,s,o,j];linarith only[ζ,n,x,h.bi,t,ut,ay,ez,erz,l,m,s,o,j];obtain j|j:=step53 k 0;linarith only[ζ,n,x,h.bi,h.so,t,ut,ay,ez,l,m,s,o,j];linarith only[ζ,n,h.q.he.2,h.bi,t,ut,ay,ez,erz,l,m,s,o,j];obtain j|j:=step53 k 0;linarith only[ζ,n,x,h.bi,h.so,t,ut,ay,ez,l,m,s,o,j];linarith only[ζ,n,h.bi,h.so,t,ut,ay,ez,erz,l,m,s,u0,j];obtain j|j:=step53 a 2;linarith only[ζ,n,h.q.hv.2,h.bi,h.so,ut,ay,ez,l,m,s,o,u0,j];linarith only[ζ,n,x,h.bi,h.so,t,ut,ay,ez,l,m,s,u0,j];linarith only[ζ,n,h.q.he.1,x,h.bi,h.pay.floor,um,ut,ay,rb,ez,erz,az,l];linarith only[ζ,n,h.q.he.2,x,h.bi,h.so,t,h.pay.pole.1,uk,yn,ez,kwz,l]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hv.1
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  rcases h.uCases with l|⟨l,o,s,d,u0⟩;obtain m|m:=ubV hb0 (by decide) 0;linarith only[ζ,h.q.hc,t,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,yn,hg,ie,hw,l,m];linarith only[ζ,h.q.hc,t,x,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,yn,hg,ie,hw,l,m];rcases h.cash67 with m|⟨m,y⟩;linarith only[o,m];obtain n|n:=step53 T 2;obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,h.q.hc,t,x,h.bi,h.so,uk,ay,hg,ie,l,s,y,n,j];linarith only[ζ,h.q.hc,t,x,h.bi,h.so,ay,hg,ie,hw,l,s,y,n,j];obtain j|j:=h.byT74 0;linarith only[um,n,j];linarith only[ζ,h.q.hc,t,x,h.bi,h.so,h.pay.pos,ur,ay,hg,ie,hw,l,s,j]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have t:=h.q.hv.1
  have u1:=h.q.hv.2
  have u2:=high.w5
  have u5:=h.pay.pos
  have u6:=h.pay.pole.1
  have u7:=h.q.hi
  have u8:=h.q.hc
  have v4:=h.q.he.2
  have v6:=h.q.he.1
  have v8:=h.q.ha
  have v9:=h.q.hp
  have y3:=h.pay.floor
  have w3:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases h.uCases with n|⟨n,w0,v5,k5,k6⟩
  ·rcases h.ubv high.toHigh53 with ⟨y2,m⟩|⟨y2,m,y6,y7⟩|⟨y2,m,y6,y7⟩|⟨y2,m,y6,y7,w9⟩|⟨y2,m,y6,y7,w9⟩
   ·obtain y|y:=h.byT74 0;linarith only[n,y2,y];obtain x|x:=step53 r 341;obtain o|o:=ubV hb0 (by decide) 2;linarith only[t,u1,v8,h.b0,h.so,hg,j,x,o];rcases h.cash67 with d|⟨d,w1⟩;linarith only[y2,d];linarith only[ζ,t,u1,h.bi,y3,un,yn,cm,hg,ie,j,w3,x,o,w1];obtain o|o:=ubS v9 (by decide) 170;linarith only[v4,x,o];obtain d|d:=ubV hb0 (by decide) 2;obtain s|s:=ubS v9 (by decide) 204;linarith only[ζ,v4,t,u1,v8,u5,yn,cm,hg,la,j,n,y,d,s];linarith only[ζ,v6,t,h.bi,h.so,u5,yn,cm,hg,ie,n,y,d,s];rcases h.cash67 with s|⟨s,y8⟩;linarith only[y2,s];rcases h.bucket hg with l|⟨l,u3⟩|⟨l,u3⟩|⟨l,u3⟩;linarith only[ζ,u8,t,u1,h.bi,y3,un,ay,ie,j,u2,o,d,y8,l];linarith only[ζ,t,u1,h.bi,h.so,u5,yn,ie,lm,la,j,n,y,l,u3];linarith only[ζ,t,u1,h.bi,h.so,u5,yn,ie,lm,la,j,n,y,l,u3];linarith only[ζ,t,u1,h.bi,h.so,u5,ay,cm,ie,lm,la,j,n,y,u3]
   ·obtain y|y:=ubV hb0 (by decide) 2;obtain x|x:=ubS v9 (by decide) 204;linarith only[ζ,v4,t,u1,v8,u5,u6,yn,cm,hg,la,j,n,y,x];obtain o|o:=step53 a 0;linarith only[ζ,u7,t,h.bi,h.so,u5,u6,yn,cm,hg,ie,j,n,x,o];obtain d|d:=step53 k 307;linarith only[ζ,t,h.bi,h.so,u5,u6,ay,cm,hg,ie,j,n,y,x,d];linarith only[ζ,h.bi,h.so,u5,u6,yn,cm,hg,ie,j,n,y,x,o,d];rcases h.bucket hg with x|⟨x,w4⟩|⟨x,w4⟩|⟨x,w4⟩;linarith only[ζ,u8,v4,u1,v8,h.bi,u6,yn,j,n,m,y6,y7,y,x];linarith only[ζ,u1,v8,h.bi,u5,u6,yn,ie,la,j,w3,n,m,x,w4];linarith only[ζ,u1,v8,h.bi,u5,u6,yn,ie,la,j,w3,n,m,x,w4];linarith only[ζ,t,h.bi,u5,u6,yn,cm,ie,la,j,w3,n,m,y6,w4]
   ·rcases h.vCases with y|⟨y,k0,k7,k8,k9,l0⟩
    ·obtain x|x:=step53 b 0
     ·obtain o|o:=ubS v9 (by decide) 170
      ·linarith only[v4,v8,hg,lm,m,y,o]
      ·obtain d|d:=step53 a 2
       ·obtain s|s:=ubS (ubj a) (by decide) 0;rcases h.bucket hg with l|⟨l,u3⟩|⟨l,u3⟩|⟨l,u3⟩;linarith only[u7,ay,j,m,y6,y,o,s,l];linarith only[ζ,u7,h.so,u5,u6,yn,lm,la,j,n,m,y,x,l,u3];linarith only[ζ,u7,h.so,u5,u6,yn,lm,la,j,n,m,y,x,l,u3];linarith only[ζ,u7,h.so,u5,u6,yn,cm,lm,la,j,n,m,y,x,u3];obtain l|l:=ubV hb0 (by decide) 2;linarith only[v4,u7,t,h.b0,h.so,hg,j,y6,d,l];rcases h.bucket hg with u0|⟨u0,v7⟩|⟨u0,v7⟩|⟨u0,v7⟩;linarith only[ζ,u8,u7,u6,j,n,m,y7,y,x,o,d,s,l,u0];linarith only[ζ,u7,h.so,u5,u6,ya,lm,j,n,m,y,x,s,u0,v7];linarith only[ζ,u7,h.so,u5,u6,ya,lm,j,n,m,y,x,s,u0,v7];linarith only[ζ,u7,h.so,u5,u6,ya,cm,lm,j,n,m,y,x,s,v7]
       ·obtain s|s:=ubV hb0 (by decide) 2;linarith only[ζ,v4,t,h.b0,h.so,u6,y3,ay,cm,hg,j,n,m,y6,s];rcases h.bucket hg with l|⟨l,u3⟩|⟨l,u3⟩|⟨l,u3⟩;rcases h.ueM high.toHigh53 with ⟨u0,v7⟩|u0|⟨u0,v7,w8,y5⟩|⟨u0,v7,w8,y5⟩;linarith only[y2,u0];linarith only[d,u0];linarith only[ζ,u8,u7,u6,ay,j,n,m,y,x,d,s,l,w8,y5];obtain u4|u4:=step53 i 0;obtain y0|y0:=step53 p 663;linarith only[y3,j,u2,m,y,s,l,y5,u4,y0];obtain y1|y1:=step53 a 140;obtain u9|u9:=ubS (ubj a) (by decide) 69;obtain v0|v0:=step53 w 744;obtain v2|v2:=ubS v9 (by decide) 208;obtain v3|v3:=ubS (ubj a) (by decide) 67;obtain v1|v1:=step53 k 441;linarith only[ζ,u8,u6,ay,j,u2,n,m,y,x,s,l,y5,u4,v1];linarith only[ζ,u8,v4,u7,u6,ay,j,u2,n,y,x,l,y5,v3,v1];obtain v1|v1:=step53 k 441;linarith only[ya,j,u2,m,y,s,l,u4,v3,v1];obtain y9|y9:=step53 p 696;linarith only[v4,j,u2,y,l,y5,u4,v2,v1,y9];obtain w6|w6:=step53 w 743;obtain w7|w7:=step53 p 699;linarith only[v4,hg,j,y,s,y5,u4,v1,w6,w7];linarith only[ζ,u8,u7,u6,ya,hg,j,n,y,x,v2,v3,v1,w6,w7];linarith only[v4,u2,l,u4,v2,w6];linarith only[ζ,u8,u7,u6,ay,hg,j,n,m,y,x,s,y5,v0,v2];linarith only[ay,j,u2,m,y,l,u4,u9,v0];obtain v0|v0:=step53 e 0;linarith only[u7,m,y,v0];obtain v2|v2:=step53 k 442;linarith only[ya,j,u2,s,l,u4,u9,v0,v2];obtain v3|v3:=step53 p 680;linarith only[v4,j,u2,y,l,y5,u4,y1,v2,v3];obtain v1|v1:=step53 r 419;linarith only[ya,hg,j,u2,u4,u9,v0,v1];linarith only[ζ,u8,v4,u7,u6,j,n,y,x,s,l,y5,y1,u9,v1];obtain u9|u9:=ubS v9 (by decide) 209;linarith only[v4,hg,j,u2,u4,y1,u9];obtain v0|v0:=step53 k 442;linarith only[u2,m,y,s,l,u4,u9,v0];obtain v2|v2:=step53 p 668;obtain v3|v3:=step53 w 746;linarith only[y3,j,m,y,l,u4,u9,v0,v2,v3];obtain v1|v1:=ubS v9 (by decide) 210;linarith only[v4,u2,l,u4,v3,v1];obtain y9|y9:=step53 a 146;linarith only[y3,j,m,y,s,l,u4,v2,v1,y9];linarith only[ζ,u8,u6,y3,ay,j,u2,n,m,y,x,l,u4,v0,y9];obtain v3|v3:=step53 e 0;linarith only[u7,m,y,v3];obtain v1|v1:=step53 w 746;linarith only[ζ,u8,u7,u6,y3,ay,j,n,y,x,l,u9,v0,v3,v1];linarith only[ζ,u8,u7,u6,ay,j,u2,n,y,x,l,v0,v2,v3,v1];linarith only[v4,m,y,u4];linarith only[ζ,u7,h.so,u5,u6,ay,lm,j,n,m,y,x,d,l,u3];linarith only[ζ,u7,h.so,u5,u6,ay,lm,j,n,m,y,x,d,l,u3];linarith only[ζ,u7,h.so,u5,u6,ay,cm,lm,j,n,m,y,x,d,u3]
     ·exact p1 Y1i 0 v4 h.bi m y x
    ·linarith only[v4,u7,w3,y6,y,k0]
   ·obtain y|y:=ubS v9 (by decide) 170;linarith only[t,u1,hg,ie,lm,j,m,y];obtain x|x:=ubS (ubj a) (by decide) 0;linarith only[t,ay,ie,lm,j,m,x];obtain o|o:=step53 k 341;obtain d|d:=step53 w 684;linarith only[t,h.b0,h.so,hg,ie,j,m,y,o,d];obtain s|s:=ubS (ubj a) (by decide) 1;rcases h.bucket hg with l|⟨l,u3⟩|⟨l,u3⟩|⟨l,u3⟩;linarith only[t,ay,ie,j,u2,y,d,s,l];linarith only[t,u1,v8,h.b0,h.so,ie,j,m,o,l];linarith only[t,u1,v8,h.b0,h.so,ie,j,m,o,l];linarith only[t,u1,v8,h.b0,h.so,ie,j,m,o,l];obtain l|l:=ubV hb0 (by decide) 2;linarith only[t,u1,h.b0,h.so,hg,ie,j,m,o,l];linarith only[t,u1,v8,h.b0,h.so,ie,lm,u2,o,l];rcases h.vCases with d|⟨d,w1,k1,k2,k3,k4⟩;obtain s|s:=ubV hb0 (by decide) 2;linarith only[ζ,t,u1,h.b0,h.so,u6,ay,cm,hg,ie,j,n,m,y7,s];rcases h.bucket hg with l|⟨l,u3⟩|⟨l,u3⟩|⟨l,u3⟩;linarith only[ζ,u8,t,u1,h.bi,u6,ay,ie,j,u2,n,y7,y,s,l];linarith only[ζ,t,u1,h.bi,h.so,u5,u6,ya,ie,lm,j,n,x,l,u3];linarith only[ζ,t,u1,h.bi,h.so,u5,u6,ya,ie,lm,j,n,x,l,u3];linarith only[ζ,t,u1,h.bi,h.so,u5,u6,ya,cm,ie,lm,j,n,x,u3];linarith only[ie,w3,m,d,w1]
   ·obtain y|y:=ubS v9 (by decide) 170;linarith only[t,u1,hg,ie,lm,j,m,y];obtain x|x:=ubS (ubj a) (by decide) 0;linarith only[t,ay,ie,lm,j,m,x];obtain o|o:=step53 k 341;obtain d|d:=step53 w 684;linarith only[t,h.b0,h.so,hg,ie,j,m,y,o,d];obtain s|s:=ubS (ubj a) (by decide) 1;rcases h.bucket hg with l|⟨l,u3⟩|⟨l,u3⟩|⟨l,u3⟩;linarith only[t,ay,ie,j,u2,y,d,s,l];linarith only[t,u1,v8,h.b0,h.so,ie,j,m,o,l];linarith only[t,u1,v8,h.b0,h.so,ie,j,m,o,l];linarith only[t,u1,v8,h.b0,h.so,ie,j,m,o,l];obtain l|l:=ubV hb0 (by decide) 2;linarith only[t,u1,h.b0,h.so,hg,ie,j,m,o,l];linarith only[t,u1,v8,h.b0,h.so,ie,lm,u2,o,l];rcases h.vCases with d|⟨d,w1,k1,k2,k3,k4⟩;obtain s|s:=ubV hb0 (by decide) 2;linarith only[ζ,t,u1,h.b0,h.so,u6,ay,cm,hg,ie,j,n,m,y7,s];rcases h.bucket hg with l|⟨l,u3⟩|⟨l,u3⟩|⟨l,u3⟩;linarith only[ζ,u8,t,u1,h.bi,u6,ay,ie,j,u2,n,y7,y,s,l];linarith only[ζ,t,u1,h.bi,h.so,u5,u6,ya,ie,lm,j,n,x,l,u3];linarith only[ζ,t,u1,h.bi,h.so,u5,u6,ya,ie,lm,j,n,x,l,u3];linarith only[ζ,t,u1,h.bi,h.so,u5,u6,ya,cm,ie,lm,j,n,x,u3];linarith only[ie,w3,m,d,w1]
  ·rcases h.cash67 with y2|⟨y2,m⟩
   ·linarith only[w0,y2]
   ·obtain y|y:=step53 r 342
    ·linarith only[t,u1,hg,ie,lm,v5,y]
    ·obtain x|x:=ubS (ubj a) (by decide) 1
     ·obtain o|o:=ubS v9 (by decide) 171;obtain d|d:=step53 T 2;obtain s|s:=ubV hb0 (by decide) 2;linarith only[v4,t,u1,h.b0,h.so,hg,j,v5,o,s];linarith only[ζ,v4,t,h.bi,ay,cm,ie,lm,j,n,v5,m,o,d,s];obtain s|s:=ubV hb0 (by decide) 2;linarith only[v4,t,u1,h.b0,h.so,hg,j,v5,o,s];linarith only[ζ,v4,t,h.bi,y3,ay,cm,ie,lm,j,n,v5,m,o,s];obtain d|d:=step53 k 341;obtain s|s:=ubV hb0 (by decide) 2;linarith only[ζ,t,u1,h.bi,h.so,u5,ay,cm,hg,ie,j,n,v5,m,s];linarith only[t,u1,h.b0,h.so,ie,lm,u2,v5,d,s];rcases h.bucket hg with s|⟨s,y8⟩|⟨s,y8⟩|⟨s,y8⟩;obtain l|l:=h.byT74 0;obtain u0|u0:=ubV hb0 (by decide) 2;linarith only[ζ,u8,v6,u7,h.bi,uv,ay,j,n,m,x,d,s,l,u0];linarith only[ζ,u8,v6,u7,h.bi,uv,ay,j,n,m,x,o,s,l,u0];obtain u0|u0:=ubV hb0 (by decide) 2;linarith only[ζ,u8,v6,h.bi,y3,uv,ay,ie,j,n,m,x,d,s,u0];linarith only[ζ,u8,v6,h.bi,y3,uv,ay,ie,j,n,m,x,o,s,u0];linarith only[ζ,t,u1,h.bi,h.so,u5,ay,ie,lm,j,n,v5,m,s,y8];linarith only[ζ,t,u1,h.bi,h.so,u5,ay,ie,lm,j,n,v5,m,s,y8];linarith only[ζ,t,u1,h.bi,h.so,u5,ay,cm,ie,lm,j,n,v5,m,y8]
     ·obtain o|o:=h.byT74 0
      ·obtain d|d:=step53 e 0;obtain s|s:=ubS v9 (by decide) 171;linarith only[y,d,s];obtain l|l:=step53 k 342;obtain u0|u0:=ubV hb0 (by decide) 2;linarith only[ζ,t,h.bi,h.so,u5,um,ya,cm,hg,ie,j,w0,x,d,u0];linarith only[t,u1,h.b0,h.so,ie,lm,u2,v5,l,u0];rcases h.bucket hg with u0|⟨u0,v7⟩|⟨u0,v7⟩|⟨u0,v7⟩;obtain u4|u4:=ubS v9 (by decide) 172;obtain y0|y0:=ubV hb0 (by decide) 2;linarith only[hg,j,v5,d,l,u4,y0];linarith only[ζ,u8,v6,h.bi,uv,ay,ie,j,u2,n,m,o,s,u0,y0];obtain y0|y0:=step53 k 343;obtain y1|y1:=ubS (ubj a) (by decide) 3;obtain u9|u9:=ubV hb0 (by decide) 2;linarith only[ζ,u8,v6,u7,h.bi,uv,ay,j,n,m,o,l,u0,y1,u9];linarith only[t,u1,ie,u2,u0,u4,y0,u9];obtain u9|u9:=ubV hb0 (by decide) 2;linarith only[ζ,u8,v6,u7,h.bi,h.so,uv,ay,j,n,m,o,l,u0,u9];linarith only[t,u1,ie,u2,u0,u4,y0,u9];obtain y1|y1:=step53 r 347;obtain u9|u9:=ubS v9 (by decide) 173;obtain v0|v0:=ubV hb0 (by decide) 2;linarith only[hg,j,v5,y0,y1,v0];linarith only[ζ,u8,v6,h.bi,uv,ay,ie,j,u2,n,m,o,u0,u4,v0];linarith only[v6,y1,u9];obtain u9|u9:=step53 w 688;obtain v0|v0:=ubS (ubj a) (by decide) 5;obtain v2|v2:=ubV hb0 (by decide) 2;linarith only[ζ,u8,v6,u7,h.bi,uv,ay,j,n,m,o,u0,y0,v0,v2];linarith only[ζ,u8,v6,u7,h.bi,uv,ay,j,n,m,o,u0,y1,v0,v2];obtain v2|v2:=ubV hb0 (by decide) 2;linarith only[ζ,u8,v6,u7,h.bi,uv,ay,j,n,m,o,u0,y0,u9,v2];linarith only[ζ,u8,v6,u7,h.bi,uv,j,n,m,o,u0,y1,u9,v0,v2];obtain v0|v0:=step53 k 344;linarith only[t,h.b0,h.so,ie,d,u9,v0];obtain v2|v2:=ubS (ubj a) (by decide) 7;obtain v3|v3:=step53 r 349;obtain v1|v1:=ubS v9 (by decide) 174;linarith only[t,ie,u2,d,u0,u9,v1];linarith only[v6,v3,v1];obtain v1|v1:=ubV hb0 (by decide) 2;linarith only[ay,j,u0,u9,v0,v2,v1];linarith only[ζ,u8,v6,u7,h.bi,uv,ay,j,n,m,o,u0,v2,v3,v1];obtain v3|v3:=ubV hb0 (by decide) 2;linarith only[ζ,u8,v6,u7,h.bi,h.so,uv,ay,j,n,m,o,u0,v0,v3];linarith only[ζ,u8,v6,t,h.bi,ya,ie,j,u2,n,m,o,u0,v2,v3];linarith only[ζ,t,h.bi,h.so,u5,um,ya,ie,j,u2,w0,x,d,u0,v7];linarith only[ζ,t,h.bi,h.so,u5,um,ya,ie,j,u2,w0,x,d,u0,v7];linarith only[ζ,t,h.bi,h.so,u5,um,ya,cm,ie,j,u2,w0,x,d,v7];obtain s|s:=step53 k 341;obtain l|l:=ubV hb0 (by decide) 2;linarith only[ζ,t,h.bi,h.so,ya,cm,hg,ie,j,n,m,x,o,d,l];linarith only[t,u1,h.b0,h.so,ie,lm,u2,v5,s,l];obtain l|l:=step53 p 1;obtain u0|u0:=ubV hb0 (by decide) 2;linarith only[ζ,u7,t,h.bi,h.so,cm,j,n,m,x,o,d,s,l,u0];rcases h.bucket hg with u4|⟨u4,y4⟩|⟨u4,y4⟩|⟨u4,y4⟩;linarith only[t,ie,j,u2,n,v5,m,o,d,l,u0,u4];linarith only[ζ,t,h.so,ya,ie,lm,j,n,m,x,o,d,l,u4,y4];linarith only[ζ,t,h.so,ya,ie,lm,j,n,m,x,o,d,l,u4,y4];linarith only[ζ,t,h.so,ya,cm,ie,j,u2,n,m,x,o,d,l,y4];obtain u0|u0:=ubV hb0 (by decide) 2;linarith only[ζ,u7,h.bi,h.so,uv,ay,cm,hg,j,n,m,o,d,s,u0];rcases h.bucket hg with u4|⟨u4,y4⟩|⟨u4,y4⟩|⟨u4,y4⟩;linarith only[ζ,u8,h.bi,uv,ie,j,u2,n,m,y,x,o,d,u0,u4];linarith only[ζ,t,h.bi,h.so,ya,ie,lm,j,n,m,x,o,d,u4,y4];linarith only[ζ,t,h.bi,h.so,ya,ie,lm,j,n,m,x,o,d,u4,y4];linarith only[ζ,t,h.bi,h.so,ya,cm,ie,j,u2,n,m,x,o,d,y4]
      ·obtain d|d:=step53 k 341;obtain s|s:=ubS v9 (by decide) 171;obtain l|l:=ubV hb0 (by decide) 2;linarith only[v4,t,u1,h.b0,h.so,hg,j,v5,s,l];linarith only[v4,t,u1,lm,u2,v5,d,s,l];obtain l|l:=ubV hb0 (by decide) 2;linarith only[ζ,t,u1,h.bi,h.so,u5,um,ya,cm,hg,ie,j,x,o,l];linarith only[t,u1,h.b0,h.so,ie,lm,u2,v5,d,l];obtain s|s:=ubV hb0 (by decide) 2;linarith only[ζ,v6,h.bi,h.so,y3,uv,ay,cm,hg,ie,j,n,m,d,s];rcases h.bucket hg with l|⟨l,u3⟩|⟨l,u3⟩|⟨l,u3⟩;linarith only[ζ,u8,t,u1,h.bi,y3,ie,j,u2,n,m,y,x,s,l];linarith only[ζ,t,u1,h.bi,h.so,u5,um,ya,ie,j,u2,x,o,l,u3];linarith only[ζ,t,u1,h.bi,h.so,u5,um,ya,ie,j,u2,x,o,l,u3];linarith only[ζ,t,u1,h.bi,h.so,u5,um,ya,cm,ie,j,u2,x,o,u3]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofE6463x443p0r11


section ProofsLocalPay72PriceProofE6463x503tr2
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
theorem uCgy:EvenRules53 256 ⟨40000003000,40000003000,-39999997000,14665598443,18249581226,-32915179269,-19454822929,602620952,5960015932,120,516898034,200,22967305,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.pay.pos
  have x:=h.pay.pole.1
  have y:=h.q.hv.1
  have o:=h.q.hi
  have u2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with l|l|l;rcases h.ucJ with ⟨d,m⟩|⟨d,m⟩|⟨d,m,u0,u1⟩|⟨d,m,u0,u1⟩|⟨d,m,u0,u1⟩|⟨d,m,u0,u1⟩|⟨d,m,u0,u1⟩;linarith only[ζ,s,o,y,h.b0,h.so,t,yn,ay,ezr,erz,az,l,d];obtain j|j:=step53 w 0;linarith only[ζ,s,o,y,h.b0,h.so,t,x,un,yn,ezr,l,j];obtain n|n:=h.byR74 0;linarith only[ζ,s,y,t,x,ut,ay,ez,erz,kz,m,j,n];linarith only[ζ,s,o,y,h.b0,h.so,t,x,ut,ay,erz,l,m,n];obtain j|j:=h.byR74 0;linarith only[u2,l,m,u0,j];obtain n|n:=ubS (ubj a) (by decide) 1;linarith only[ζ,s,o,h.b0,h.so,t,x,ut,ay,ez,az,l,j,n];linarith only[ζ,s,u2,o,y,h.b0,h.so,t,x,ut,l,j,n];obtain j|j:=h.byR74 0;linarith only[u2,l,m,u0,j];obtain n|n:=ubS (ubj a) (by decide) 1;linarith only[ζ,s,o,h.b0,h.so,t,x,ut,ay,erz,az,l,j,n];linarith only[ζ,s,u2,o,y,h.b0,h.so,t,x,ut,ya,erz,m,n];obtain j|j:=h.byR74 0;linarith only[u2,l,m,u0,j];obtain n|n:=ubS (ubj a) (by decide) 1;linarith only[ζ,s,o,h.b0,h.so,t,x,ut,ay,ez,az,l,j,n];linarith only[ζ,s,u2,o,y,h.b0,h.so,t,x,ut,l,j,n];obtain j|j:=ubS (ubj a) (by decide) 1;linarith only[ζ,s,y,t,x,ut,ay,erz,az,l,m,u1,j];linarith only[ζ,s,u2,o,y,h.b0,h.so,t,x,ut,ya,erz,m,j];linarith only[ζ,s,y,h.b0,h.so,t,x,ut,ay,ez,erz,l,m,u1];linarith only[ζ,s,h.q.he.1,y,h.q.hv.2,h.b0,h.so,x,h.pay.floor,ut,ay,erz,az,l];linarith only[ζ,s,u2,o,y,h.b0,h.so,t,x,uk,yn,kz,l]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.he.2
  have x:=h.pay.pos
  have d:=h.q.hi
  have u0:=h.pay.pole.1
  have u2:=h.q.hv.2
  have u3:=h.q.hv.1
  have u4:=h.q.hp
  have u8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  obtain u1|u1:=step53 k 2;rcases h.vCases with y|⟨y,v3,u6,u7,v4,u5⟩;obtain t|t:=step53 k 0;obtain l|l:=step53 i 0;obtain j|j:=ubV hb0 (by decide) (-1);linarith only[ζ,m,n,d,h.q.hK,h.b0,h.so,x,u0,uk,yn,hg,y,j];linarith only[ζ,m,u3,h.b0,h.so,x,u0,un,ue,yn,hg,t,l,j];obtain j|j:=step53 k (-1);obtain s|s:=ubV hb0 (by decide) (-1);linarith only[ζ,m,n,h.q.hK,h.b0,h.so,x,u0,uk,yn,hg,y,l,s];linarith only[u3,u2,h.b0,h.so,re,ie,j,s];obtain s|s:=ubS u4 (by decide) 0;obtain o|o:=ubV hb0 (by decide) 0;linarith only[ζ,m,n,x,un,ut,yn,hg,y,l,j,s,o];linarith only[u3,u2,hw,t,o];linarith only[ζ,m,n,u3,u2,h.b0,h.so,x,un,ut,yn,hg,t,s];obtain l|l:=ubS u4 (by decide) 0;obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,m,n,d,x,un,ut,yn,hg,y,t,l,j];linarith only[u3,u2,hw,u1,j];obtain j|j:=step53 k 1;obtain s|s:=step53 w 3;obtain o|o:=step53 i 0;linarith only[ζ,m,n,u3,h.b0,h.so,x,un,ut,yn,hg,l,j,o];linarith only[ζ,m,n,x,un,ut,yn,hg,y,t,l,s,o];obtain o|o:=step53 r 3;linarith only[ζ,m,n,x,un,ut,yn,hg,hw,y,t,s,o];linarith only[ζ,m,n,u3,h.b0,h.so,x,un,ut,yn,hg,hw,j,o];obtain s|s:=ubS u4 (by decide) 1;obtain o|o:=ubV hb0 (by decide) 0;linarith only[ζ,m,n,d,x,un,ut,yn,hg,y,j,s,o];linarith only[u3,u2,hw,u1,o];linarith only[ζ,m,n,u3,h.b0,h.so,x,u0,ut,yn,hg,hw,u1,s];obtain t|t:=ubV hb0 (by decide) 0;obtain l|l:=step53 w (-1);obtain j|j:=step53 k 1;linarith only[ζ,m,n,d,x,u0,yn,hg,y,u6,u7,u5,j];linarith only[ζ,m,n,d,x,u0,yn,hg,y,u6,u5,l,j];obtain j|j:=ubS u4 (by decide) 0;linarith only[n,u7,t,l,j];linarith only[ζ,m,n,u2,h.b0,h.so,x,u0,yn,hg,u1,y,u5,j];linarith only[u2,hw,u1,y,t];obtain y|y:=ubS u4 (by decide) 0;obtain t|t:=ubV hb0 (by decide) 0;linarith only[ζ,m,n,d,x,un,ut,uv,yn,hg,u1,y,t];linarith only[ζ,m,n,d,u8,un,av,yn,rb,hg,ie,hw,y,t];obtain t|t:=step53 k 3;rcases h.vCases with l|⟨l,v5,v6,u9,v7,v0⟩;linarith only[ζ,m,n,d,h.b0,h.so,x,u0,ut,yn,hg,hw,u1,l];obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,m,n,d,x,u0,yn,hg,u1,l,u9,v0,j];linarith only[u2,hw,t,l,j];obtain l|l:=ubS u4 (by decide) 1;obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,m,n,d,u8,un,ut,uv,av,yn,hg,t,l,j];linarith only[ζ,m,n,d,u8,un,av,yn,rb,hg,ie,hw,l,j];obtain j|j:=step53 k 4;rcases h.vCases with s|⟨s,v8,v9,v1,y0,v2⟩;linarith only[ζ,m,n,d,h.b0,h.so,x,u0,ut,yn,hg,hw,t,s];linarith only[ζ,m,n,d,x,u0,yn,hg,l,j,s,v1,v2];obtain s|s:=ubS u4 (by decide) 2;linarith only[ζ,m,n,d,u2,x,u0,av,yn,ay,hg,hw,j,s];linarith only[ζ,m,n,d,u2,h.b0,h.so,x,u0,av,yn,ay,hg,hw,s]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.he.2
  have o:=h.pay.pole.1
  have u1:=h.pay.pos
  have u3:=h.q.hv.1
  have u6:=h.q.hv.2
  have u7:=high.w5
  have u8:=h.q.hi
  have v0:=h.q.hc
  have v4:=h.q.hp
  have v8:=high.w2
  have y6:=h.q.ha
  have k7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases h.vCases with t|⟨t,y0,l0,l1,k6,y4⟩
  ·obtain y|y:=ubV hb0 (by decide) 2
   ·obtain j|j:=ubS v4 (by decide) 101;linarith only[m,u3,u6,y6,h.b0,h.so,hg,l,y,j];obtain u0|u0:=step53 w 307;linarith only[ζ,m,u3,y6,h.b0,u1,o,ut,yn,cm,hg,la,l,y,u0];obtain u4|u4:=step53 i 0;obtain d|d:=ubS v4 (by decide) 102;linarith only[m,u3,h.b0,h.so,y,u0,u4,d];linarith only[ζ,m,u8,u3,h.b0,h.so,u1,o,ut,ay,cm,hg,l,y,d];rcases h.ueM high.toHigh53 with ⟨d,y5⟩|d|⟨d,y5,y7,k2⟩|⟨d,y5,y7,k2⟩;rcases h.uCases with s|⟨s,v5,y3,y8,k3⟩;obtain n|n:=h.byT74 0;linarith only[d,s,n];obtain x|x:=step53 k 152;linarith only[u3,u6,h.b0,h.so,u0,x];linarith only[ζ,m,u1,un,yn,ay,cm,hg,l,t,y,u4,n,x];linarith only[ζ,m,u3,u6,h.b0,h.so,u1,um,ay,cm,hg,l,y,d,y3];rcases h.bucket hg with s|⟨s,v5⟩|⟨s,v5⟩|⟨s,v5⟩;obtain n|n:=step53 k 152;linarith only[u3,u6,h.b0,h.so,u0,n];linarith only[ζ,v0,u1,un,ut,yn,ie,l,t,j,u4,d,s,n];linarith only[ζ,m,u3,u6,y6,h.b0,h.so,u1,o,ut,yn,l,y,s,v5];linarith only[u3,u6,y6,h.b0,h.so,hw,l,y,s];linarith only[u3,u6,y6,h.b0,h.so,hw,l,y,s];obtain s|s:=ubS (ubj a) (by decide) 0;linarith only[ay,y5,s];obtain n|n:=step53 r 205;linarith only[u3,u6,h.b0,h.so,hg,l,y,y5,n];linarith only[ζ,m,u3,h.b0,h.so,u1,o,ut,cm,hg,y,u4,s,n];linarith only[ζ,m,u3,u6,h.b0,h.so,o,k7,ut,ay,cm,hg,l,y,y7]
   ·rcases h.bucket hg with j|⟨j,u2⟩|⟨j,u2⟩|⟨j,u2⟩
    ·rcases h.ubv high.toHigh53 with ⟨u0,u9⟩|⟨u0,u9,y1,v6⟩|⟨u0,u9,y1,v6⟩|⟨u0,u9,y1,v6,w0⟩|⟨u0,u9,y1,v6,w0⟩;rcases h.cash67 with u4|⟨u4,v3⟩;linarith only[u0,u4];linarith only[ζ,v0,m,u6,k7,un,ay,lm,l,u7,t,y,j,v3];linarith only[ζ,v0,m,u3,o,ut,yn,l,v8,y,j,u9,y1,v6];rcases h.ueM high.toHigh53 with ⟨u4,v3⟩|u4|⟨u4,v3,y2,v1⟩|⟨u4,v3,y2,v1⟩;linarith only[u0,u4];linarith only[ζ,v0,m,o,ut,yn,lm,l,t,y,j,u9,v6,u4];linarith only[ζ,v0,m,o,ut,ay,l,t,y,j,u9,v3,y2,v1];obtain d|d:=ubS v4 (by decide) 104;obtain s|s:=step53 k 220;obtain n|n:=step53 i 0;obtain x|x:=ubS v4 (by decide) 101;obtain u5|u5:=step53 p 402;linarith only[m,l,u7,t,y,j,v1,n,x,u5];obtain v2|v2:=ubS (ubj a) (by decide) 28;obtain v7|v7:=ubS v4 (by decide) 100;obtain v9|v9:=step53 p 428;linarith only[m,l,u7,t,y,j,v1,n,v7,v9];obtain w1|w1:=step53 a 54;obtain w3|w3:=ubS (ubj a) (by decide) 26;obtain w4|w4:=ubS v4 (by decide) 99;obtain w6|w6:=step53 p 454;linarith only[m,l,u7,t,y,j,v1,n,w4,w6];obtain w7|w7:=step53 a 50;obtain w8|w8:=ubS (ubj a) (by decide) 24;obtain y9|y9:=ubS v4 (by decide) 98;obtain k4|k4:=step53 p 480;linarith only[m,l,u7,t,y,j,v1,n,y9,k4];obtain w9|w9:=step53 k 218;obtain k0|k0:=ubS v4 (by decide) 96;obtain k1|k1:=step53 p 532;linarith only[m,l,u7,t,y,j,v1,n,k0,k1];linarith only[ζ,v0,m,o,ut,ay,l,u7,t,y,j,v1,n,k1];linarith only[ζ,v0,o,ut,ay,l,u7,t,y,j,v1,n,w9,k0];linarith only[ζ,v0,m,u8,o,ut,ay,l,u7,t,j,v1,y9,w9];linarith only[u8,ay,l,t,y,j,u9,s,w8,y9];linarith only[ζ,v0,m,o,ut,l,u7,t,y,j,v1,n,w7,w8];linarith only[ζ,v0,m,u8,o,ut,ay,l,u7,t,y,j,w6,w7];linarith only[u8,ay,l,t,y,j,u9,s,w3,w4];linarith only[ζ,v0,m,o,ut,l,u7,t,y,j,v1,n,w1,w3];linarith only[m,hg,l,u7,n,v7,w1];linarith only[u8,ay,l,t,y,j,u9,s,v2,v7];linarith only[ζ,v0,m,o,ut,l,u7,t,y,j,v1,n,u5,v2];linarith only[ζ,v0,o,ut,ay,l,u7,t,y,j,v1,s,n,x];exact j1 Y2e 0 m t u9 n;obtain n|n:=step53 p 324;linarith only[ζ,v0,m,o,ut,ay,l,u7,t,j,v1,d,s,n];obtain x|x:=step53 a 68;linarith only[ζ,v0,m,u8,o,ut,ay,l,u7,t,j,v1,s,x];linarith only[ζ,v0,m,u8,o,ut,ay,l,u7,t,j,s,n,x];linarith only[ζ,v0,m,o,k7,ut,ay,l,u7,t,y,j,u9,d];linarith only[ζ,v0,u6,o,ut,ay,ie,lm,l,u7,t,y,j,v6];linarith only[ζ,v0,u6,o,ut,ay,ie,lm,l,u7,t,y,j,v6]
    ·linarith only[ζ,m,h.b0,h.so,u1,o,ut,yn,lm,la,l,v8,t,j,u2]
    ·obtain u0|u0:=ubS v4 (by decide) 255
     ·linarith only[m,u3,u6,y6,lm,j,u0]
     ·rcases h.ueM high.toHigh53 with ⟨u4,v3⟩|u4|⟨u4,v3,y2,v1⟩|⟨u4,v3,y2,v1⟩
      ·rcases h.uCases with d|⟨d,y5,y7,k2,l2⟩;obtain s|s:=h.byT74 0;linarith only[u4,d,s];obtain n|n:=ubS (ubj a) (by decide) 0;obtain x|x:=ubV hb0 (by decide) 7;linarith only[ζ,m,u3,u6,h.b0,h.so,u1,un,yn,la,l,j,u2,s,x];obtain u5|u5:=step53 r 512;linarith only[ζ,u8,u3,u1,un,yn,v8,j,u2,u0,s,x,u5];linarith only[ζ,m,u8,u1,un,ay,l,t,j,u2,s,n,x,u5];obtain x|x:=step53 k 512;obtain u5|u5:=step53 i 0;linarith only[ζ,m,u3,h.b0,h.so,u1,un,ya,l,j,u2,s,n,x,u5];obtain v2|v2:=step53 k 511;obtain v7|v7:=ubV hb0 (by decide) 7;linarith only[ζ,m,u3,u6,h.b0,h.so,u1,un,ya,l,j,u2,s,n,v7];linarith only[u3,u6,h.b0,h.so,ie,u0,v2,v7];obtain v7|v7:=step53 r 513;obtain v9|v9:=step53 w 1025;linarith only[ζ,m,u1,un,t,j,u2,u0,s,n,u5,v2,v9];linarith only[u3,u6,ie,lm,l,j,v7,v9];obtain v9|v9:=ubS v4 (by decide) 256;linarith only[m,v7,v9];linarith only[ζ,m,u3,u6,h.b0,h.so,u1,un,ay,l,j,u2,s,x,v9];obtain u5|u5:=ubS v4 (by decide) 256;rcases h.cash67 with v2|⟨v2,k8⟩;linarith only[u4,v2];linarith only[ζ,m,u1,un,ya,lm,l,t,j,u2,n,x,u5,k8];linarith only[ζ,m,u8,h.b0,h.so,u1,un,ay,l,u7,t,j,u2,s,u5];obtain s|s:=ubS v4 (by decide) 256;linarith only[m,u3,u6,lm,j,y7,s];rcases h.cash67 with n|⟨n,k5⟩;linarith only[u4,n];obtain x|x:=step53 T 3;linarith only[ζ,m,u8,u3,h.b0,h.so,ay,l,u7,j,u2,d,s,k5,x];linarith only[ζ,m,u8,h.b0,h.so,u1,um,ay,l,u7,t,j,u2,s,x]
      ·obtain d|d:=ubV hb0 (by decide) 7;linarith only[ζ,m,u3,u6,h.b0,h.so,u1,o,ut,yn,la,l,j,u2,d];rcases h.ubv high.toHigh53 with ⟨s,v5⟩|⟨s,v5,y3,y8⟩|⟨s,v5,y3,y8⟩|⟨s,v5,y3,y8,k3⟩|⟨s,v5,y3,y8,k3⟩;rcases h.uCases with n|⟨n,k5,k9,l3,l4⟩;obtain x|x:=h.byT74 0;linarith only[s,n,x];obtain u5|u5:=step53 r 512;linarith only[ζ,u8,u3,u1,un,yn,v8,j,u2,u0,d,x,u5];linarith only[ζ,m,u8,u1,un,yn,l,t,j,u2,u4,d,x,u5];linarith only[u4,k9];obtain n|n:=step53 r 512;linarith only[ζ,u8,u3,u1,o,ut,yn,v8,j,u2,u0,d,n];linarith only[ζ,m,u8,u1,o,ut,yn,l,t,j,u2,u4,d,n];obtain n|n:=step53 w 1024;linarith only[ζ,u8,u1,o,ut,yn,l,t,j,u2,u0,d,y3,n];linarith only[l,u7,t,j,u0,u4,v5,n];linarith only[u3,ie,lm,l,u4,v5];linarith only[u3,ie,lm,l,u4,v5]
      ·obtain d|d:=ubS (ubj a) (by decide) 0;linarith only[ay,v3,d];obtain s|s:=ubV hb0 (by decide) 7;linarith only[ζ,m,u3,u6,h.b0,h.so,u1,o,ut,l,j,u2,v3,d,s];linarith only[ζ,h.b0,h.so,u1,o,ut,ie,l,t,j,u2,v3,y2,d,s]
      ·obtain d|d:=ubS (ubj a) (by decide) 0;linarith only[ay,v3,d];obtain s|s:=step53 k 512;obtain n|n:=step53 i 0;linarith only[m,u3,h.b0,h.so,l,j,v3,y2,s,n];obtain x|x:=step53 k 511;obtain u5|u5:=ubV hb0 (by decide) 7;linarith only[m,u3,u6,h.b0,h.so,l,j,y2,x,u5];linarith only[u3,u6,h.b0,h.so,ie,u0,x,u5];obtain u5|u5:=step53 r 513;obtain v2|v2:=step53 w 1025;linarith only[ζ,m,u1,o,ut,t,j,u2,u0,d,n,x,v2];linarith only[u3,u6,ie,lm,l,j,u5,v2];obtain v2|v2:=ubS v4 (by decide) 256;linarith only[m,u5,v2];linarith only[ζ,m,u3,u6,h.b0,h.so,u1,o,ut,ay,l,j,u2,s,v2];obtain n|n:=ubS v4 (by decide) 256;obtain x|x:=step53 i 0;linarith only[m,lm,j,v3,n,x];linarith only[ζ,m,u1,o,ut,lm,l,t,j,u2,d,s,n,x];obtain x|x:=step53 w 1026;linarith only[ζ,m,u8,u1,o,ut,ay,l,t,j,u2,s,n,x];linarith only[ζ,m,h.b0,h.so,u1,o,ut,ay,l,u7,t,j,u2,s,x]
    ·linarith only[ζ,m,h.b0,h.so,u1,o,ut,yn,cm,lm,la,l,v8,t,u2]
  ·obtain y|y:=ubV hb0 (by decide) 2;linarith only[ζ,m,u6,h.b0,h.so,u1,o,yn,cm,hg,l,t,y0,y4,y];rcases h.bucket hg with j|⟨j,u2⟩|⟨j,u2⟩|⟨j,u2⟩;rcases h.ubv high.toHigh53 with ⟨u0,u9⟩|⟨u0,u9,y1,v6⟩|⟨u0,u9,y1,v6⟩|⟨u0,u9,y1,v6,w0⟩|⟨u0,u9,y1,v6,w0⟩;linarith only[k6,u0];linarith only[ζ,v0,m,u8,o,yn,l,v8,t,y0,y4,y,j,v6];linarith only[m,u8,v8,t,y0,y1];linarith only[ie,v8,t,y0,u9];linarith only[ie,v8,t,y0,u9];linarith only[ζ,m,u8,h.b0,h.so,u1,o,yn,l,v8,t,y0,y4,j,u2];obtain u0|u0:=ubS v4 (by decide) 256;linarith only[m,u6,l,v8,t,y0,j,u0];linarith only[ζ,m,u8,h.b0,h.so,u1,o,yn,l,t,y0,y4,j,u2,u0];linarith only[ζ,m,u8,h.b0,h.so,u1,o,yn,cm,l,v8,t,y0,y4,u2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofE6463x503tr2

section ProofsLocalPay72PriceProofE6463x227tr3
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
theorem uCgw:EvenRules53 512 ⟨10000003000,9790651988,-9398112841,3384421588,4291782581,-7171101552,-4544333489,0,1409638232,120,139567346,158883565,1883518,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with j|j|j;linarith only[ζ,h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.so,h.pay.pos,l,un,erz,j];linarith only[ζ,h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,l,h.pay.floor,un,erz,az,j];linarith only[ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.pay.pos,l,un,kz,j]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hc
  have m:=h.q.he.2
  have s:=h.pay.pole.1
  have x:=h.pay.pos
  have u0:=h.q.hi
  have u2:=h.q.hv.2
  have u3:=h.q.hv.1
  have u4:=h.q.hp
  have u7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  obtain u1|u1:=step53 k 2;rcases h.vCases with o|⟨o,v0,u5,u6,v1,v2⟩;obtain t|t:=step53 k 0;obtain n|n:=step53 i 0;obtain j|j:=ubV hb0 (by decide) (-1);linarith only[ζ,l,m,u0,h.q.hK,h.b0,h.so,x,s,un,hg,o,j];linarith only[ζ,l,u3,h.b0,h.so,x,s,un,ue,hg,t,n,j];obtain j|j:=step53 k (-1);linarith only[ζ,l,m,u3,u2,h.b0,h.so,x,s,re,un,hg,j];obtain y|y:=ubS u4 (by decide) 0;obtain d|d:=ubV hb0 (by decide) 0;linarith only[ζ,l,m,h.bi,x,s,un,hg,o,n,j,y,d];linarith only[u3,u2,hw,t,d];linarith only[ζ,l,m,u3,u2,h.b0,h.so,x,s,un,hg,t,y];obtain n|n:=ubS u4 (by decide) 0;obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,l,m,u0,h.bi,x,s,un,hg,o,t,n,j];linarith only[u3,u2,hw,u1,j];obtain j|j:=step53 k 1;obtain y|y:=step53 w 3;obtain d|d:=step53 i 0;linarith only[ζ,l,m,u3,h.b0,h.so,x,s,un,hg,n,j,d];linarith only[ζ,l,m,h.bi,x,s,un,hg,o,t,n,y,d];obtain d|d:=step53 r 3;linarith only[ζ,l,m,h.so,x,s,un,hg,hw,o,t,y,d];linarith only[ζ,l,m,u3,h.b0,h.so,x,s,un,hg,hw,j,d];obtain y|y:=ubS u4 (by decide) 1;obtain d|d:=ubV hb0 (by decide) 0;linarith only[ζ,l,m,u0,h.bi,x,s,un,hg,o,j,y,d];linarith only[u3,u2,hw,u1,d];linarith only[ζ,l,m,u3,h.b0,h.so,x,s,un,hg,hw,u1,y];obtain t|t:=ubV hb0 (by decide) 0;obtain n|n:=step53 w (-1);obtain j|j:=step53 k 1;linarith only[ζ,l,m,u0,h.bi,x,s,un,hg,o,u5,u6,j];linarith only[ζ,l,m,u0,h.bi,x,s,un,hg,o,u5,n,j];obtain j|j:=ubS u4 (by decide) 0;linarith only[m,u6,t,n,j];linarith only[ζ,l,m,u2,h.b0,h.so,x,s,un,hg,u1,o,j];linarith only[u2,hw,u1,o,t];obtain o|o:=ubS u4 (by decide) 0;obtain t|t:=ubV hb0 (by decide) 0;linarith only[ζ,l,m,u0,h.bi,x,s,un,uv,hg,u1,o,t];linarith only[ζ,l,m,u2,h.bi,u7,un,uv,av,rb,hg,hw,o,t];obtain t|t:=step53 k 3;rcases h.vCases with n|⟨n,v3,v4,u8,v5,v6⟩;linarith only[ζ,l,m,u0,h.b0,h.so,x,s,un,hg,hw,u1,n];obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,l,m,u0,h.bi,x,s,un,hg,u1,n,u8,j];linarith only[u2,hw,t,n,j];obtain n|n:=ubS u4 (by decide) 1;obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,l,m,u0,h.bi,s,u7,un,uv,av,hg,t,n,j];linarith only[ζ,l,m,u2,h.bi,u7,un,uv,av,rb,hg,hw,n,j];obtain j|j:=step53 k 4;rcases h.vCases with y|⟨y,v7,v8,u9,v9,y0⟩;linarith only[ζ,l,m,u0,h.b0,h.so,x,s,un,hg,hw,t,y];linarith only[ζ,l,m,u0,h.bi,x,s,un,hg,n,j,y,u9];obtain y|y:=ubS u4 (by decide) 2;linarith only[ζ,l,m,u0,h.bi,x,s,un,uv,hg,hw,j,y];linarith only[ζ,l,m,u0,h.b0,h.so,x,s,un,uv,hg,hw,y]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=high.eq
  have u0:=h.pay.pole.1
  have u2:=h.q.hv.1
  have u3:=h.pay.pos
  have u6:=h.q.hv.2
  have u7:=h.q.hi
  have u9:=high.w5
  have v2:=h.q.hc
  have v5:=h.q.hp
  have v7:=high.w2
  have y6:=h.q.ha
  have w0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases h.vCases with n|⟨n,v9,k1,k2,w8,k3⟩
  ·obtain u8|u8:=ubS v5 (by decide) 170
   ·obtain j|j:=ubV hb0 (by decide) 2;linarith only[l,u2,u6,y6,h.b0,h.so,hg,m,u8,j];rcases h.ubv high.toHigh53 with ⟨s,v1⟩|⟨s,v1,y2,y0⟩|⟨s,v1,y2,y0⟩|⟨s,v1,y2,y0,y9⟩|⟨s,v1,y2,y0,y9⟩;rcases h.cash67 with u5|⟨u5,o⟩;exact r0 Y8 0 s u5;linarith only[ζ,l,u2,u6,h.bi,w0,un,cm,hg,m,v7,u8,j,o];linarith only[ζ,l,u2,u6,h.bi,u0,un,cm,m,v7,u8,j,v1,y0];linarith only[l,y6,hg,lm,n,u8,v1];linarith only[u2,u6,hg,ie,lm,m,u8,v1];linarith only[u2,u6,hg,ie,lm,m,u8,v1]
   ·rcases h.bucket hg with j|⟨j,d⟩|⟨j,d⟩|⟨j,d⟩
    ·obtain s|s:=ubV hb0 (by decide) 2;linarith only[ζ,v2,l,u2,y6,h.b0,h.so,u3,u0,un,hg,la,m,s];rcases h.ubv high.toHigh53 with ⟨u5,o⟩|⟨u5,o,v3,v6⟩|⟨u5,o,v3,v6⟩|⟨u5,o,v3,v6,w1⟩|⟨u5,o,v3,v6,w1⟩;rcases h.cash67 with x|⟨x,y7⟩;exact r0 Y8 0 u5 x;obtain y|y:=ubS (ubj a) (by decide) 1;linarith only[ζ,v2,h.bi,w0,un,ay,ie,lm,m,n,u8,j,s,y7,y];obtain t|t:=h.byT74 173;linarith only[ζ,v2,h.bi,w0,un,ya,ie,lm,u9,n,j,s,y7,y,t];linarith only[ζ,v2,l,u6,h.bi,w0,un,ya,lm,u9,n,j,s,y,t];linarith only[ζ,v2,u7,h.bi,u0,un,m,n,u8,j,s,o,v3,v6];rcases h.ueM high.toHigh53 with ⟨x,y7⟩|x|⟨x,y7,w7,v4⟩|⟨x,y7,w7,v4⟩;exact r0 Y8 1 u5 x;linarith only[u7,m,n,u8,j,o,v3,x];linarith only[ζ,v2,h.bi,u0,un,m,n,u8,j,s,o,y7,w7,v4];obtain y|y:=step53 b 0;obtain t|t:=step53 i 0;obtain u4|u4:=ubS (ubj a) (by decide) 69;obtain u1|u1:=step53 r 418;obtain v0|v0:=ubS v5 (by decide) 208;obtain v8|v8:=step53 p 692;linarith only[l,m,u9,n,j,s,v4,t,v0,v8];obtain y3|y3:=ubS (ubj a) (by decide) 67;obtain y1|y1:=ubS v5 (by decide) 207;obtain y8|y8:=step53 p 718;linarith only[l,m,u9,n,j,s,v4,t,y1,y8];obtain y4|y4:=step53 a 132;obtain w3|w3:=ubS (ubj a) (by decide) 65;obtain y5|y5:=ubS v5 (by decide) 206;obtain w4|w4:=step53 p 744;linarith only[l,m,u9,n,j,s,v4,t,y5,w4];obtain w6|w6:=step53 a 128;linarith only[ζ,v2,l,u0,un,m,u9,n,j,s,v4,y,t,w6];linarith only[ζ,v2,l,u7,u0,un,m,u9,n,j,s,y,w4,w6];linarith only[ζ,v2,u7,u0,un,ay,m,n,j,s,o,v4,y,w3,y5];obtain y5|y5:=step53 r 414;linarith only[ya,hg,m,u9,n,o,t,w3,y5];linarith only[ζ,v2,l,u7,u0,un,m,n,j,s,v4,y,y4,y5];linarith only[l,hg,m,u9,t,y1,y4];linarith only[ζ,v2,u7,u0,un,ay,m,n,j,s,o,v4,y,y3,y1];obtain y1|y1:=step53 k 441;linarith only[ya,m,u9,n,j,s,o,t,y3,y1];obtain y8|y8:=step53 p 696;linarith only[l,m,u9,n,j,v4,t,v0,y1,y8];obtain y4|y4:=step53 w 743;linarith only[ζ,v2,l,u7,u0,un,ya,hg,m,n,v4,y,y3,y1,y4];linarith only[l,u9,j,t,v0,y4];linarith only[u7,n,o,u1,v0];linarith only[ζ,v2,l,u7,u0,un,ay,m,n,j,s,v4,y,u4,u1];obtain u1|u1:=step53 k 442;linarith only[ya,m,u9,n,j,s,o,t,u4,u1];linarith only[ζ,v2,l,u7,u0,w0,un,m,u9,n,j,v4,y,u1];exact j1 Y2e 0 l n o t;linarith only[l,h.bi,n,o,y];linarith only[ζ,v2,u6,h.bi,u0,un,ie,m,u9,n,u8,j,s,v6];linarith only[ζ,v2,u6,h.bi,u0,un,ie,m,u9,n,u8,j,s,v6]
    ·linarith only[ζ,l,u7,h.b0,h.so,u3,u0,un,lm,la,m,n,j,d]
    ·obtain s|s:=step53 r 1024
     ·rcases h.ubv high.toHigh53 with ⟨u5,o⟩|⟨u5,o,v3,v6⟩|⟨u5,o,v3,v6⟩|⟨u5,o,v3,v6,w1⟩|⟨u5,o,v3,v6,w1⟩;obtain x|x:=ubS v5 (by decide) 511;linarith only[l,u2,u6,y6,lm,j,x];linarith only[ζ,u2,h.b0,u3,un,ie,lm,la,v7,j,d,s,u5,x];obtain x|x:=ubS v5 (by decide) 511;linarith only[l,u2,u6,y6,lm,j,x];linarith only[ζ,u2,h.b0,u3,u0,un,ie,lm,la,v7,j,d,s,x];obtain x|x:=ubS v5 (by decide) 511;linarith only[l,y6,lm,m,v7,j,o,x];linarith only[u7,n,s,o,x];linarith only[u2,u6,ie,lm,m,j,s,o];linarith only[u2,u6,ie,lm,m,j,s,o]
     ·rcases h.ueM high.toHigh53 with ⟨u5,o⟩|u5|⟨u5,o,v3,v6⟩|⟨u5,o,v3,v6⟩;obtain x|x:=h.byT74 0;obtain y|y:=ubS v5 (by decide) 512;linarith only[l,u2,u6,av,lm,j,u5,x,y];rcases h.cash67 with t|⟨t,w9⟩;exact r0 Y8 0 u5 t;linarith only[ζ,l,u2,h.b0,h.so,m,u9,j,d,u5,o,x,y,w9];obtain y|y:=ubS (ubj a) (by decide) 0;obtain t|t:=ubV hb0 (by decide) 7;linarith only[ζ,l,u2,y6,h.b0,h.so,u3,un,la,m,j,d,x,t];linarith only[ζ,l,u7,h.bi,u3,un,ay,m,n,j,d,s,x,y,t];obtain t|t:=step53 k 1024;obtain u4|u4:=step53 i 0;linarith only[ζ,l,u2,h.b0,h.so,u3,un,ya,m,j,d,x,y,t,u4];obtain u1|u1:=step53 w 2049;obtain v0|v0:=ubV hb0 (by decide) 7;linarith only[ζ,l,u2,h.b0,h.so,u3,un,ya,m,j,d,x,y,u4,v0];linarith only[ζ,l,h.bi,u3,un,n,j,d,s,x,u4,u1,v0];obtain v0|v0:=step53 k 1023;linarith only[u2,u6,h.b0,h.so,u1,v0];obtain v8|v8:=ubS (ubj a) (by decide) 1;linarith only[u2,u6,ay,ie,lm,m,j,u1,v8];obtain y3|y3:=ubS v5 (by decide) 512;linarith only[l,u2,u6,ya,lm,j,v8,y3];linarith only[ζ,l,u2,u6,h.b0,h.so,u3,un,j,d,x,t,y3];obtain u4|u4:=ubS v5 (by decide) 512;rcases h.cash67 with u1|⟨u1,k0⟩;exact r0 Y8 0 u5 u1;linarith only[ζ,l,h.bi,u3,un,ya,lm,m,n,j,d,y,t,u4,k0];obtain u1|u1:=step53 w 2050;linarith only[ζ,l,u7,h.bi,u3,un,n,j,d,x,t,u4,u1];linarith only[ζ,l,h.b0,h.so,u3,un,u9,n,j,d,x,t,u1];obtain x|x:=ubV hb0 (by decide) 7;linarith only[ζ,l,u2,y6,h.b0,h.so,u3,u0,un,la,m,j,d,x];linarith only[ζ,l,u7,h.bi,u3,u0,un,m,n,j,d,s,u5,x];obtain x|x:=ubS (ubj a) (by decide) 0;exact t0 Y9 0 ay o x;obtain y|y:=ubS v5 (by decide) 512;obtain t|t:=ubV hb0 (by decide) 7;linarith only[l,u2,u6,h.b0,h.so,m,j,o,y,t];linarith only[ζ,u2,u6,h.bi,u3,u0,un,j,d,s,o,v3,y,t];linarith only[ζ,l,u7,h.b0,h.so,u3,u0,un,m,n,j,d,v3,y];obtain x|x:=ubS (ubj a) (by decide) 0;exact t0 Y9 0 ay o x;obtain y|y:=step53 k 1024;obtain t|t:=step53 i 0;linarith only[l,u2,h.b0,h.so,m,j,o,v3,y,t];obtain u4|u4:=step53 w 2049;obtain u1|u1:=ubV hb0 (by decide) 7;linarith only[l,u2,h.b0,h.so,m,j,v3,t,u4,u1];linarith only[ζ,l,h.bi,u3,u0,un,n,j,d,s,t,u4,u1];obtain u1|u1:=step53 k 1023;linarith only[u2,u6,h.b0,h.so,u4,u1];obtain v0|v0:=ubS (ubj a) (by decide) 1;linarith only[u2,u6,ay,ie,lm,m,j,u4,v0];obtain v8|v8:=ubS v5 (by decide) 512;linarith only[l,u2,u6,ya,lm,j,v0,v8];linarith only[ζ,l,u2,u6,h.b0,h.so,u3,u0,un,j,d,y,v8];obtain t|t:=ubS v5 (by decide) 512;obtain u4|u4:=step53 b 0;obtain u1|u1:=step53 i 0;linarith only[l,lm,j,o,t,u1];linarith only[ζ,l,u3,u0,un,lm,m,n,j,d,y,t,u4,u1];linarith only[ζ,l,h.bi,u3,u0,un,lm,m,n,j,d,y,t,u4];obtain u4|u4:=step53 w 2050;linarith only[ζ,l,u7,h.so,u3,u0,un,n,j,d,y,t,u4];linarith only[ζ,l,h.b0,h.so,u3,u0,un,u9,n,j,d,y,u4]
    ·linarith only[ζ,l,u7,h.b0,h.so,u3,u0,un,cm,lm,la,m,n,d]
  ·obtain u8|u8:=ubV hb0 (by decide) 2;linarith only[ζ,l,u7,h.b0,h.so,u3,u0,un,cm,hg,m,n,v9,u8];rcases h.bucket hg with j|⟨j,d⟩|⟨j,d⟩|⟨j,d⟩;rcases h.ubv high.toHigh53 with ⟨s,v1⟩|⟨s,v1,y2,y0⟩|⟨s,v1,y2,y0⟩|⟨s,v1,y2,y0,y9⟩|⟨s,v1,y2,y0,y9⟩;exact r0 Y8 1 w8 s;linarith only[ζ,v2,l,u7,h.bi,u0,un,m,v7,n,v9,u8,j,y0];linarith only[l,u7,v7,n,v9,y2];linarith only[ie,v7,n,v9,v1];linarith only[ie,v7,n,v9,v1];linarith only[ζ,l,u7,h.b0,h.so,u3,u0,un,m,v7,n,v9,j,d];obtain s|s:=ubS v5 (by decide) 512;linarith only[l,u6,m,v7,n,v9,j,s];linarith only[ζ,l,u7,h.b0,h.so,u3,u0,un,m,n,v9,j,d,s];linarith only[ζ,l,u7,h.b0,h.so,u3,u0,un,cm,m,v7,n,v9,d]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofE6463x227tr3
