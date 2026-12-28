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
section ProofsStableE6463
namespace ProximityPrize.SubmissionBinaryLower
private abbrev Jv:List FQ.C:=[⟨[QbV,.le WqR Q5,VtK],[1,1,1]⟩]
private theorem Ja:FQ.allOk 2 Jv=true:=by decide +kernel
private abbrev Jw:List FQ.C:=[⟨[Xo,Qb,Qr,QZw,Qa3],[3,2,1,1,2]⟩]
private theorem Je:FQ.allOk 4 Jw=true:=by decide +kernel
private abbrev JA:List FQ.C:=[⟨[Qc3,W0h,ZdH,ZdI,Q2R],[1,2,2,1,1]⟩,⟨[Qk,Xe,QLH,Qr,Zeg],[2,2,2,2,1]⟩,⟨[Qk,Xe,QLH,Wbr,Zeg],[2,2,2,2,1]⟩,⟨[Xe,QLH,Wbr,Qax,Zeg],[2,2,2,(-2),1]⟩]
private theorem Y3:FQ.allOk 5 JA=true:=by decide +kernel
private abbrev JB:List FQ.C:=[⟨[Xo,Qk,Xe,Qw,Qtx,QlY,Wbk],[5,3,3,3,4,1,6]⟩,⟨[Xo,Qk,Xe,Qw,QlY,WwI,ZvO],[5,3,3,3,1,(-4),6]⟩]
private theorem Y6:FQ.allOk 6 JB=true:=by decide +kernel
private abbrev JC:List FQ.C:=[⟨[Xo,Qk,Xe,Wkz,QdO,Zdl,Zve,Qqn],[5,3,3,3,4,1,3,6]⟩,⟨[Qk,Xe,Qgw,QwJ,Qvf,QlW,Q2C,ZSN],[10,4,6,2,5,8,2,10]⟩,⟨[Xo,QkY,Qhj,WP,QlW,Qgt,ZSM,XdU],[7,2,6,3,4,3,6,6]⟩,⟨[Qk,Wkz,QdO,Qew,Zdl,ZRN,VbA,WFX],[3,3,4,3,1,2,3,8]⟩,⟨[Qk,Xe,Qgw,QwJ,Qvf,QlW,WwS,ZSN],[10,6,4,2,5,8,2,10]⟩]
private theorem Y0:FQ.allOk 7 JC=true:=by decide +kernel
private abbrev JD:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,VbK,Zuo],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,VbK,WPm],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Qk9,Wbn],[3,1,3,1,2,2,1]⟩,⟨[Qd4,QEL,Qtp,WP,Qvf,QJn,QhH,QJL],[7,2,6,3,3,4,3,6]⟩]
private theorem Y7:FQ.allOk 8 JD=true:=by decide +kernel
private abbrev JE:List FQ.C:=[⟨[Qd4,Qsn,Qtp,WP,VtD,Voj,W0I,.le QH QFe,VuU,VcS],[42,22,(-11),21,1,1,40,9,2,32]⟩,⟨[Qk,Wbv,Qgw,QDD,QsG,Qvf,Q5S,Q2C,QJL,Xfo],[3,1,3,1,4,2,4,2,4,1]⟩]
private theorem Y8:FQ.allOk 9 JE=true:=by decide +kernel
private abbrev JF:List FQ.C:=[⟨[Wbv,QsG,WP,Qvf,Q5S,QhH,.le (.sub (.sub (.sub ZVO QnK) QAg) Zge) XL,W0I,Q2C,.le Q8 (.k 151),Xfo],[166,126,84,23,252,4,4,114,172,8,166]⟩]
private theorem JI:FQ.allOk 10 JF=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDd2:EvenRules53 64 ⟨2353081449,1076425475,-1210371682,564016062,424499012,-988514474,-567149259,95233252,145784044,540642560,0,150000500,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.hc
  have c8:=h.q.hv.1
  have c9:=h.bi
  have d0:=h.so
  have d1:=h.pay.pole.1
  have d2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with M|M|M;rcases h.ucJ with ⟨K,U⟩|⟨K,U⟩|⟨K,U,V,a1⟩|⟨K,U,V,a1⟩|⟨K,U,V,a1⟩|⟨K,U,V,a1⟩|⟨K,U,V,a1⟩;linarith only[c7,c8,c9,d0,yn,ay,ez,ezr,erz,az,M,K];obtain D|D:=step53 w 0;linarith only[c7,h.q.hi,c8,c9,d1,h.oddLimit,un,yn,ezr,M,D];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[c7,h.q.he.1,c8,h.q.hr,d0,d1,ut,ay,ez,U,D,F];linarith only[c7,c8,h.b0,c9,d0,d1,ut,ay,erz,M,U,F];obtain D|D:=step53 k 0;linarith only[c7,c8,c9,d0,d1,ut,ay,ez,M,U,V,D];obtain F|F:=h.byR74 0;exact jLb fun A=>FQ.f5 Y3 0 d2 M U V F;linarith only[c7,d2,h.q.hi,c8,c9,d0,d1,ut,ay,erz,az,F];obtain D|D:=step53 k 0;linarith only[c7,c8,c9,d0,d1,ut,ay,ez,M,U,V,D];obtain F|F:=h.byR74 0;exact jLb fun A=>FQ.f5 Y3 0 d2 M U V F;linarith only[c7,d2,h.q.hi,c8,c9,d0,d1,ut,ay,erz,az,F];obtain D|D:=step53 k 0;linarith only[c7,c8,c9,d0,d1,ut,ay,ez,M,U,V,D];obtain F|F:=h.byR74 0;exact jLb fun A=>FQ.f5 Y3 0 d2 M U V F;linarith only[c7,d2,h.q.hi,c8,c9,d0,d1,ut,ay,erz,az,F];obtain D|D:=step53 k 0;linarith only[c7,c8,c9,d0,d1,ut,ay,ez,M,U,V,D];obtain F|F:=h.byR74 0;exact jLb fun A=>FQ.f5 Y3 0 d2 M U V F;linarith only[c7,d2,h.q.hi,c8,c9,d0,d1,ut,ay,erz,az,F];obtain D|D:=step53 k 0;linarith only[c7,c8,c9,d0,d1,ut,ay,ez,M,U,V,D];obtain F|F:=h.byR74 0;exact jLb fun A=>FQ.f5 Y3 0 d2 M U V F;linarith only[c7,d2,h.q.hi,c8,c9,d0,d1,ut,ay,erz,az,F];linarith only[c7,c8,h.q.hv.2,c9,un,ut,yn,ay,erz,az,hz.hw,M];linarith only[c7,d2,c8,h.b0,c9,d0,un,ut,yn,kwz,M]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.hc
  have c8:=h.q.he.2
  have d0:=h.q.hi
  have d2:=h.q.hv.1
  have d3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain M|M:=step53 k 2;rcases h.vCases with K|⟨K,U,V,a1,b8,a6⟩;obtain D|D:=step53 k 0;obtain F|F:=ubV hb0 (by decide) 0;obtain I|I:=step53 b 0;obtain J|J:=ubV hb0 (by decide) (-1);linarith only[c7,c8,d0,h.q.hK,h.so,un,ut,yn,hg,K,I,J];linarith only[c7,d0,d2,h.so,un,ut,ue,yn,hg,D,I,J];linarith only[c7,c8,d2,h.bi,h.so,re,un,ut,yn,hg,F,I];exact jLb fun A=>FQ.f5 Y3 1 d2 d3 hw D F;obtain F|F:=h.byR74 0;obtain I|I:=ubV hb0 (by decide) 0;linarith only[c7,c8,d0,h.bi,un,ut,yn,hg,K,D,F,I];exact jLb fun A=>FQ.f5 Y3 2 d2 d3 hw M I;obtain I|I:=step53 k 1;linarith only[c7,c8,d2,d3,h.bi,h.so,un,ut,yn,hg,F,I];linarith only[c7,c8,d0,h.bi,h.so,un,ut,yn,hg,hw,K,I];obtain D|D:=ubV hb0 (by decide) 0;linarith only[c7,c8,d0,h.bi,h.so,h.pay.pole.1,yn,hg,K,V,a6,D];exact jLb fun A=>FQ.f5 Y3 3 d3 hw M K D;obtain K|K:=h.byR74 0;obtain D|D:=ubV hb0 (by decide) 0;linarith only[c7,c8,d0,h.bi,un,ut,uv,yn,hg,M,K,D];linarith only[c7,c8,d3,h.bi,un,ut,uv,yn,hg,hw,K,D];obtain D|D:=step53 k 3;rcases h.vCases with F|⟨F,S,t,a2,a5,a3⟩;linarith only[c7,c8,d0,h.bi,h.so,un,ut,yn,hg,hw,M,F];linarith only[c7,c8,d0,h.bi,h.pay.pole.1,yn,hg,K,D,F,a2,a3];linarith only[c7,c8,d0,h.bi,h.so,un,ut,uv,yn,hg,hw,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.he.2
  have c8:=h.bi
  have c9:=h.pay.pole.1
  have d0:=h.q.hv.1
  have d1:=h.q.hc
  have d2:=h.q.hi
  have d3:=h.so
  have d4:=h.q.hv.2
  have d5:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with M|⟨M,Q,a0,a9,b7,a7⟩
  ·obtain K|K:=ubV hb0 (by decide) 2
   ·obtain D|D:=h.byR74 25;linarith only[c7,d0,d4,c8,un,ut,yn,cm,hg,la,high.eq,K,D];rcases h.bucket hg with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩;linarith only[d1,c7,d2,d0,c8,d3,un,ut,ay,high.eq,K,D,F];linarith only[c7,d0,d4,d3,un,ut,yn,la,hw,high.eq,K,F,S];exact jLb fun A=>FQ.f8 Y7 0 d0 d4 d5 h.b0 d3 hw high.eq K F;exact jLb fun A=>FQ.f8 Y7 1 d0 d4 d5 h.b0 d3 hw high.eq K F
   ·rcases h.bucket hg with D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩
    ·rcases h.ubv high.toHigh53 with ⟨F,S⟩|⟨F,S,t,a2⟩|⟨F,S,t,a2⟩|⟨F,S,t,a2,a5⟩|⟨F,S,t,a2,a5⟩
     ·linarith only[d1,c7,d2,c8,av,yn,ay,lm,high.eq,M,K,D,F]
     ·obtain I|I:=h.byR74 21;obtain J|J:=step53 b 0;obtain N|N:=step53 k 53;linarith only[d1,d5,c9,ut,yn,lm,high.eq,M,K,D,I,J,N];linarith only[d1,d2,d5,c9,ut,yn,high.eq,M,D,t,I,J,N];obtain N|N:=h.byR74 20;exact jLb fun A=>FQ.f6 Y6 0 c7 d0 d4 d5 hg lm N;linarith only[d1,c7,c8,c9,ut,yn,high.eq,M,K,D,S,J,N];linarith only[d1,d2,c8,c9,ut,ay,high.eq,M,K,D,S,t,I]
     ·obtain I|I:=step53 k 53;exact jLb fun A=>FQ.f8 Y7 3 c7 lm high.eq M K D S I;obtain J|J:=step53 r 43;obtain N|N:=step53 p 189;obtain O|O:=step53 w 85;exact jLb fun A=>FQ.f9 Y8 0 c7 hg high.eq M t a2 I J N O;exact jLb fun A=>FQ.f7 Y0 2 c7 lm high.eq M D S J O;obtain O|O:=step53 w 85;linarith only[d1,c7,d2,d5,c8,c9,ut,yn,hg,high.eq,M,I,O];exact jLb fun A=>FQ.f7 Y0 2 c7 lm high.eq M D S J O;obtain N|N:=h.byR74 21;exact jLb fun A=>FQ.f2 Ja 0 c7 J N;obtain O|O:=step53 p 151;obtain B|B:=ubS (ubj a) (by decide) 1;exact jLb fun A=>FQ.f10 JI 0 ay high.eq M K D S a2 I N O B;linarith only[d1,c7,d2,c8,c9,ut,ay,high.eq,high.w5,M,D,I,B];obtain B|B:=ubS (ubj a) (by decide) 1;linarith only[d1,d2,c8,c9,ut,ay,high.eq,M,K,D,S,N,B];linarith only[d1,c7,d2,c8,c9,ut,ay,high.eq,high.w5,M,D,I,B]
     ·obtain I|I:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 Y7 2 d0 ay ie lm high.eq S I;obtain J|J:=h.byR74 21;exact jLb fun A=>FQ.f7 Y0 0 c7 d0 d4 ya hg lm I J;obtain N|N:=step53 p 404;obtain O|O:=step53 k 53;obtain B|B:=ubS (ubj a) (by decide) 1;exact jLb fun A=>FQ.f9 Y8 1 d0 ay ie lm high.eq K D J O B;obtain j|j:=step53 r 44;exact jLb fun A=>FQ.f7 Y0 3 d0 ya hg ie lm J B j;obtain l|l:=step53 b 0;linarith only[d1,c9,ut,ie,high.w5,M,K,D,O,B,j,l];obtain o|o:=step53 k 52;exact jLb fun A=>FQ.f7 Y0 4 d0 d4 ie high.w5 K D j o;linarith only[d1,c7,c8,c9,ut,ay,high.eq,high.w5,M,D,j,l,o];linarith only[d1,h.q.he.1,c8,c9,ut,ay,ie,high.eq,high.w5,M,D,a2,N,O];obtain O|O:=step53 k 53;obtain B|B:=ubS (ubj a) (by decide) 1;exact jLb fun A=>FQ.f9 Y8 1 d0 ay ie lm high.eq K D J O B;obtain j|j:=step53 r 44;exact jLb fun A=>FQ.f7 Y0 3 d0 ya hg ie lm J B j;obtain l|l:=step53 b 0;linarith only[d1,c9,ut,ie,high.w5,M,K,D,O,B,j,l];obtain o|o:=step53 k 52;exact jLb fun A=>FQ.f7 Y0 1 d0 d4 ie high.w5 K D J o;linarith only[d1,c7,c8,c9,ut,ay,high.eq,high.w5,M,D,j,l,o];linarith only[d1,d2,c8,c9,ut,ay,lm,high.eq,M,D,t,J,O]
     ·obtain I|I:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 Y7 2 d0 ay ie lm high.eq S I;obtain J|J:=h.byR74 21;exact jLb fun A=>FQ.f7 Y0 0 c7 d0 d4 ya hg lm I J;obtain N|N:=step53 p 404;obtain O|O:=step53 k 53;obtain B|B:=ubS (ubj a) (by decide) 1;exact jLb fun A=>FQ.f9 Y8 1 d0 ay ie lm high.eq K D J O B;obtain j|j:=step53 r 44;exact jLb fun A=>FQ.f7 Y0 3 d0 ya hg ie lm J B j;obtain l|l:=step53 b 0;linarith only[d1,c9,ut,ie,high.w5,M,K,D,O,B,j,l];obtain o|o:=step53 k 52;exact jLb fun A=>FQ.f7 Y0 4 d0 d4 ie high.w5 K D j o;linarith only[d1,c7,c8,c9,ut,ay,high.eq,high.w5,M,D,j,l,o];linarith only[d1,h.q.he.1,c8,c9,ut,ay,ie,high.eq,high.w5,M,D,a2,N,O];obtain O|O:=step53 k 53;obtain B|B:=ubS (ubj a) (by decide) 1;exact jLb fun A=>FQ.f9 Y8 1 d0 ay ie lm high.eq K D J O B;obtain j|j:=step53 r 44;exact jLb fun A=>FQ.f7 Y0 3 d0 ya hg ie lm J B j;obtain l|l:=step53 b 0;linarith only[d1,c9,ut,ie,high.w5,M,K,D,O,B,j,l];obtain o|o:=step53 k 52;exact jLb fun A=>FQ.f7 Y0 1 d0 d4 ie high.w5 K D J o;linarith only[d1,c7,c8,c9,ut,ay,high.eq,high.w5,M,D,j,l,o];linarith only[d1,d2,c8,c9,ut,ay,lm,high.eq,M,D,t,J,O]
    ·linarith only[c7,d2,c8,d3,un,ut,yn,lm,la,high.eq,M,D,W]
    ·obtain F|F:=step53 w 256;obtain I|I:=h.byR74 63;exact jLb fun A=>FQ.f6 Y6 1 c7 d0 d4 d5 lm D I;obtain J|J:=ubV hb0 (by decide) 7;linarith only[c7,d2,d0,c8,d3,un,ut,yn,la,high.eq,D,W,J];linarith only[d2,c8,d3,un,ut,yn,M,D,W,F,I,J];rcases h.ubv high.toHigh53 with ⟨I,s⟩|⟨I,s,a8,b2⟩|⟨I,s,a8,b2⟩|⟨I,s,a8,b2,b6⟩|⟨I,s,a8,b2,b6⟩;linarith only[c7,d2,c8,d3,av,ay,lm,high.eq,M,D,W,F,I];linarith only[c7,d0,c8,d3,c9,ut,ay,high.eq,D,W,F,s,a8];obtain J|J:=step53 b 0;obtain N|N:=step53 k 128;linarith only[c7,d0,d3,c9,ut,ay,lm,high.eq,D,W,F,J,N];linarith only[c7,d2,c9,ut,ay,lm,high.eq,M,D,W,F,J,N];exact jLb fun A=>FQ.f4 Je 0 c7 c8 M s J;linarith only[d0,d4,c8,d3,c9,ut,ay,ie,lm,high.eq,D,W,s];linarith only[d0,d4,c8,d3,c9,ut,ay,ie,lm,high.eq,D,W,s]
    ·linarith only[c7,d2,c8,d3,un,ut,yn,cm,lm,la,high.eq,M,W]
  ·obtain K|K:=ubV hb0 (by decide) 2;linarith only[c7,d2,c8,d3,c9,yn,cm,hg,high.eq,M,Q,a7,K];rcases h.bucket hg with D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩;linarith only[d1,c7,d2,c8,c9,yn,high.eq,high.w2,M,Q,a7,K,D];linarith only[c7,d2,c8,d3,c9,yn,high.eq,high.w2,M,Q,a7,D,W];linarith only[c7,d2,c8,d3,c9,yn,high.eq,high.w2,M,Q,a7,D,W];linarith only[c7,d2,c8,d3,c9,yn,cm,high.eq,high.w2,M,Q,a7,W]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsStableE6463

section ProofsStableE3263
namespace ProximityPrize.SubmissionBinaryLower
private def Yi:FQ.R:=.le (.mul 32 QBs) XKw
private def Yj:FQ.R:=.le QH Wk5
private def Yk:FQ.R:=.le WQe Q5
private def Yh:FQ.R:=.le Q0e Zyj
private def Yl:FQ.R:=.le QH Q6X
private abbrev Jh:List FQ.C:=[⟨[XM,WP,Qgx],[1,1,1]⟩,⟨[QbV,Vr6,XF4],[1,1,1]⟩,⟨[QbV,.le WfS Q5,.le WN (.mul 2 QkT)],[1,1,1]⟩,⟨[QJI,.le QAh WN,Qmn],[1,1,1]⟩]
private theorem Y4:FQ.allOk 2 Jh=true:=by decide +kernel
private abbrev Ji:List FQ.C:=[⟨[.le WxO QI,Vuq,.le Q5 QCE,.le WRa ZUO],[2,2,2,1]⟩]
private theorem Jd:FQ.allOk 3 Ji=true:=by decide +kernel
private abbrev Jm:List FQ.C:=[⟨[Xo,Qb,QZw,Qr,Qa3],[3,2,1,1,2]⟩]
private theorem Jf:FQ.allOk 4 Jm=true:=by decide +kernel
private abbrev Jo:List FQ.C:=[⟨[Qc3,W0h,ZdH,ZdI,Q2R],[1,2,2,1,1]⟩,⟨[Qk,Xe,QLH,Wbr,Yi],[2,2,2,2,1]⟩,⟨[Xe,QLH,Wbr,Qax,Yi],[2,2,2,(-2),1]⟩,⟨[Xe,QLH,XfE,Qax,Yi],[2,2,2,(-2),1]⟩]
private theorem Y5:FQ.allOk 5 Jo=true:=by decide +kernel
private abbrev Jp:List FQ.C:=[⟨[Qk,Zei,ZeJ,Qgw,We,ZeG,.le (.mul 32 Wbz) WGG],[12,2,12,12,10,22,7]⟩,⟨[Xo,Qk,Xe,Qw,QlY,ZQy,Xff],[5,3,3,3,1,(-4),6]⟩,⟨[Xo,Qw,QwE,QlY,Qgt,WP,Xfe],[19,6,8,2,3,3,12]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[WkI,QK4,Wkq,QY9,Wxv,Yk,XF4],[2,1,1,2,2,4,1]⟩,⟨[Qk,WkI,QK4,Wkq,QY9,Wxv,VbD],[4,2,1,1,2,2,3]⟩,⟨[Qew,Qdm,Qk9,Qax,Vd],[1,1,1,(-5),1]⟩,⟨[Qj,QwE,QRv,Zvy,XdK,.le QI QFb,Yh],[1,2,(-1),1,2,1,1]⟩,⟨[Qj,QwE,QRv,Zvy,XdK,Yl,Yh],[2,4,(-2),2,2,2,1]⟩,⟨[Qj,QwE,QRv,Zvy,Yl,Yk,Yh],[2,4,(-2),2,2,2,1]⟩,⟨[Qk,Xe,Qew,Wxl,QY9,W0H,Vul],[5,3,2,1,4,5,4]⟩]
private theorem YY:FQ.allOk 6 Jp=true:=by decide +kernel
private abbrev Jq:List FQ.C:=[⟨[We,Qj,Qp,Qk,QcZ,.le Q3n (.mul 32 Qn),VaC,WPI],[2,7,3,1,1,1,3,2]⟩,⟨[Qk,Xe,QjP,Qew,QkY,Qhj,Qk9,Xfe],[6,4,2,2,2,3,3,3]⟩,⟨[Qk,Xe,Qgw,QwJ,VnA,QZa,XGu,Zea],[10,4,6,2,2,8,10,5]⟩,⟨[Qk,QjP,Qew,QkY,Qhj,Qk9,XFz,VcA],[6,2,6,2,3,3,1,4]⟩,⟨[Qk,Xe,Qgw,QwJ,QZa,VcA,Vs3,Zea],[10,4,6,2,8,10,2,5]⟩,⟨[Qk,Xe,Qew,QkY,Qhj,W0y,Zuz,Vo0],[3,2,1,1,3,2,3,3]⟩]
private theorem Y2:FQ.allOk 7 Jq=true:=by decide +kernel
private abbrev Jr:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,Xew,ZQF],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,Xew,XeN],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[Qa,QWQ,Qsj,Qgt,Qll,WP,XFz,QHO,Wbn],[8,6,3,1,3,4,9,6,6]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Qk9,Wbn],[3,1,3,1,2,2,1]⟩]
private theorem Jb:FQ.allOk 8 Jr=true:=by decide +kernel
private abbrev Js:List FQ.C:=[⟨[We,Qa,Qj,Qk,QcZ,Q6i,Qmo,Wxq,Vph,Zvk],[10,1,7,3,3,8,(-4),5,1,3]⟩,⟨[Qj,Qp,Qk,QcZ,Q6i,Qnk,Qmo,WPu,QNt,Zvk],[14,4,2,2,4,2,(-2),2,2,1]⟩,⟨[Qj,Qp,Qk,QcZ,Q6i,Qnk,Qmo,WPu,Vo5,Zvk],[14,4,2,2,4,2,(-2),2,2,1]⟩]
private theorem Y9:FQ.allOk 9 Js=true:=by decide +kernel
private abbrev Jt:List FQ.C:=[⟨[Qj,Qp,Qk,QcZ,WkM,Qoa,Qnk,QZb,WPu,Zet,Zvk],[21,4,3,3,1,8,5,(-4),5,1,3]⟩,⟨[Qj,Qk,QcZ,WkM,Qnk,QZb,QPe,.le Xgy QF,Vo5,.le Xij WD,Vua],[7,1,1,3,3,3,6,4,2,3,3]⟩,⟨[Qj,Qp,Qk,QcZ,ZvV,Qnk,QZb,WPu,Zup,Zvf,Yj],[21,8,3,3,1,1,(-2),1,(-4),1,6]⟩]
private theorem Jc:FQ.allOk 10 Jt=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDd1:EvenRules53 32 ⟨157439337,28708200,-185136344,60427665,39249377,-99676442,-56097491,9602809,12518540,87817156,0,150000500,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.hc
  have c8:=h.bi
  have c9:=h.pay.pole.1
  have d0:=h.q.hv.1
  have d1:=h.so
  have d2:=h.q.he.2
  have d3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with M|M|M
  ·rcases h.ucJ with ⟨K,U⟩|⟨K,U⟩|⟨K,U,V,a1⟩|⟨K,U,V,a1⟩|⟨K,U,V,a1⟩|⟨K,U,V,a1⟩|⟨K,U,V,a1⟩
   ·linarith only[c7,d0,c8,d1,re,yn,ez,ezr,erz,M,K]
   ·obtain D|D:=step53 r 0;obtain F|F:=step53 k (-1);linarith only[c7,h.q.he.1,d0,h.q.hr,d1,c9,ut,ay,ez,M,U,F];linarith only[c7,h.q.hi,c8,c9,re,un,yn,ezr,M,D,F];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[c7,d2,c8,c9,un,ay,ezr,erz,M,U,D,F];obtain I|I:=step53 e 0;obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f2 Y4 0 D I J;linarith only[c7,d0,d3,c8,d1,c9,ut,ay,M,U,I,J];linarith only[c7,d0,c8,c9,ut,ay,ez,erz,M,U,F,I]
   ·obtain D|D:=step53 k 0
    ·linarith only[c7,d0,c8,d1,c9,ut,ay,ez,M,U,V,D]
    ·rcases h.vCases with F|⟨F,S,t,a2,a5,a3⟩
     ·obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f5 Y5 0 d2 M U V I;obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[c7,c8,c9,ut,ay,az,M,V,D,F,I,J];linarith only[c7,d2,d0,c8,d1,c9,ut,ez,erz,D,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[c7,d3,c8,c9,yn,kz,F,a3,ve,vr,vw]
   ·obtain D|D:=step53 k 0
    ·linarith only[c7,d0,c8,d1,c9,ut,ay,ez,M,U,V,D]
    ·rcases h.vCases with F|⟨F,S,t,a2,a5,a3⟩
     ·obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f5 Y5 0 d2 M U V I;obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[c7,c8,c9,ut,ay,az,M,V,D,F,I,J];linarith only[c7,d2,d0,c8,d1,c9,ut,ez,erz,D,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[c7,d3,c8,c9,yn,kz,F,a3,ve,vr,vw]
   ·obtain D|D:=step53 k 0
    ·linarith only[c7,d0,c8,d1,c9,ut,ay,ez,M,U,V,D]
    ·rcases h.vCases with F|⟨F,S,t,a2,a5,a3⟩
     ·obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f5 Y5 0 d2 M U V I;obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[c7,c8,c9,ut,ay,az,M,V,D,F,I,J];linarith only[c7,d2,d0,c8,d1,c9,ut,ez,erz,D,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[c7,d3,c8,c9,yn,kz,F,a3,ve,vr,vw]
   ·obtain D|D:=step53 k 0
    ·linarith only[c7,d0,c8,d1,c9,ut,ay,ez,M,U,V,D]
    ·rcases h.vCases with F|⟨F,S,t,a2,a5,a3⟩
     ·obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f5 Y5 0 d2 M U V I;obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[c7,c8,c9,ut,ay,az,M,V,D,F,I,J];linarith only[c7,d2,d0,c8,d1,c9,ut,ez,erz,D,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[c7,d3,c8,c9,yn,kz,F,a3,ve,vr,vw]
   ·obtain D|D:=step53 k 0
    ·linarith only[c7,d0,c8,d1,c9,ut,ay,ez,M,U,V,D]
    ·rcases h.vCases with F|⟨F,S,t,a2,a5,a3⟩
     ·obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f5 Y5 0 d2 M U V I;obtain J|J:=ubS (ubj a) (by decide) 1;linarith only[c7,c8,c9,ut,ay,az,M,V,D,F,I,J];linarith only[c7,d2,d0,c8,d1,c9,ut,ez,erz,D,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[c7,d3,c8,c9,yn,kz,F,a3,ve,vr,vw]
  ·linarith only[c7,h.q.he.1,d0,d3,c8,un,ut,yn,ay,erz,az,M]
  ·linarith only[c7,d2,d0,c8,d1,un,ut,yn,ez,kwz,M]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.hc
  have c8:=h.bi
  have c9:=h.q.he.2
  have d0:=h.q.hv.2
  have d2:=h.q.hi
  have d3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain M|M:=step53 k 2;rcases h.vCases with K|⟨K,U,V,a1,b8,a6⟩;obtain D|D:=ubV hb0 (by decide) 0;obtain F|F:=step53 w 1;obtain I|I:=step53 k (-1);obtain J|J:=ubV hb0 (by decide) (-1);linarith only[c7,c9,d0,h.q.hK,c8,h.so,un,ut,yn,hg,K,J];exact jLb fun A=>FQ.f6 YY 0 h.q.hv.1 h.q.hs re ie F I J;obtain J|J:=step53 b 0;linarith only[c7,d2,h.so,re,un,ut,yn,hg,hw,K,I,J];linarith only[c7,c8,re,un,ut,yn,hg,ie,K,F,I,J];obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f7 Y2 0 c9 h.q.hv.1 d0 h.b0 h.so D F I;linarith only[c7,h.q.hv.1,d0,c8,h.so,un,ut,yn,hg,ie,D,I];exact jLb fun A=>FQ.f5 Y5 1 h.q.hv.1 d0 hw M D;obtain D|D:=ubV hb0 (by decide) 0;obtain F|F:=step53 w (-1);obtain I|I:=step53 k 1;linarith only[c7,c9,d2,c8,d3,yn,hg,K,V,a1,a6,I];linarith only[c7,c9,d2,c8,d3,yn,hg,K,V,a6,F,I];linarith only[c7,c9,d0,c8,h.so,d3,yn,hg,K,a6,D,F];exact jLb fun A=>FQ.f5 Y5 2 d0 hw M K D;obtain K|K:=h.byR74 0;obtain D|D:=ubV hb0 (by decide) 0;linarith only[c7,c9,d2,c8,un,ut,uv,yn,hg,M,K,D];linarith only[c7,c9,d0,c8,un,ut,uv,yn,hg,hw,K,D];obtain D|D:=step53 k 3;rcases h.vCases with F|⟨F,S,t,a2,a5,a3⟩;linarith only[c7,c9,d0,c8,h.so,un,ut,yn,hg,hw,M,F];obtain I|I:=ubV hb0 (by decide) 0;linarith only[c7,c9,d2,c8,d3,yn,hg,M,F,a2,a3,I];exact jLb fun A=>FQ.f5 Y5 3 d0 hw D F I;obtain F|F:=h.byR74 1;obtain I|I:=ubV hb0 (by decide) 0;linarith only[c7,c9,d2,c8,un,ut,uv,yn,hg,D,F,I];linarith only[c7,c9,d0,c8,un,ut,uv,yn,hg,hw,F,I];obtain I|I:=step53 k 4;rcases h.vCases with J|⟨J,b1,c1,b3,c2,b4⟩;linarith only[c7,c9,d0,c8,h.so,un,ut,yn,hg,hw,D,J];linarith only[c7,d2,c8,d3,yn,hg,ie,F,I,J,b3,b4];linarith only[c7,c9,d0,c8,h.so,un,ut,uv,yn,hg,hw,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.hv.1
  have c8:=h.q.hv.2
  have c9:=h.so
  have d0:=h.pay.pole.1
  have d1:=h.bi
  have d2:=h.q.he.2
  have d3:=h.q.hc
  have d4:=h.b0
  have d5:=h.q.hi
  have d6:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.ubv high.toHigh53 with ⟨M,Q⟩|⟨M,Q,a0,a9⟩|⟨M,Q,a0,a9⟩|⟨M,Q,a0,a9,b7⟩|⟨M,Q,a0,a9,b7⟩
  ·linarith only[c7,c8,d1,c9,av,ay,cm,hg,ie,lm,la,high.eq,M]
  ·obtain K|K:=ubV hb0 (by decide) 2;obtain D|D:=h.byR74 12;linarith only[d2,c7,c8,h.q.ha,d0,ut,yn,cm,hg,la,high.eq,K,D];rcases h.bucket hg with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩;linarith only[d3,c7,c8,d1,c9,d0,ut,ay,ie,high.eq,K,D,F];linarith only[c7,c8,c9,d0,ut,yn,ie,la,hw,high.eq,K,F,S];exact jLb fun A=>FQ.f8 Jb 0 c7 c8 h.q.ha d4 c9 hw high.eq K F;exact jLb fun A=>FQ.f8 Jb 1 c7 c8 h.q.ha d4 c9 hw high.eq K F;rcases h.bucket hg with D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩;linarith only[d3,c8,d1,d0,ut,yn,ie,high.eq,high.w2,Q,a0,K,D];linarith only[c8,d1,c9,d0,ut,yn,ie,la,high.eq,Q,a0,D,W];obtain F|F:=h.byR74 31;exact jLb fun A=>FQ.f6 YY 1 d2 c7 c8 h.q.ha lm D F;rcases h.vCases with I|⟨I,s,a8,b2,b6,b9⟩;obtain J|J:=ubS (ubj a) (by decide) 0;obtain N|N:=step53 r 64;linarith only[c7,d1,d0,ut,yn,ie,lm,la,high.w2,D,W,F,N];obtain O|O:=ubV hb0 (by decide) 7;linarith only[c7,c8,d1,c9,d0,ut,yn,ie,la,high.eq,D,W,O];linarith only[d2,d5,d1,d0,ut,ay,high.eq,D,W,I,J,N,O];obtain N|N:=step53 k 63;linarith only[d2,c7,c8,d1,c9,d0,ut,ya,high.eq,D,W,J,N];linarith only[d1,d0,ut,ya,high.eq,Q,a0,D,W,F,I,J,N];linarith only[d2,c8,d1,c9,d0,yn,high.eq,high.w2,D,W,I,s,b9];linarith only[c7,c8,d1,c9,d0,ut,yn,cm,ie,la,high.eq,a0,W]
  ·rcases h.vCases with K|⟨K,U,V,a1,b8,a6⟩;obtain D|D:=step53 b 0;obtain F|F:=h.byR74 10;exact jLb fun A=>FQ.f6 YY 2 d2 h.q.ha hg lm Q K F;rcases h.bucket hg with I|⟨I,s⟩|⟨I,s⟩|⟨I,s⟩;obtain J|J:=step53 a 2;obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 Jb 2 d5 ay high.eq Q a0 K F I N;obtain O|O:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 Y9 0 d2 d5 c7 d4 c9 hg high.eq a0 J O;linarith only[d3,d5,d0,ut,high.eq,Q,K,D,F,I,J,N,O];obtain N|N:=ubV hb0 (by decide) 2;linarith only[d3,d2,d5,c7,c9,d0,ut,ay,hg,high.eq,a0,D,N];linarith only[d3,d5,d0,ut,ay,lm,high.eq,Q,K,D,I,J,N];linarith only[d5,c9,d0,ut,yn,lm,la,high.eq,Q,K,D,I,s];linarith only[d5,c9,d0,ut,yn,lm,la,high.eq,Q,K,D,I,s];linarith only[d5,c9,d0,ut,yn,cm,lm,la,high.eq,Q,K,D,s];exact jLb fun A=>FQ.f4 Jf 0 d2 d1 Q K D;exact jLb fun A=>FQ.f6 YY 3 d2 d5 high.w2 a0 K U
  ·obtain K|K:=h.byR74 10;exact jLb fun A=>FQ.f7 Y2 1 c7 c8 hg ie lm high.eq Q K;rcases h.bucket hg with D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩;obtain F|F:=ubS (ubj a) (by decide) 1;rcases h.vCases with I|⟨I,s,a8,b2,b6,b9⟩;obtain J|J:=step53 k 21;obtain N|N:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f10 Jc 0 c7 c8 d4 c9 ay hg ie high.eq Q F N;exact jLb fun A=>FQ.f7 Y2 2 c7 c8 ie high.w5 K D J N;obtain N|N:=step53 r 22;exact jLb fun A=>FQ.f7 Y2 3 c7 hg ie lm high.eq Q K N;obtain O|O:=h.byR74 11;exact jLb fun A=>FQ.f6 YY 4 ay high.eq Q D F N O;exact jLb fun A=>FQ.f6 YY 5 d6 ay high.eq Q D F O;exact jLb fun A=>FQ.f6 YY 6 ie high.w2 Q I s;obtain I|I:=step53 k 21;obtain J|J:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 Y9 1 c7 c8 d4 c9 hg ie high.eq Q I J;exact jLb fun A=>FQ.f7 Y2 2 c7 c8 ie high.w5 K D I J;rcases h.vCases with J|⟨J,b1,c1,b3,c2,b4⟩;obtain N|N:=step53 r 23;obtain O|O:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f6 YY 7 d6 hg high.eq Q I N O;linarith only[d3,c8,d1,d0,ut,ya,ie,lm,high.w5,D,F,J,O];obtain O|O:=h.byR74 11;exact jLb fun A=>FQ.f2 Y4 1 d2 N O;obtain B|B:=step53 w 46;obtain j|j:=step53 k 22;obtain l|l:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f6 YY 8 d6 hg high.eq Q I B l;exact jLb fun A=>FQ.f3 Jd 0 N B j l;obtain l|l:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f6 YY 9 d6 hg high.eq Q B j l;linarith only[d3,d1,d0,ut,ay,ie,high.eq,high.w5,D,J,O,B,l];obtain j|j:=step53 k 22;obtain l|l:=step53 r 25;exact jLb fun A=>FQ.f6 YY 10 c7 c8 ie high.w5 D B l;obtain o|o:=h.byR74 12;exact jLb fun A=>FQ.f2 Y4 2 d2 l o;obtain a4|a4:=ubS (ubj a) (by decide) 4;exact jLb fun A=>FQ.f10 Jc 1 c7 d4 c9 ay ie high.eq D B j o a4;obtain b5|b5:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 Y9 2 c7 c8 d4 c9 hg ie high.eq Q j b5;exact jLb fun A=>FQ.f7 Y2 4 c7 c8 ie high.w5 D j o b5;obtain l|l:=step53 r 25;exact jLb fun A=>FQ.f6 YY 10 c7 c8 ie high.w5 D B l;obtain o|o:=h.byR74 12;exact jLb fun A=>FQ.f2 Y4 2 d2 l o;obtain a4|a4:=ubV hb0 (by decide) 2;linarith only[d3,c7,c8,c9,d0,ut,ay,hg,ie,hw,high.eq,Q,a4];linarith only[d3,c8,d1,d0,ut,ay,ie,high.eq,high.w5,D,J,o,a4];exact jLb fun A=>FQ.f2 Y4 3 ya F b1;linarith only[c7,c8,d1,c9,d0,ut,ay,ie,lm,high.eq,Q,D,W];obtain F|F:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 Jb 3 c7 ay ie lm high.eq Q F;obtain I|I:=step53 k 63;exact jLb fun A=>FQ.f10 Jc 2 c7 c8 d4 c9 ya ie high.eq Q D F I;rcases h.vCases with J|⟨J,b1,c1,b3,c2,b4⟩;obtain N|N:=step53 w 129;linarith only[d1,c9,d0,ut,ya,ie,high.eq,Q,D,W,F,J,N];obtain O|O:=step53 r 65;exact jLb fun A=>FQ.f7 Y2 5 c7 c8 ie lm high.eq D N O;linarith only[d2,c8,d1,c9,d0,ut,ay,high.eq,high.w5,D,W,J,O];exact jLb fun A=>FQ.f6 YY 6 ie high.w2 Q J b1;linarith only[c7,c8,d1,c9,d0,ut,ay,cm,ie,lm,high.eq,Q,W]
  ·obtain K|K:=h.byR74 10;exact jLb fun A=>FQ.f7 Y2 1 c7 c8 hg ie lm high.eq Q K;rcases h.bucket hg with D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩;obtain F|F:=ubS (ubj a) (by decide) 1;rcases h.vCases with I|⟨I,s,a8,b2,b6,b9⟩;obtain J|J:=step53 k 21;obtain N|N:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f10 Jc 0 c7 c8 d4 c9 ay hg ie high.eq Q F N;exact jLb fun A=>FQ.f7 Y2 2 c7 c8 ie high.w5 K D J N;obtain N|N:=step53 r 22;exact jLb fun A=>FQ.f7 Y2 3 c7 hg ie lm high.eq Q K N;obtain O|O:=h.byR74 11;exact jLb fun A=>FQ.f6 YY 4 ay high.eq Q D F N O;exact jLb fun A=>FQ.f6 YY 5 d6 ay high.eq Q D F O;exact jLb fun A=>FQ.f6 YY 6 ie high.w2 Q I s;obtain I|I:=step53 k 21;obtain J|J:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 Y9 1 c7 c8 d4 c9 hg ie high.eq Q I J;exact jLb fun A=>FQ.f7 Y2 2 c7 c8 ie high.w5 K D I J;rcases h.vCases with J|⟨J,b1,c1,b3,c2,b4⟩;obtain N|N:=step53 r 23;obtain O|O:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f6 YY 7 d6 hg high.eq Q I N O;linarith only[d3,c8,d1,d0,ut,ya,ie,lm,high.w5,D,F,J,O];obtain O|O:=h.byR74 11;exact jLb fun A=>FQ.f2 Y4 1 d2 N O;obtain B|B:=step53 w 46;obtain j|j:=step53 k 22;obtain l|l:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f6 YY 8 d6 hg high.eq Q I B l;exact jLb fun A=>FQ.f3 Jd 0 N B j l;obtain l|l:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f6 YY 9 d6 hg high.eq Q B j l;linarith only[d3,d1,d0,ut,ay,ie,high.eq,high.w5,D,J,O,B,l];obtain j|j:=step53 k 22;obtain l|l:=step53 r 25;exact jLb fun A=>FQ.f6 YY 10 c7 c8 ie high.w5 D B l;obtain o|o:=h.byR74 12;exact jLb fun A=>FQ.f2 Y4 2 d2 l o;obtain a4|a4:=ubS (ubj a) (by decide) 4;exact jLb fun A=>FQ.f10 Jc 1 c7 d4 c9 ay ie high.eq D B j o a4;obtain b5|b5:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 Y9 2 c7 c8 d4 c9 hg ie high.eq Q j b5;exact jLb fun A=>FQ.f7 Y2 4 c7 c8 ie high.w5 D j o b5;obtain l|l:=step53 r 25;exact jLb fun A=>FQ.f6 YY 10 c7 c8 ie high.w5 D B l;obtain o|o:=h.byR74 12;exact jLb fun A=>FQ.f2 Y4 2 d2 l o;obtain a4|a4:=ubV hb0 (by decide) 2;linarith only[d3,c7,c8,c9,d0,ut,ay,hg,ie,hw,high.eq,Q,a4];linarith only[d3,c8,d1,d0,ut,ay,ie,high.eq,high.w5,D,J,o,a4];exact jLb fun A=>FQ.f2 Y4 3 ya F b1;linarith only[c7,c8,d1,c9,d0,ut,ay,ie,lm,high.eq,Q,D,W];obtain F|F:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 Jb 3 c7 ay ie lm high.eq Q F;obtain I|I:=step53 k 63;exact jLb fun A=>FQ.f10 Jc 2 c7 c8 d4 c9 ya ie high.eq Q D F I;rcases h.vCases with J|⟨J,b1,c1,b3,c2,b4⟩;obtain N|N:=step53 w 129;linarith only[d1,c9,d0,ut,ya,ie,high.eq,Q,D,W,F,J,N];obtain O|O:=step53 r 65;exact jLb fun A=>FQ.f7 Y2 5 c7 c8 ie lm high.eq D N O;linarith only[d2,c8,d1,c9,d0,ut,ay,high.eq,high.w5,D,W,J,O];exact jLb fun A=>FQ.f6 YY 6 ie high.w2 Q J b1;linarith only[c7,c8,d1,c9,d0,ut,ay,cm,ie,lm,high.eq,Q,W]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsStableE3263
