import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
open ProximityPrize.SubmissionBinaryLower.JCells73
set_option linter.all false
set_option Elab.async false
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
section ProofsLocalE64Small72
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem betterE64x72:EvenRules53 64 ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with K|K|K;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,erz,K];linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ez,erz,az,K];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,kwz,K]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with K|K
  ·rcases splitGap53 h.q.hp (by decide) (25) with D|D;rcases step53 k (37) with F|F;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,la,high.eq,F];linarith only[h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,un,yn,ya,cm,hg,la,high.eq,K,D,F];rcases h.highCash64 high.toHigh53 with ⟨F,a2⟩|F|⟨F,a2,b2,b3⟩|⟨F,a2,b2,b3⟩;rcases splitGap53 h.modT (by decide) (0) with S|S;linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,cm,hg,high.eq,K,F,S];rcases step53 k (38) with J|J;linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,cm,hg,ie,D,S,J];rcases h.vCases with I|⟨I,a0,a9,t,b7,c0⟩;linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,cm,hg,K,S,J,I];linarith only[F,b7];rcases h.bucket hg with S|⟨S,M⟩|⟨S,M⟩|⟨S,M⟩;rcases step53 k (38) with J|J;linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,hg,ie,D,J];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ie,high.eq,K,D,F,S,J];linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,la,hw,high.eq,K,S,M];linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,K,S];linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,K,S];rcases splitGap53 (remAeps73 a) (by decide) (0) with S|S;linarith only[ay,a2,S];rcases step53 r (52) with J|J;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,K,D,a2,J];rcases splitGap53 h.q.hp (by decide) (26) with I|I;linarith only[h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,K,J,I];linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,K,I];linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,cm,hg,high.eq,K,b2]
  ·rcases h.bucket hg with D|⟨D,a3⟩|⟨D,a3⟩|⟨D,a3⟩
   ·rcases h.vCases with F|⟨F,a2,b2,b3,b6,b8⟩
    ·rcases h.mains60 high.toHigh53 with ⟨S,M⟩|⟨S,M,o,B⟩|⟨S,M,o,B⟩|⟨S,M,o,B,b1⟩|⟨S,M,o,B,b1⟩
     ·rcases h.cash67 with J|⟨J,U⟩;linarith only[S,J];rcases splitGap53 (remAeps73 a) (by decide) (1) with I|I;rcases step53 k (53) with O|O;rcases step53 e (0) with Q|Q;linarith only[h.q.hv.1,ie,lm,high.eq,K,D,O,Q];rcases splitGap53 h.modT (by decide) (24) with N|N;rcases splitGap53 h.q.hp (by decide) (21) with V|V;linarith only[h.q.hc,h.q.hv.2,h.bi,un,lm,high.eq,K,D,F,U,Q,N,V];linarith only[ay,high.eq,K,D,I,O,Q,V];rcases splitGap53 h.q.hp (by decide) (21) with V|V;linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,un,lm,high.eq,K,D,F,Q,N,V];linarith only[ay,high.eq,K,D,I,O,Q,V];rcases splitGap53 h.modT (by decide) (22) with Q|Q;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,D,F,U,I,O,Q];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,D,F,I,O,Q];rcases splitGap53 h.q.hp (by decide) (22) with O|O;rcases splitGap53 h.modT (by decide) (22) with Q|Q;rcases step53 r (44) with N|N;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,I,N];linarith only[h.q.hc,h.bi,un,ie,high.eq,high.w5,K,D,F,U,O,Q,N];rcases step53 r (44) with N|N;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,I,N];rcases splitGap53 h.modT (by decide) (24) with V|V;linarith only[h.q.hc,h.bi,un,ie,high.eq,high.w5,K,D,F,U,O,N,V];linarith only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,K,D,F,O,N,V];rcases step53 p (47) with Q|Q;rcases step53 a (6) with N|N;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,K,D,U,O,Q,N];rcases step53 T (83) with V|V;linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,K,D,U,Q,N,V];rcases step53 k (53) with W|W;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,K,D,O,W];linarith only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,D,F,U,Q,V,W];rcases step53 k (53) with N|N;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,K,D,O,N];rcases splitGap53 h.modT (by decide) (21) with V|V;rcases step53 p (48) with W|W;rcases splitGap53 (remAeps73 a) (by decide) (4) with j|j;linarith only[h.q.he.1,h.pay.floor,un,ay,high.eq,high.w5,D,U,N,V,W,j];rcases step53 T (83) with s|s;linarith only[h.q.he.1,h.q.hv.1,un,ie,high.eq,high.w5,K,D,U,N,W,s];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ya,high.eq,high.w5,D,F,Q,N,j,s];rcases step53 r (47) with j|j;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,high.w5,D,F,U,N,V,j];rcases splitGap53 (remAeps73 a) (by decide) (4) with s|s;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,K,D,F,U,V,j,s];rcases step53 T (83) with a4|a4;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,high.w5,K,D,F,U,N,a4];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,D,F,N,W,j,a4];rcases step53 w (88) with W|W;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,high.eq,D,F,O,N,V,W];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ie,high.eq,high.w5,D,F,N,V,W]
     ·rcases h.high72 high.toHigh53 with ⟨J,U⟩|J|⟨J,U,l⟩|⟨J,U,l⟩;linarith only[S,J];rcases splitGap53 h.q.hp (by decide) (21) with I|I;rcases step53 p (158) with O|O;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,K,D,M,B,J,O];linarith only[h.q.hc,h.bi,h.pay.pole.1,un,hg,high.eq,K,F,M,o,J,I,O];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,K,D,F,B,J,I];rcases splitGap53 h.q.hp (by decide) (21) with I|I;rcases step53 r (42) with O|O;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,M,O];linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,K,D,F,M,o,l,I,O];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,K,D,F,M,l,I];rcases splitGap53 h.q.hp (by decide) (21) with I|I;rcases step53 b (0) with O|O;rcases step53 i (0) with Q|Q;linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.pay.pole.1,un,hg,high.eq,K,o,l,I,O,Q];linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,high.eq,high.w2,K,D,F,M,l,O,Q];rcases splitGap53 h.q.hp (by decide) (20) with Q|Q;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Q];linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.eq,K,D,F,M,l,O,Q];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,K,D,F,M,o,l,I]
     ·rcases h.highCash64 high.toHigh53 with ⟨J,U⟩|J|⟨J,U,l,a1⟩|⟨J,U,l,a1⟩;linarith only[S,J];rcases step53 b (0) with I|I;rcases step53 k (53) with O|O;linarith only[h.q.he.2,lm,high.eq,K,D,F,M,O];linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,lm,high.eq,D,F,M,B,J,I,O];linarith only[h.q.he.2,h.bi,F,M,I];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,K,D,F,M,U,l,a1];rcases h.better72 high.toHigh53 with I|I|I|I|I|I;linarith only[S,I];linarith only[h.q.he.2,F,M,I];linarith only[U,I];linarith only[h.q.hi,F,M,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,K,D,F,U,a1,I];rcases step53 r (44) with O|O;rcases step53 a (2) with Q|Q;rcases splitGap53 (remAeps73 a) (by decide) (0) with N|N;linarith only[ay,U,N];rcases splitGap53 h.q.hp (by decide) (21) with V|V;linarith only[h.q.he.2,hg,lm,F,M,U,V];linarith only[h.q.hi,F,M,O,V];linarith only[h.q.he.2,hg,lm,F,M,O,Q];rcases splitGap53 (remAeps73 a) (by decide) (1) with Q|Q;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,K,D,F,a1,O,Q];rcases step53 e (0) with N|N;linarith only[h.q.hi,F,M,N];linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,K,D,F,M,I,O,N]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,K,D,B]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,K,D,B]
    ·rcases h.mains60 high.toHigh53 with ⟨S,M⟩|⟨S,M,o,B⟩|⟨S,M,o,B⟩|⟨S,M,o,B,b1⟩|⟨S,M,o,B,b1⟩;linarith only[b6,S];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,high.w2,K,D,F,a2,B];linarith only[h.q.he.2,h.q.hi,high.w2,F,a2,o];linarith only[ie,high.w2,F,a2,M];linarith only[ie,high.w2,F,a2,M]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,D,a3]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,D,a3]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,lm,high.eq,high.w2,a3]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalE64Small72

section ProofsLocalE64At64x65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private def Yo:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1947423700 WN) Xid) Xht) (.mul 554389700 QH)) (.mul 725473000 WD)) (.mul 1669505200 QF)) (.mul (-770690900) WO)) (.mul 261579000 QQ)) (.mul 23285600 Q8)) (.mul 172056500 Q4)) Qn
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1947423700 WN) Xid) Xht) (.mul 554389700 QH)) (.mul 725473000 WD)) (.mul 1669505200 QF)) (.mul (-770690900) WO)) (.mul 261579000 QQ)) WbQ) (.mul 23285600 Q8)) (.mul 172056500 Q4)) (.mul 5000 QS)) Qn
private def Yc:FQ.R:=.le (.add (.add Zzb QP) QF) Q8
private def Ye:FQ.R:=.ge XKC (.add (.mul 3 (.sub QP Q5)) QF)
private def Yb:FQ.R:=.eq Q9 (.sub (.add XI QP) QW)
private def Yf:FQ.R:=.le (.add (.sub VdK Zf9) Qej) Q8
private def YV:FQ.R:=.eq QW Qkx
private def YW:FQ.R:=.le QPS QW
private def Yg:FQ.R:=.le (.sub (.sub (.sub XLS QnK) Xh4) (.mul 20 Xjw)) XL
private def YX:FQ.R:=.le (.sub (.sub (.sub XLS QnK) Xh4) QJV) XL
private def YY:FQ.R:=.le (.mul 2 WfS) WD
private def Yk:FQ.R:=.le Xjw QSx
private def Yl:FQ.R:=.le QAn QsX
private def Ym:FQ.R:=.le QAh QAn
private def Yh:FQ.R:=.le Q8 (.k 47)
private def Yp:FQ.R:=.le Q4 QSd
private def Yq:FQ.R:=.le WQc Q4
private def Yi:FQ.R:=.le (.sub (.sub (.sub XLS QlG) Xh4) (.mul 20 Xjw)) XL
private def Yr:FQ.R:=.le Q8 (.k 189)
private def Ys:FQ.R:=.le (.add (.k 189) Q1) Q8
private def Yd:FQ.R:=.le (.sub (.sub (.sub XLS QlG) Xh4) QJV) XL
private def Yt:FQ.R:=.le WlF WGH
private def Yu:FQ.R:=.le WQ1 Q3A
private def Yv:FQ.R:=.le Zga Qid
private def Yw:FQ.R:=.le Q0j ZUO
private def Yx:FQ.R:=.le Q5 (.k 54)
private def Yy:FQ.R:=.le QW QgG
private def Yz:FQ.R:=.le QZ5 Q5
private def YA:FQ.R:=.le QH (.k 54)
private def YB:FQ.R:=.le QAn Zx8
private def YC:FQ.R:=.le Xik Q3A
private def YD:FQ.R:=.le QJ (.k 50)
private def YE:FQ.R:=.le QP QxD
private def YF:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add Zy8 QQ) QW)) Zf3) QlH) QlG) Wld) Zge) V5
private def YG:FQ.R:=.le QjD WQ3
private def YH:FQ.R:=.le (.add (.k 54) Q1) QJ
private def YI:FQ.R:=.le QF (.k 74)
private def YJ:FQ.R:=.le WkP QP
private def YK:FQ.R:=.le (.add (.k 74) Q1) Q8
private def YL:FQ.R:=.le QAn ZUR
private def YM:FQ.R:=.le ZUN QAn
private def YN:FQ.R:=.le QF Qvk
private def YO:FQ.R:=.le (.add (.k 93) Q1) QW
private def YP:FQ.R:=.le Q0j (.mul 2 ZTP)
private def YQ:FQ.R:=.le Vdn Q9
private def YR:FQ.R:=.le Q3 WbG
private def Yj:FQ.R:=.le Vdn QP
private def YS:FQ.R:=.le WQj Q8
private def YT:FQ.R:=.le QH (.k 55)
private def YU:FQ.R:=.le (.sub (.sub (.add VdK Wlm) QnZ) Q0f) Q8
private abbrev Ja:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem Y9:FQ.allOk 1 Ja=true:=by decide +kernel
private abbrev Jb:List FQ.C:=[⟨[Qjd,Vi,Qgx],[1,1,1]⟩,⟨[Qjd,Yz,XF5],[1,1,1]⟩]
private theorem Y8:FQ.allOk 2 Jb=true:=by decide +kernel
private abbrev Jf:List FQ.C:=[⟨[Qa,QBe,WP,Qr],[2,1,1,3]⟩,⟨[Qc3,QBe,WP,XM],[3,1,1,2]⟩]
private theorem Y5:FQ.allOk 3 Jf=true:=by decide +kernel
private abbrev Jg:List FQ.C:=[⟨[Qa,Qgt,WP,Vuq,Yv],[2,1,1,3,3]⟩,⟨[Xo,Qb,QZw,Qr,Qa3],[3,2,1,1,2]⟩]
private theorem Y6:FQ.allOk 4 Jg=true:=by decide +kernel
private abbrev Jh:List FQ.C:=[⟨[WER,Q2g,Yw,Yx,Yy,ZQ0],[2,4,1,2,2,4]⟩]
private theorem Jo:FQ.allOk 5 Jh=true:=by decide +kernel
private abbrev Ji:List FQ.C:=[⟨[Qk,Xe,Qi,QmE,Qew,Zuq,WkG],[3,2,3,4,1,1,6]⟩,⟨[Xo,Qk,Xe,Qi,Zuq,Qqn,YV],[5,3,3,3,1,6,(-4)]⟩,⟨[Xo,Qk,Xe,Qi,Zuq,Qqn,Zdj],[5,3,3,3,1,6,(-4)]⟩,⟨[Xo,Qk,Xe,Qi,Zuq,Qqn,YW],[5,3,3,3,1,6,4]⟩]
private theorem Y2:FQ.allOk 6 Ji=true:=by decide +kernel
private abbrev Jj:List FQ.C:=[⟨[Qk,Xe,Qtx,Qew,WeV,Qoq,Qqn,Zvz],[6,4,2,2,2,3,3,3]⟩,⟨[Xo,Xe,Qtx,Qoq,Qdm,Qqn,Qax,QA6],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[Qk,Xe,Qgw,QwJ,QlW,Qvf,XFC,QJL],[10,4,6,2,8,5,2,10]⟩,⟨[Qa,Qoq,ZRN,QuH,Qgt,Vn7,WP,Qh],[8,3,9,6,1,3,4,6]⟩,⟨[Qd4,QwJ,Q2C,QlW,Qvf,QhH,WP,QJL],[9,2,2,8,5,5,5,10]⟩,⟨[Xo,Qoq,Wxl,QuH,Qgt,WP,YN,YO],[11,8,2,24,5,5,8,18]⟩,⟨[Qa,Qoq,Qdm,ZRN,QuH,Vn7,Qax,QA6],[5,2,1,6,4,3,(-1),5]⟩]
private theorem Y0:FQ.allOk 7 Jj=true:=by decide +kernel
private abbrev Jk:List FQ.C:=[⟨[Xo,Wbo,Qtx,Qoq,Wxl,Qgt,WP,Yu,ZSv],[29,10,12,(-10),2,5,5,10,18]⟩,⟨[Xo,Wbo,Qtx,Qoq,Wxl,Qgt,WP,YC,YD],[11,10,12,(-10),2,5,5,10,18]⟩,⟨[Qd4,QMW,QwJ,QlW,Qvf,QhH,WP,Vr0,ZSO],[22,(-2),4,12,9,10,10,2,18]⟩,⟨[XEH,QGc,Q2O,QlW,YP,YQ,YR,Qe0,Zh],[9,8,20,96,36,1,9,49,379]⟩]
private theorem Y7:FQ.allOk 8 Jk=true:=by decide +kernel
private abbrev Jl:List FQ.C:=[⟨[We,Qj,Qp,Qc,Qk,QcZ,Qsn,WaD,Vt1,WPb],[5,7,3,3,1,1,6,(-3),5,1]⟩,⟨[Qj,Qk,QcZ,Qsn,Qnk,WaD,WPb,YY,QgD,Zwc],[7,1,1,6,3,(-3),1,3,3,8]⟩,⟨[Qk,WkM,Qgw,XEw,QMW,Q2C,QlW,Qvf,Zet,QJL],[3,1,3,1,4,2,4,2,1,4]⟩,⟨[Qa,WkM,QMW,Q2C,QlW,Qvf,QhH,WP,ZSO,Zet],[8,6,6,12,12,3,4,4,6,6]⟩,⟨[Qa,WkM,QMW,QlW,Qvf,QhH,WP,ZSO,Yt,XFC],[8,6,6,12,3,4,4,6,6,12]⟩,⟨[Qd4,Q5Q,Zvp,QJn,WP,YF,YG,YH,Zh,YI],[62,(-10),6,4,20,1,34,40,32,2]⟩]
private theorem Y3:FQ.allOk 9 Jl=true:=by decide +kernel
private abbrev Jm:List FQ.C:=[⟨[Yo,Qc,Qo,Qa,Z1,XQ,Qb,Qf,Qg,Qe,Qi,Qu],[1,Q1j,2381093850,355754450,436185200,13884350,266588650,31333550,WU4,WcO,WiD,711588650]⟩]
private theorem Jp:FQ.allOk 11 Jm=true:=by decide +kernel
private abbrev Jc:List FQ.C:=[⟨[Ya,Qc,Qo,Qa,Qw,Qb,Qf,Qg,Qe,Qi,Wu,Qq,WJ],[1,Q1j,1229778100,1041347850,231976950,20727350,277194850,WU4,WcO,WiD,5000,439732100,493496050]⟩,⟨[Ya,Qc,Qo,Qa,Qj,Qk,Qf,Qg,Qi,Wu,Qku,QnV,Qki],[3,XbN,6197957500,1867029300,654787900,431314000,1325080600,Xa3,1167992700,15000,493496050,1189426900,WX8]⟩,⟨[Ya,Qc,Qo,Qj,Qk,Qf,Qg,Qi,Qm,Wu,Qq,QnV,Vo6],[1,Q1j,2030334200,1898901100,472768700,770690900,WU4,389330900,WcO,5000,364649000,725473000,986992100]⟩,⟨[Ya,Qc,Qa,Qj,Qk,Qf,Qg,Qe,Qi,Wu,Qku,Q52,VoB],[3,XbN,1867029300,654787900,431314000,1325080600,Xa3,WX8,ZB0,15000,493496050,6197957500,5008530600]⟩,⟨[Ya,Qc,Qo,Qa,Qj,Qk,Qf,Qg,Qe,Qi,Wu,Qku,Xeu],[3,XbN,6197957500,1867029300,654787900,431314000,1325080600,Xa3,WX8,ZB0,15000,493496050,1189426900]⟩]
private theorem Y4:FQ.allOk 12 Jc=true:=by decide +kernel
private abbrev Jd:List FQ.C:=[⟨[Ya,Qc,Qp,Qb,Yc,Qi,Ye,Yb,QaK,QaV,Qr,Qac,Yf,Wn],[27,7062633000,21001607850,8043899400,370626450,3801730800,18016242800,55709778600,64754068400,60211084700,20808202650,14128461750,258084750,39354451000]⟩,⟨[Ya,Qc,Qb,Qe,Qi,Yb,QaK,QaV,Qr,Qac,QZm,Xe3,Yg,Wn],[1,Q1j,WBp,WcO,WiD,953610300,2573083750,3132192150,968259550,Xy3,256930350,580251950,ZA2,1907215600]⟩,⟨[Ya,Qh,Ql,Qb,Qe,Qi,Zq,Ye,Yb,QaK,Qr,Qac,Zt,YX],[1,1578723500,699208300,WBp,WcO,WiD,Q1j,946428300,2023648600,1909346500,2387902000,Xy3,606534500,ZA2]⟩,⟨[Ya,Qc,Qj,Ql,Qk,Qf,Qg,Qe,Qi,Wu,Qq,Yb,Qku,QCz],[1,Q1j,1948207350,1008123350,479812450,777734650,WU4,WcO,WiD,2016251700,385780250,(-1008123350),500539800,1283729950]⟩,⟨[Ya,Qc,Qo,Qa,Qj,Qk,Qf,Qg,QdR,Wu,Yb,Qku,W8,Q6A],[1,Q1j,1669510200,384457720,773328520,223066460,520988660,WU4,237885380,475775760,(-237885380),243793810,551493520,379437020]⟩,⟨[Ya,Qc,Qo,Qa,Qb,Qg,Qe,Qi,Qq,Yb,Wn,Qku,Wqv,VmD],[1,Q1j,120998700,3198013000,WBp,WU4,WcO,WiD,XTl,22608950,45212900,374040975,22608950,1302471650]⟩,⟨[Ya,Qc,Qh,Qj,Qp,Qk,Qf,Qe,Yc,Qi,Wu,Yb,Qku,Yk],[1,Q1j,918914000,3091861700,355652100,1099721800,1397644000,WcO,WU4,WiD,2565143600,(-1282569300),1027306750,1305854900]⟩,⟨[Ya,Qc,Qj,Qb,Yc,Qi,Qq,Yb,Wn,Qac,Yf,QfG,Yh,XGo],[9,2354211000,164498422875,2681299800,6234856125,1267243600,178435026375,91905693900,183811342800,29154743150,86028250,156744437200,6111313975,85240696525]⟩,⟨[Ya,Qc,Qj,Qb,Yc,Qi,Qq,Yb,VI,Wn,Qac,Yf,Yh,QaA],[324,84751596000,278427781750,96526792800,26499515750,45620769600,780145507750,41984600750,98619801100,478446785900,58720675825,3097017000,22051998350,398057717150]⟩,⟨[Ya,Qc,Qo,Qa,Qb,Yc,Qi,Qq,Yb,Wn,Yf,QfG,QaA,ZSW],[9,2354211000,8725612100,24952310350,2681299800,123542150,1267243600,13936603500,553683400,1107321800,86028250,7082940400,9418974500,8597268300]⟩,⟨[Ya,Qc,Qo,Qa,Qb,Qi,Qq,Yb,VI,Wn,Qac,Yf,QaA,Yp],[1,Q1j,793574500,1807643500,WBp,278073900,XTl,116428000,278073900,1345146600,135197300,WU4,1215419100,247084300]⟩,⟨[Ya,Qc,Qo,Qa,Qb,Yc,Qi,Qq,Yb,VI,Wn,QaA,XdW,Yq],[1,Q1j,518663600,1540211150,WBp,WU4,WiD,XTl,WU4,187189650,795324800,740674500,95400550,WcO]⟩,⟨[Ya,Qc,Qo,Qa,Qb,Qe,Qi,Yb,Vg,Wn,Qac,Yg,Qr,Wqv],[1,Q1j,4740165500,1160503900,WBp,WcO,WiD,1790792600,3070655300,3581580200,Xy3,ZA2,XTl,1674364600]⟩,⟨[Ya,Qc,Qb,Qe,Qi,Qq,Yb,Vg,Wn,Qac,QZm,Qr,Yi,Yr],[31,8108949000,9235588200,5333751500,1401754900,17615123300,61461171800,10952509900,122922188600,41330978350,45092202800,30388733200,1636896900,2551940200]⟩,⟨[Ya,Qc,Qo,Qa,Qb,Qe,Qi,Yb,Wn,Qac,QZm,Qr,QM7,Ys],[3,XbN,2403587300,4948504500,893766600,WX8,ZB0,1370298500,2740582000,831584550,2604943300,4645534500,1234644800,Xa3]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qi,Yb,Vg,Wn,Qac,QZm,Qr,Yk,Yd],[1,Q1j,2088128100,WBp,WcO,WiD,953610300,559108400,1907215600,Xy3,1300994400,2012323600,230956100,ZA2]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qi,Qq,Yb,Vg,Wn,Qac,Yg,QY,Qye],[1,Q1j,5900669400,WBp,WcO,WiD,4740165500,1790792600,3070655300,3581580200,Xy3,ZA2,(-3191654000),1674364600]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qi,Yb,Vg,Wn,Qac,Zt,Qr,Xe3,Yi],[1,Q1j,2088128100,WBp,WcO,WiD,953610300,559108400,1907215600,Xy3,1300994400,2012323600,837182300,ZA2]⟩,⟨[Ya,Qc,Qe,Qi,Yb,VI,Wn,Qac,Zt,Qr,Yd,YA,Z4,WP],[1,Q1j,WcO,WiD,(-116428000),510929900,1810858600,717337300,315255700,2096623200,ZA2,414572900,1279890900,WBp]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qi,Yb,VI,Wn,Zt,Qr,Yd,Zes,WpT],[1,Q1j,1416143160,WBp,WcO,WiD,(-116428000),223994980,663118920,454951080,2236318580,ZA2,286934920,1020101700]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qi,Yb,Wn,Qac,Qr,Yd,QCz,YE,WOL],[1,Q1j,1626215900,WBp,WcO,WiD,2023648600,4047292200,Xy3,1781367500,ZA2,1203798200,2140076600,4973021500]⟩,⟨[Ya,Qc,Qe,Qi,Wu,Yb,VI,Qac,Qr,QCz,YJ,WP,Zh,YK],[7,1831053000,1204395500,316525300,7095627600,(-12096703300),4274453500,1940363950,10839580500,20235478400,12096703300,2085455400,7740301600,162999200]⟩,⟨[Ya,Qc,Qb,Qe,Qi,Yb,VI,Wn,Qac,Qr,Yj,YS,Z4,YT],[1,Q1j,WBp,WcO,WiD,(-142341200),329900300,1034913800,368234700,XTl,142341200,WU4,2329310800,182079700]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Yc,Qi,Yb,VI,Wn,Qr,Yj,Z4,XEQ],[9,2354211000,402299600,2681299800,1548508500,209570400,406961100,(-172031800),1589306300,6013116600,13936603500,381602200,18413774800,6666070500]⟩,⟨[Ya,Qc,Qo,Qa,Qb,Qe,Qi,Qq,Ye,Yb,VI,Wn,Qac,YU],[1,Q1j,2013710200,103226800,WBp,WcO,WiD,XTl,405139700,1331847100,278073900,2155426000,742906850,WU4]⟩,⟨[Ya,Qo,Qa,Qj,Qb,Qf,Qg,Qe,Qi,Ye,Yb,QA,QbB,Zj],[3,5270049700,1804847250,1464527100,62182050,831584550,Xa3,WX8,ZB0,261519100,784557300,695930850,(-261713800),(-784737000)]⟩,⟨[Ya,Qo,Qa,Qj,Qb,Qf,Qg,Qe,Qi,Ye,Yb,QA,QcK,Xl],[3,5270049700,1804847250,1464527100,62182050,831584550,Xa3,WX8,ZB0,261519100,784557300,695930850,(-134800),Q1j]⟩,⟨[Ya,Qo,Qa,Qj,Qb,Qf,Qg,Qe,Qi,Zq,Ye,Yb,QA,Qdj],[3,5270049700,1804847250,1464527100,62182050,831584550,Xa3,WX8,ZB0,523023200,261519100,784557300,695930850,261713800]⟩]
private theorem YZ:FQ.allOk 13 Jd=true:=by decide +kernel
private abbrev Je:List FQ.C:=[⟨[Ya,Qc,Qo,Qa,Qb,Yc,QtN,Qq,Ye,Yb,Wn,Yf,Yl,QaA,Wbj],[13,3400527000,6616962550,26336886600,3872988600,108047350,1375290950,20130649500,3962604850,14344480100,12838475800,194665450,1375290950,15858062900,1267243600]⟩,⟨[Ya,Qc,Qo,Qa,Qb,Yc,Qi,QtN,Qq,Ye,Yb,Wn,Yl,QaA,Wfu],[3,XbN,1227506050,5044518750,893766600,Xa3,1167992700,137683650,4645534500,794653150,2591499900,2004372200,137683650,2222023500,WX8]⟩,⟨[Ya,Qc,Qj,Qb,Yc,Qi,Wqr,Qq,Yb,VI,Wn,Qac,Yf,Ym,Qj0],[54,14125266000,3068987275,16087798800,741252900,7603461600,44685392575,86688608275,(-41363292175),30556569875,39499425150,28256923500,WX8,44685392575,67900182675]⟩,⟨[Ya,Qc,Qb,Qe,Qi,Wqr,Wu,Yb,VI,Zt,Qr,Yd,Qj0,Ym,QaA],[29,7585791000,8639743800,4989638500,1311319100,21242147400,6260128200,(-24618559400),10744283900,3280579200,54940236700,337641200,46556978000,21242147400,29582949300]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qi,QtN,Yb,Wn,Qac,Zt,Qr,Yd,YB,Zd1],[3,XbN,14824690700,893766600,WX8,ZB0,6420229800,6070945800,12141876600,1530152550,4973021500,10317124000,34928400,6420229800,11307669900]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qi,QtN,Yb,Wn,Qac,Zt,Qr,Yd,YL,QnV],[3,XbN,14824690700,893766600,WX8,ZB0,6420229800,6070945800,12141876600,1530152550,4973021500,10317124000,34928400,6420229800,11307669900]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qi,Wqr,Wu,Yb,Qac,Zt,Qr,Yd,YM,VuR],[3,XbN,7286244100,893766600,WX8,ZB0,4887440100,10473463200,(-5236724100),1530152550,1203798200,6547900700,34928400,4887440100,11307669900]⟩]
private theorem Y1:FQ.allOk 14 Je=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalE64At64x65_0:EvenRules53 64 ⟨1947423700,1649501500,-1548511500,554389700,725473000,1669505200,-770690900,0,261579000,5000,23285600,172056500,5000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact jnp11 Jp 0 h.q.hc h.q.he.1 h.q.hi h.q.hK h.q.hs h.bi h.so h.pay.pos h.pay.pole.1 un erz
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact jnp12 Y4 0 h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 un hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c1:=h.q.hc
  have c2:=h.q.hi
  have c3:=h.bi
  have c4:=h.pay.pole.1
  have c5:=h.q.hv.1
  have c6:=h.q.he.2
  have c7:=h.q.he.1
  have c8:=h.q.hv.2
  have c9:=h.so
  have d0:=h.q.ha
  have d1:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with K|K
  ·rcases step53 r (42) with D|D;exact jLb fun A=>FQ.f6 Y2 0 c5 c8 d0 hg ie lm D;rcases h.vCases with F|⟨F,a2,b2,b3,b6,b8⟩;rcases splitMultiple53 hb0 (by decide) (2) with S|S;exact jLb fun A=>FQ.f9 Y3 0 c6 c5 c8 d0 h.b0 c9 hg high.eq K S;rcases h.mains60 high.toHigh53 with ⟨J,U⟩|⟨J,U,l,a1⟩|⟨J,U,l,a1⟩|⟨J,U,l,a1,b4⟩|⟨J,U,l,a1,b4⟩;rcases h.bucket hg with I|⟨I,a0⟩|⟨I,a0⟩|⟨I,a0⟩;exact jnp13 YZ 0 c1 c8 c3 h.pay.floor un lm high.eq K D F S U I;exact jLb fun A=>FQ.f6 Y2 1 c6 c5 c8 d0 lm K I;exact jLb fun A=>FQ.f6 Y2 2 c6 c5 c8 d0 lm K I;exact jLb fun A=>FQ.f6 Y2 3 c6 c5 c8 d0 lm K I;rcases h.bucket hg with I|⟨I,a0⟩|⟨I,a0⟩|⟨I,a0⟩;exact jnp13 YZ 1 c1 c3 c4 un high.eq K D F S U l a1 I;exact jLb fun A=>FQ.f6 Y2 1 c6 c5 c8 d0 lm K I;exact jLb fun A=>FQ.f6 Y2 2 c6 c5 c8 d0 lm K I;exact jLb fun A=>FQ.f6 Y2 3 c6 c5 c8 d0 lm K I;exact jnp13 YZ 2 c6 d0 c3 c4 un cm lm high.eq K F S U a1;exact jLb fun A=>FQ.f7 Y0 0 c5 c8 hg ie lm high.eq K U;exact jLb fun A=>FQ.f7 Y0 0 c5 c8 hg ie lm high.eq K U;exact jLb fun A=>FQ.f7 Y0 1 c6 c8 hg high.eq high.w2 K F a2
  ·rcases h.bucket hg with D|⟨D,a3⟩|⟨D,a3⟩|⟨D,a3⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with F|F
    ·rcases splitGap53 h.q.hp (by decide) (25) with S|S;exact jnp13 YZ 3 c1 c5 d0 h.b0 c9 d1 c4 un hg ie high.eq F S;rcases h.highCash64 high.toHigh53 with ⟨J,U⟩|J|⟨J,U,l,a1⟩|⟨J,U,l,a1⟩;rcases splitGap53 h.modT (by decide) (0) with I|I;exact jnp13 YZ 4 c1 c7 c2 c5 h.b0 c9 d1 av hg high.eq F J I;exact jnp12 Y4 1 c1 c7 c2 c5 h.b0 c9 d1 un hg F S I;rcases step53 k (38) with I|I;exact jnp12 Y4 2 c1 c7 c5 h.b0 c9 d1 un ut hg ie S I;exact jnp13 YZ 5 c1 c7 c2 c3 d1 c4 un ie high.eq D F J I;rcases splitGap53 (remAeps73 a) (by decide) (0) with I|I;exact jLb fun A=>FQ.f2 Y8 0 ay U I;rcases step53 r (52) with O|O;exact jLb fun A=>FQ.f9 Y3 1 c5 h.b0 c9 hg ie high.eq F S U O;rcases splitGap53 h.q.hp (by decide) (26) with Q|Q;exact jnp12 Y4 3 c1 c2 c5 h.b0 c9 d1 c4 un hg F O Q;exact jnp12 Y4 4 c1 c7 c2 c5 h.b0 c9 d1 c4 un hg F Q;exact jnp13 YZ 6 c1 c6 c5 c8 h.b0 c9 c4 h.pay.floor un hg high.eq F l
    ·rcases h.mains60 high.toHigh53 with ⟨S,M⟩|⟨S,M,o,B⟩|⟨S,M,o,B⟩|⟨S,M,o,B,b1⟩|⟨S,M,o,B,b1⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) (1) with J|J;rcases step53 k (53) with I|I;exact jLb fun A=>FQ.f9 Y3 2 c5 ay ie lm high.eq K D F J I;rcases splitGap53 h.modT (by decide) (5) with O|O;exact jnp14 Y1 0 c1 c7 c2 c3 h.pay.floor ay ie lm high.eq D M J I O;exact jnp14 Y1 1 c1 c7 c2 c3 h.pay.floor un ay ie lm high.eq D J I O;rcases splitGap53 h.q.hp (by decide) (22) with I|I;exact jnp14 Y1 2 c1 c5 c3 h.pay.floor un ya ie high.eq high.w5 D F M J I;rcases step53 p (47) with O|O;rcases step53 a (6) with Q|Q;exact jnp13 YZ 7 c1 c5 c3 h.pay.floor un ie high.eq D F M I O Q;rcases step53 k (53) with N|N;exact jLb fun A=>FQ.f7 Y0 2 c5 c8 ie high.w5 D F I N;exact jnp13 YZ 8 c1 c5 c3 h.pay.floor un ie high.eq high.w5 D F M O N;rcases step53 k (53) with Q|Q;exact jLb fun A=>FQ.f7 Y0 2 c5 c8 ie high.w5 D F I Q;rcases step53 w (88) with N|N;exact jnp13 YZ 9 c1 c7 c2 c3 h.pay.floor un ie high.eq D M I Q N;rcases step53 T (20) with V|V;exact jnp13 YZ 10 c1 c7 c2 c3 un ie high.eq high.w5 D F M Q V;exact jnp13 YZ 11 c1 c7 c2 c3 h.pay.floor un ie high.eq high.w5 D Q N V
     ·rcases h.vCases with J|⟨J,U,l,a1,b4,b9⟩;rcases h.highCash64 high.toHigh53 with ⟨I,a0⟩|I|⟨I,a0,a9,t⟩|⟨I,a0,a9,t⟩;exact jLb fun A=>FQ.f1 Y9 0 S I;exact jnp13 YZ 12 c1 c7 c2 c3 c4 un high.eq K D F B J I;rcases splitGap53 (remAeps73 a) (by decide) (0) with O|O;exact jLb fun A=>FQ.f2 Y8 0 ay a0 O;rcases step53 p (189) with Q|Q;exact jnp13 YZ 13 c1 c3 c4 un ie high.eq K D F M J t Q;exact jnp13 YZ 14 c1 c7 c2 c3 c4 un high.eq D F M J a0 Q;exact jnp13 YZ 15 c1 c2 c3 c4 un high.eq K D F M J a9 t;exact jnp13 YZ 16 c1 c2 c3 c4 un ie high.eq K D F B J U
     ·rcases h.vCases with J|⟨J,U,l,a1,b4,b9⟩;rcases h.highCash64 high.toHigh53 with ⟨I,a0⟩|I|⟨I,a0,a9,t⟩|⟨I,a0,a9,t⟩;exact jLb fun A=>FQ.f1 Y9 0 S I;exact jLb fun A=>FQ.f7 Y0 3 c2 high.eq K D M o J I;exact jnp13 YZ 17 c1 c2 c3 c4 un high.eq K D F M J a9 t;rcases step53 a (18) with O|O;rcases splitGap53 (remAeps73 a) (by decide) (8) with Q|Q;rcases splitGap53 h.q.hp (by decide) (25) with N|N;rcases step53 a (14) with V|V;rcases splitGap53 (remAeps73 a) (by decide) (6) with W|W;rcases splitGap53 h.q.hp (by decide) (24) with j|j;rcases step53 k (54) with s|s;rcases step53 a (7) with a4|a4;rcases step53 r (46) with a8|a8;rcases splitGap53 (remAeps73 a) (by decide) (2) with a7|a7;rcases splitGap53 h.q.hp (by decide) (22) with a6|a6;rcases splitGap53 (remAeps73 a) (by decide) (1) with a5|a5;exact jLb fun A=>FQ.f9 Y3 3 c2 ay high.eq K D F M J s a5;rcases step53 k (53) with b5|b5;exact jLb fun A=>FQ.f7 Y0 4 c6 high.w5 K D F M J b5;exact jnp14 Y1 3 c1 c3 c4 un ya hg high.eq high.w5 M J t a6 a5 b5;exact jLb fun A=>FQ.f9 Y3 4 c2 ay high.eq D F M J s a7 a6;rcases step53 p (141) with a6|a6;rcases splitGap53 h.q.hp (by decide) (22) with a5|a5;exact jLb fun A=>FQ.f8 Y7 0 c6 ya hg high.eq high.w5 M J a7 a5;exact jLb fun A=>FQ.f4 Y6 0 c2 M J a8 a5;rcases splitGap53 h.q.hp (by decide) (22) with a5|a5;exact jLb fun A=>FQ.f8 Y7 0 c6 ya hg high.eq high.w5 M J a7 a5;exact jLb fun A=>FQ.f4 Y6 0 c2 M J a8 a5;exact jLb fun A=>FQ.f5 Jo 0 high.eq D F s a4 a8;rcases splitGap53 (remAeps73 a) (by decide) (3) with a8|a8;exact jLb fun A=>FQ.f2 Y8 1 ay a4 a8;rcases step53 e (0) with a7|a7;exact jLb fun A=>FQ.f3 Y5 0 c2 M J a7;rcases step53 b (0) with a6|a6;exact jnp13 YZ 18 c1 c4 un high.eq high.w5 D F M J t s a7 a6;exact jLb fun A=>FQ.f4 Y6 1 c6 c3 M J a6;exact jnp13 YZ 19 c1 c2 c3 c4 un high.eq high.w5 D M J t j s;exact jnp14 Y1 4 c1 c2 c3 c4 un ay high.eq D F M J t W j;rcases step53 r (50) with j|j;exact jLb fun A=>FQ.f8 Y7 1 c6 ya hg high.eq high.w5 M J W j;exact jnp13 YZ 20 c1 c2 c3 c4 un high.eq D F J t N V j;rcases step53 k (54) with W|W;exact jLb fun A=>FQ.f8 Y7 2 c6 high.eq high.w5 D F M J V W;rcases step53 b (0) with j|j;rcases step53 i (0) with s|s;rcases step53 p (74) with a4|a4;exact jLb fun A=>FQ.f9 Y3 5 c6 high.eq high.w5 D J t N W s a4;exact jnp13 YZ 21 c1 c4 un hg high.eq high.w5 F J N V j s a4;exact jLb fun A=>FQ.f3 Y5 1 c6 M J s;exact jLb fun A=>FQ.f4 Y6 1 c6 c3 M J j;exact jnp14 Y1 5 c1 c2 c3 c4 un ay high.eq D F M J t Q N;rcases step53 w (93) with N|N;exact jnp14 Y1 6 c1 c2 c3 c4 un ya hg high.eq F M J t Q N;exact jLb fun A=>FQ.f7 Y0 5 c6 high.eq high.w5 D M J O N;rcases step53 p (52) with Q|Q;rcases step53 e (0) with N|N;exact jLb fun A=>FQ.f3 Y5 0 c2 M J N;rcases step53 b (0) with V|V;rcases step53 i (0) with W|W;exact jLb fun A=>FQ.f8 Y7 3 h.pay.floor high.eq high.w5 D F O Q N W;exact jLb fun A=>FQ.f3 Y5 1 c6 M J W;exact jLb fun A=>FQ.f4 Y6 1 c6 c3 M J V;rcases step53 e (0) with N|N;exact jLb fun A=>FQ.f3 Y5 0 c2 M J N;rcases step53 k (55) with V|V;exact jnp13 YZ 22 c1 c3 c4 un high.eq high.w5 D F J O Q N V;exact jnp13 YZ 23 c1 c2 c3 c4 h.pay.floor un high.eq high.w5 D J O N V;exact jLb fun A=>FQ.f7 Y0 6 c2 high.eq high.w2 K D o J U
     ·exact jnp13 YZ 24 c1 c7 c2 c3 c4 un ie lm high.eq high.w5 D F B
     ·exact jnp13 YZ 24 c1 c7 c2 c3 c4 un ie lm high.eq high.w5 D F B
   ·exact jnp13 YZ 25 c7 c2 c5 c3 c9 d1 c4 un lm high.eq high.w2 D a3
   ·exact jnp13 YZ 26 c7 c2 c5 c3 c9 d1 c4 un lm high.eq high.w2 D a3
   ·exact jnp13 YZ 27 c7 c2 c5 c3 c9 d1 c4 un cm lm high.eq high.w2 a3
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalE64At64x65
