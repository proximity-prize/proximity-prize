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
section ProofsStableE12863
namespace ProximityPrize.SubmissionBinaryLower
private def Ys:FQ.R:=.le (.mul 128 QBs) XKw
private abbrev By:List FQ.C:=[⟨[Qa,WP,QBe,Qr],[2,1,1,3]⟩]
private theorem Bd:FQ.allOk 3 By=true:=by decide +kernel
private abbrev BD:List FQ.C:=[⟨[Qc3,QnH,.le Q0e (.mul 128 Qn),Qdc,Q2R],[2,1,1,3,2]⟩]
private theorem J9:FQ.allOk 4 BD=true:=by decide +kernel
private abbrev BE:List FQ.C:=[⟨[Qc3,W0h,ZdH,ZdI,Q2R],[1,2,2,1,1]⟩,⟨[Xe,QLH,Wbr,Qax,Ys],[2,2,2,(-2),1]⟩,⟨[Xe,QLH,XfE,Qax,Ys],[2,2,2,(-2),1]⟩]
private theorem JX:FQ.allOk 5 BE=true:=by decide +kernel
private abbrev BF:List FQ.C:=[⟨[QRv,.le W2R Qhe,Q5P,ZRp,.le Q5 Wk6,.le ZxM Q0e],[1,1,2,1,2,1]⟩,⟨[Qk,WkI,QK4,.le W2R WN,Q5P,Wkq,ZSz],[4,2,1,3,2,1,2]⟩,⟨[Qc3,QPj,QRv,ZH,QnH,.le Q0e W2A,.le Qhe Wli],[5,6,(-3),(-3),1,1,5]⟩]
private theorem JU:FQ.allOk 6 BF=true:=by decide +kernel
private abbrev BG:List FQ.C:=[⟨[Qk,Xe,Qgw,QwJ,WOt,Wke,Vs7,Vuk],[10,4,6,2,8,5,2,10]⟩,⟨[Xo,Xe,Qhj,Qdm,Qax,Vd,W0x,.le Qid QhC],[3,1,(-1),1,(-5),(-1),(-2),3]⟩]
private theorem JV:FQ.allOk 7 BG=true:=by decide +kernel
private abbrev BH:List FQ.C:=[⟨[Qa,QWQ,Qsj,WP,VbJ,ZQE,Qgt,Qll,Wbn],[8,6,3,4,9,6,1,3,6]⟩]
private theorem J6:FQ.allOk 8 BH=true:=by decide +kernel
private abbrev BI:List FQ.C:=[⟨[We,Qa,Qj,Qk,QcZ,QLg,Qmo,Wxq,Vph,WFs],[10,1,7,3,3,8,(-4),5,1,3]⟩,⟨[We,Qj,Qp,QM,Qk,QcZ,QLg,Qmo,.le WD W2U,WFs],[5,7,3,3,1,1,6,(-3),5,1]⟩]
private theorem J2:FQ.allOk 9 BI=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDd0:EvenRules53 128 ⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.q.hi
  have e4:=h.bi
  have e5:=h.pay.pole.1
  have e6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with F|F|F
  ·rcases h.ucJ with ⟨I,W⟩|⟨I,W⟩|⟨I,W,a0,a4⟩|⟨I,W,a0,a4⟩|⟨I,W,a0,a4⟩|⟨I,W,a0,a4⟩|⟨I,W,a0,a4⟩
   ·linarith only[e2,e3,h.q.hv.1,e4,h.so,yn,ay,ezr,erz,az,F,I]
   ·obtain D|D:=step53 w 0;linarith only[e2,e3,e4,e5,un,yn,ezr,kwz,F,D];obtain J|J:=h.byR74 0;linarith only[e2,h.q.hv.1,h.so,e5,ut,ay,ez,erz,F,W,D,J];linarith only[e2,e3,h.q.hv.1,e4,h.so,e5,ut,ay,ez,F,W,J]
   ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
    ·obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f5 JX 0 e6 F W a0 J;obtain K|K:=ubS (ubj a) (by decide) 1;linarith only[e2,e3,e4,e5,ut,ay,az,F,W,D,J,K];linarith only[e2,e6,e3,e4,h.so,e5,ut,F,D,J,K]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     linarith only[e2,e3,e4,e5,yn,kz,D,c1,ve,vr,vw]
   ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
    ·obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f5 JX 0 e6 F W a0 J;obtain K|K:=ubS (ubj a) (by decide) 1;linarith only[e2,e3,e4,e5,ut,ay,az,F,W,D,J,K];linarith only[e2,e6,e3,e4,h.so,e5,ut,F,D,J,K]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     linarith only[e2,e3,e4,e5,yn,kz,D,c1,ve,vr,vw]
   ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
    ·obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f5 JX 0 e6 F W a0 J;obtain K|K:=ubS (ubj a) (by decide) 1;linarith only[e2,e3,e4,e5,ut,ay,az,F,W,D,J,K];linarith only[e2,e6,e3,e4,h.so,e5,ut,F,D,J,K]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     linarith only[e2,e3,e4,e5,yn,kz,D,c1,ve,vr,vw]
   ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
    ·obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f5 JX 0 e6 F W a0 J;obtain K|K:=ubS (ubj a) (by decide) 1;linarith only[e2,e3,e4,e5,ut,ay,az,F,W,D,J,K];linarith only[e2,e6,e3,e4,h.so,e5,ut,F,D,J,K]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     linarith only[e2,e3,e4,e5,yn,kz,D,c1,ve,vr,vw]
   ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
    ·obtain J|J:=h.byR74 0;exact jLb fun A=>FQ.f5 JX 0 e6 F W a0 J;obtain K|K:=ubS (ubj a) (by decide) 1;linarith only[e2,e3,e4,e5,ut,ay,az,F,W,D,J,K];linarith only[e2,e6,e3,e4,h.so,e5,ut,F,D,J,K]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     linarith only[e2,e3,e4,e5,yn,kz,D,c1,ve,vr,vw]
  ·linarith only[e2,h.q.he.1,e3,h.q.hv.1,e4,un,ut,yn,ay,erz,az,F]
  ·linarith only[e2,e6,e3,e4,h.so,un,ut,yn,ez,kwz,F]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.q.hi
  have e4:=h.bi
  have e5:=h.q.he.2
  have e7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain F|F:=step53 k 2;rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;linarith only[e2,e5,e3,e4,h.so,un,ut,ue,yn,hg,hw,I];obtain D|D:=ubV hb0 (by decide) 0;obtain J|J:=step53 w (-1);obtain K|K:=step53 k 1;linarith only[e2,e5,e3,e4,e7,yn,hg,I,a0,a4,b5,K];linarith only[e2,e5,e3,e4,e7,yn,hg,I,a0,b5,J,K];obtain K|K:=h.byR74 0;exact jLb fun A=>FQ.f4 J9 0 e5 a4 D J K;linarith only[e2,e3,e4,h.so,e7,yn,hg,ie,F,I,b5,K];exact jLb fun A=>FQ.f5 JX 1 h.q.hv.2 hw F I D;obtain I|I:=h.byR74 0;obtain D|D:=ubV hb0 (by decide) 0;linarith only[e2,e5,e3,e4,un,ut,uv,yn,hg,F,I,D];linarith only[e2,e5,e3,e4,un,ut,uv,yn,hg,hw,I,D];obtain D|D:=step53 k 3;rcases h.vCases with J|⟨J,a2,b4,b9,c9,c5⟩;linarith only[e2,e5,e3,e4,h.so,un,ut,yn,hg,hw,F,J];obtain K|K:=ubV hb0 (by decide) 0;linarith only[e2,e5,e3,e4,e7,yn,hg,F,J,b9,c5,K];exact jLb fun A=>FQ.f5 JX 2 h.q.hv.2 hw D J K;obtain J|J:=h.byR74 1;obtain K|K:=ubV hb0 (by decide) 0;linarith only[e2,e5,e3,e4,un,ut,uv,yn,hg,D,J,K];linarith only[e2,e5,e3,e4,un,ut,uv,yn,hg,hw,J,K];obtain K|K:=step53 k 4;rcases h.vCases with N|⟨N,c6,d3,c7,d4,d0⟩;linarith only[e2,e5,e3,e4,h.so,un,ut,yn,hg,hw,D,N];linarith only[e2,e3,e4,e7,yn,hg,ie,J,K,N,c7,d0];obtain N|N:=h.byR74 2;obtain O|O:=ubV hb0 (by decide) 0;linarith only[e2,e5,e3,e4,un,ut,uv,yn,hg,K,N,O];linarith only[e2,e5,e3,e4,un,ut,uv,yn,hg,hw,N,O];linarith only[e2,e5,e3,e4,h.so,un,ut,uv,yn,hg,hw,N]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.bi
  have e3:=h.q.hi
  have e4:=h.pay.pole.1
  have e5:=h.q.hc
  have e6:=h.q.he.2
  have e7:=h.so
  have e8:=h.q.hv.1
  have e9:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩
  ·obtain I|I:=h.byR74 42;obtain D|D:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 J2 1 e6 e8 h.q.hv.2 h.q.ha h.b0 e7 hg high.eq I D;linarith only[e6,e8,h.q.ha,e2,un,ut,yn,cm,hg,lm,high.w2,I,D];rcases h.bucket hg with D|⟨D,Q⟩|⟨D,Q⟩|⟨D,Q⟩;rcases h.ubv high.toHigh53 with ⟨J,a2⟩|⟨J,a2,b4,b9⟩|⟨J,a2,b4,b9⟩|⟨J,a2,b4,b9,c9⟩|⟨J,a2,b4,b9,c9⟩;linarith only[e5,e9,e3,e2,e7,av,ay,lm,high.eq,F,I,D,J];obtain K|K:=step53 k 85;obtain N|N:=ubV hb0 (by decide) 2;linarith only[e5,e6,e3,e2,e7,e4,ut,yn,hg,la,high.eq,F,N];exact jLb fun A=>FQ.f6 JU 0 high.eq I D a2 K N;obtain N|N:=ubS (ubj a) (by decide) 0;obtain O|O:=ubV hb0 (by decide) 2;linarith only[e5,e6,e3,e2,e4,ut,yn,ay,high.eq,F,D,K,O];linarith only[e5,e3,e2,e4,ut,ay,high.eq,F,I,D,a2,N,O];obtain O|O:=step53 w 171;obtain s|s:=ubV hb0 (by decide) 2;linarith only[e5,e6,e3,e2,e4,ut,ay,high.eq,F,D,K,N,s];linarith only[e5,e6,e3,e2,e4,ut,ya,hg,high.eq,F,N,O,s];obtain s|s:=ubV hb0 (by decide) 2;linarith only[e5,e6,e3,e8,e2,e7,e4,ut,ay,high.eq,D,O,s];linarith only[e5,e3,e2,e4,ut,ay,high.eq,F,D,a2,b4,O,s];obtain K|K:=step53 a 2;obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 J6 0 e3 ay high.eq F I D a2 b4 N;obtain O|O:=ubV hb0 (by decide) 2;exact jLb fun A=>FQ.f9 J2 0 e6 e3 e8 h.b0 e7 hg high.eq b4 K O;linarith only[e5,e3,e2,e4,ut,high.eq,F,I,D,a2,K,N,O];obtain N|N:=ubV hb0 (by decide) 2;linarith only[e5,e6,e3,e8,e2,e7,e4,ut,ay,hg,high.eq,b4,N];obtain O|O:=step53 p 373;obtain s|s:=step53 e 0;exact jLb fun A=>FQ.f3 Bd 0 e3 F a2 s;linarith only[e5,e3,e2,e4,ut,ay,high.w5,F,I,D,K,N,s];obtain s|s:=step53 e 0;exact jLb fun A=>FQ.f3 Bd 0 e3 F a2 s;linarith only[e5,e3,e2,e4,ut,ay,high.w5,F,I,D,K,N,s];obtain K|K:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f6 JU 1 e9 ay high.eq I D a2 K;obtain N|N:=ubV hb0 (by decide) 2;linarith only[e5,e6,e8,e7,e4,ut,ay,hg,ie,hw,high.eq,a2,N];obtain O|O:=h.byR74 43;obtain s|s:=step53 k 106;linarith only[e5,e2,e4,ut,ay,ie,lm,high.eq,F,I,D,N,s];linarith only[e5,e2,e4,ut,ya,lm,high.eq,F,D,a2,K,O,s];obtain s|s:=step53 k 106;exact jLb fun A=>FQ.f7 JV 0 e8 h.q.hv.2 ie high.w5 D N O s;linarith only[e5,e9,e3,e2,e4,ut,ay,high.eq,high.w5,F,D,O,s];obtain K|K:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f6 JU 1 e9 ay high.eq I D a2 K;obtain N|N:=ubV hb0 (by decide) 2;linarith only[e5,e6,e8,e7,e4,ut,ay,hg,ie,hw,high.eq,a2,N];obtain O|O:=h.byR74 43;obtain s|s:=step53 k 106;linarith only[e5,e2,e4,ut,ay,ie,lm,high.eq,F,I,D,N,s];linarith only[e5,e2,e4,ut,ya,lm,high.eq,F,D,a2,K,O,s];obtain s|s:=step53 k 106;exact jLb fun A=>FQ.f7 JV 0 e8 h.q.hv.2 ie high.w5 D N O s;linarith only[e5,e9,e3,e2,e4,ut,ay,high.eq,high.w5,F,D,O,s];linarith only[e3,e2,e7,un,ut,yn,lm,la,high.eq,high.w2,F,D,Q];linarith only[e3,e2,e7,un,ut,yn,lm,la,high.eq,high.w2,F,D,Q];linarith only[e3,e2,e7,un,ut,yn,cm,lm,la,high.eq,high.w2,F,Q]
  ·obtain I|I:=ubV hb0 (by decide) 2;obtain D|D:=h.byR74 51;exact jLb fun A=>FQ.f6 JU 2 e6 hg high.eq S b2 I D;linarith only[e3,e2,e7,e4,yn,cm,ie,high.eq,F,S,a7,I,D];rcases h.bucket hg with D|⟨D,Q⟩|⟨D,Q⟩|⟨D,Q⟩;linarith only[e5,e6,e3,e2,e4,yn,high.eq,high.w2,F,S,a7,I,D];linarith only[e6,e3,e2,e7,e4,yn,high.eq,high.w2,F,S,a7,D,Q];obtain J|J:=h.byR74 128;exact jLb fun A=>FQ.f7 JV 1 e6 h.q.hv.2 high.eq high.w2 F S D J;linarith only[e3,e2,e7,e4,yn,ie,high.eq,F,S,a7,D,Q,J];linarith only[e6,e3,e2,e7,e4,yn,cm,high.eq,high.w2,F,S,a7,Q]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsStableE12863

section ProofsStationaryG32Bound64
namespace ProximityPrize.SubmissionBinaryLower
private def Yt:FQ.R:=.le W2x QpY
private abbrev Be:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem Bv:FQ.allOk 1 Be=true:=by decide +kernel
private abbrev Bf:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[.le W17 QI,Ww4,.le Q5 QaX],[1,1,2]⟩]
private theorem J8:FQ.allOk 2 Bf=true:=by decide +kernel
private abbrev Bm:List FQ.C:=[⟨[QZE,QUm],[1,1]⟩]
private theorem Ba:FQ.allOk 3 Bm=true:=by decide +kernel
private abbrev Bo:List FQ.C:=[⟨[Xo,Qb,Qr,QZw,Qa3],[3,2,1,1,2]⟩]
private theorem Bw:FQ.allOk 4 Bo=true:=by decide +kernel
private abbrev Bp:List FQ.C:=[⟨[Wz,WjT,Xdx,ZuX,Xet,ZSE],[2,(-1),(-2),1,1,4]⟩,⟨[ZdU,QMT,ZRa,.le QI (.k 36),Qkr,QmO],[12,1,6,10,(-6),2]⟩]
private theorem Bb:FQ.allOk 5 Bp=true:=by decide +kernel
private abbrev Bq:List FQ.C:=[⟨[Qk,Zei,ZeJ,Qgw,Zdh,We,ZeG],[6,1,6,6,(-7),5,11]⟩,⟨[Qc3,QwE,QRv,X96,W1x,ZH,QnH],[10,12,(-6),1,10,(-6),2]⟩,⟨[Xo,Qk,Xe,Qw,QlY,Zum,Wbk],[5,3,3,3,1,(-4),6]⟩,⟨[Xo,Qk,Xe,Qw,QlY,ZQy,Xff],[5,3,3,3,1,(-4),6]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩]
private theorem JY:FQ.allOk 6 Bq=true:=by decide +kernel
private abbrev Br:List FQ.C:=[⟨[Qk,Xe,Wkz,Qew,Zdl,ZQD,Zve,ZSM],[3,2,3,1,1,(-4),3,6]⟩,⟨[Qk,Xe,Qi,QkY,Qhj,ZQD,ZuY,WkG],[3,3,5,1,(-1),(-6),1,9]⟩,⟨[Xo,Qi,QkY,Qhj,Qdm,ZQD,Qgt,WkG],[29,24,7,(-3),3,(-34),12,51]⟩,⟨[Xo,Xe,Qhj,Qdm,ZQD,Qax,Vd,Qqn],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[Xo,Xe,Qhj,Qdm,W0y,Qax,Vd,ZSw],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem J5:FQ.allOk 7 Br=true:=by decide +kernel
private abbrev Bs:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQq],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQr],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Qk9,Wbn],[3,1,3,1,2,2,1]⟩,⟨[Qk,Xe,Qgw,QEL,Qtp,Var,Yt,WFX],[12,8,4,4,12,8,3,12]⟩,⟨[Qd4,QEL,Qtp,Var,Yt,WP,QhH,Vup],[14,4,12,8,3,6,6,12]⟩]
private theorem JZ:FQ.allOk 8 Bs=true:=by decide +kernel
private abbrev Bt:List FQ.C:=[⟨[We,Qj,Qk,QcZ,Q6i,Qmo,WEJ,Vcc,Wxq],[7,5,2,2,6,(-3),1,1,3]⟩,⟨[Qd4,Qtp,Var,Yt,WP,VtD,Voj,.le WqS QJ,VuV,VcS],[168,(-44),(-88),9,84,4,4,124,8,164]⟩]
private theorem Bc:FQ.allOk 9 Bt=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDdw:Rules53 .g 32 ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.cz
  have e4:=h.bi
  have e5:=h.pay.pole.1
  have e7:=h.q.hv.2
  have e8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,j,c2,b8⟩|⟨B,j⟩|⟨B,j⟩|⟨B,j⟩|⟨B,j⟩
  ·rcases h.ucJ with ⟨F,S⟩|⟨F,S⟩|⟨F,S,a3,b2⟩|⟨F,S,a3,b2⟩|⟨F,S,a3,b2⟩|⟨F,S,a3,b2⟩|⟨F,S,a3,b2⟩
   ·linarith only[e2,e4,h.so,e3,re,un,ez,ezr,erz,B,j,b8,F]
   ·obtain I|I:=step53 r 0
    ·obtain D|D:=step53 k (-1);linarith only[e2,h.q.he.1,e8,h.q.hr,h.so,e3,e5,ut,ez,B,j,b8,D];linarith only[e2,h.q.hi,e4,e3,e5,re,un,ezr,B,j,b8,I,D]
    ·rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩
     ·obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e2,e4,e3,e5,ut,ay,ez,erz,B,j,b8,S,I,D,J];obtain K|K:=step53 e 0;linarith only[e2,e7,e4,h.so,e3,e5,ut,B,j,b8,I,D,K];linarith only[e2,e8,e4,e3,e5,ut,ez,erz,B,j,b8,I,K]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
      linarith only[e2,h.q.hi,e4,e3,e5,B,j,b8,S,D,Q,c1,ve,vr]
   ·linarith only[e2,e7,e4,h.so,e3,e5,ut,ez,erz,B,j,b8,S,a3]
   ·linarith only[e2,e7,e4,h.so,e3,e5,ut,ez,erz,B,j,b8,S,a3]
   ·linarith only[e2,e7,e4,h.so,e3,e5,ut,ez,erz,B,j,b8,S,a3]
   ·linarith only[e2,e7,e4,h.so,e3,e5,ut,ez,erz,B,j,b8,S,a3]
   ·linarith only[e2,e7,e4,h.so,e3,e5,ut,ez,erz,B,j,b8,S,a3]
  ·linarith only[e2,h.q.hL,e8,e7,h.q.hr,e4,e3,re,un,ut,erz,B,j]
  ·linarith only[e2,h.q.hL,e8,e7,h.q.hr,e4,e3,re,un,ut,erz,B,j]
  ·linarith only[e2,h.q.hL,e8,e7,h.q.hr,e4,e3,re,un,ut,erz,B,j]
  ·linarith only[e2,h.q.hL,h.q.hi,e4,h.so,e3,un,ut,ez,kz,kwz,B,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.he.2
  have e5:=h.q.hL
  have e6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,j⟩|⟨B,j⟩|⟨B,j,c2⟩|⟨B,j,c2⟩|⟨B,j⟩;rcases hf with F|F;linarith only[e5,e2,e6,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j,F];linarith only[e5,e2,e6,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,B,j,F];rcases h.far1 hg more B with F|F;rcases hf with I|I;linarith only[e5,e2,e6,h.bi,h.so,h.cz,un,ut,uv,cm,hg,B,j,I];linarith only[e5,e2,e6,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,B,j,I];linarith only[e5,e2,e6,h.bi,h.so,h.cz,un,ut,uv,cm,gr,B,j,F];rcases hp with F|⟨F,S⟩|F;exact jLb fun A=>FQ.f3 Ba 0 B F;linarith only[e2,e6,h.bi,h.so,h.cz,un,ut,uv,cm,gr,her,B,c2,S];linarith only[e5,e2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ef,gr,hw,c2,F];linarith only[e5,e2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ef,gr,hw,B,c2];linarith only[e5,e2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ef,gr,hw,B,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.q.hv.2
  have e7:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain U|U:=h.step hg
  ·specialize eqn U
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨V,o⟩|⟨V,o,a1,b3⟩|⟨V,o,a1,b3⟩|⟨V,o,a1⟩
   ·rcases nu with F|F;linarith only[e7,e5,e6,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,hL,V,o,F];linarith only[e7,e5,e6,h.bi,h.so,h.cz,un,ut,uv,hg,hs,hL,V,o,F]
   ·rcases nu with F|F;linarith only[e7,e5,e6,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,V,o,b3,F];linarith only[e7,e5,e6,h.bi,h.so,h.cz,un,ut,uv,hg,hs,V,o,b3,F]
   ·rcases nu with F|F;linarith only[e7,e5,e6,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,V,o,b3,F];linarith only[e7,e5,e6,h.bi,h.so,h.cz,un,ut,uv,hg,hs,V,o,b3,F]
   ·rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩
    ·obtain I|I:=step53 w 1;obtain D|D:=step53 k (-1);exact jLb fun A=>FQ.f6 JY 0 h.q.hv.1 h.q.hs re ie hk I D;linarith only[e7,h.bi,h.so,h.cz,re,un,ut,hk,hs,U,V,a1,F,D];linarith only[e7,e5,h.q.hv.1,e6,h.bi,h.so,h.cz,un,ut,hk,U,V,a1,I]
    ·have vr:=hv F
     obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f2 J8 0 e5 vr I;linarith only[e7,e6,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,U,V,a1,F,a7,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F;linarith only[e5,e6,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hk,hL,lmu,U,y,F];linarith only[e5,e6,h.bi,h.so,h.cz,re,un,ut,cm,hk,rv,lmu,U,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hv.2
  have e3:=h.cz
  have e4:=h.bi
  have e5:=h.q.he.2
  have e6:=h.q.hL
  have e7:=h.so
  have e8:=h.q.hv.1
  have e9:=h.pay.pole.1
  have f0:=h.q.hc
  have g0:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with U|⟨U,l⟩|⟨U,l⟩|⟨U,l⟩
  ·specialize one U
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨V,o,a1,b3⟩|⟨V,o,a1⟩|⟨V,o,a1⟩|⟨V,o⟩|⟨V,o,a1,b3⟩|⟨V,o,a1⟩|⟨V,o,a1,_⟩|⟨V,o⟩
   ·exact jLb fun A=>FQ.f8 JZ 0 e8 e2 g0 h.b0 e7 hg hw high.eq V
   ·exact jLb fun A=>FQ.f8 JZ 1 e8 e2 g0 h.b0 e7 hg hw high.eq V
   ·linarith only[f0,e8,e2,e7,e3,un,ut,hg,ie,la,hw,high.eq,V,o,a1]
   ·obtain F|F:=h.byR74 14;linarith only[f0,e6,e5,e2,e4,e7,e3,un,ut,hg,la,high.eq,V,o,F];linarith only[f0,e6,e2,e4,e7,e3,un,ut,uv,ie,U,V,o,F]
   ·linarith only[f0,e5,e2,e4,e7,e3,un,ut,uv,hg,la,high.eq,V,o,b3]
   ·obtain F|F:=h.byR74 11;rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;obtain D|D:=step53 r 22;linarith only[f0,e6,e8,e2,g0,e3,un,ut,hg,ie,la,high.eq,V,a1,D];rcases h.ueM high with ⟨J,a2⟩|J|⟨J,a2,b4,b9⟩|⟨J,a2,b4,b9⟩;linarith only[f0,e6,e5,e2,e4,e7,e3,av,high.eq,U,V,a1,I,D,J];linarith only[f0,e6,e5,h.q.hi,e4,e3,un,ut,high.eq,U,V,a1,I,D,J];linarith only[f0,e6,e5,e8,e2,e7,e3,e9,ut,hg,high.eq,V,a1,F,a2];exact jLb fun A=>FQ.f9 Bc 0 e5 e8 h.b0 e7 hg high.eq V F b4;exact jLb fun A=>FQ.f6 JY 1 e5 hg high.eq V F W a4;linarith only[f0,e6,e2,e4,e7,e3,un,ut,uv,ie,U,V,a1,F]
   ·rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩;linarith only[f0,e5,e2,e4,e3,un,ut,lm,high.eq,high.w2,U,V,o,a1,F];linarith only[f0,e5,e2,e4,e3,e9,high.eq,high.w2,U,V,o,a1,F,S,a7]
   ·rcases se U V with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[f0,e6,e5,e2,e4,e3,un,ut,uv,high.w2,high.w5,U,V,y7]
    ·linarith only[f0,e6,e5,e2,e4,e3,un,ut,uv,high.w2,high.w5,U,o,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩;rcases hb2 U with I|⟨I,W⟩|I;linarith only[e6,e5,e2,e4,e7,e3,un,ut,la,high.eq,U,l,y,F,I];linarith only[e5,e2,e4,e7,e3,un,ut,la,high.eq,U,l,y,F,I,W];rcases h.ubv high with ⟨D,Q⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6,b7⟩|⟨D,Q,a5,a6,b7⟩;linarith only[e6,e5,e2,e4,e3,av,lm,high.eq,high.w2,U,l,y,F,I,D];obtain J|J:=h.byR74 20;exact jLb fun A=>FQ.f6 JY 2 e5 e8 e2 g0 lm U J;obtain K|K:=step53 a 0;obtain N|N:=step53 r 42;exact jLb fun A=>FQ.f5 Bb 0 g0 high.eq U Q J N;linarith only[e6,e5,h.q.hi,e4,e3,e9,ut,high.eq,U,l,y,F,I,K,N];linarith only[e6,e5,e4,e3,e9,ut,high.eq,U,l,y,F,I,Q,a5,K];obtain J|J:=step53 b 0;linarith only[e6,e5,h.q.hi,g0,e3,e9,ut,lm,high.eq,U,l,y,F,I,J];exact jLb fun A=>FQ.f4 Bw 0 e5 e4 F Q J;obtain J|J:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 JZ 2 e8 ay ie lm high.eq Q J;obtain K|K:=step53 k 44;exact jLb fun A=>FQ.f8 JZ 3 e8 e2 ie lm high.eq U I K;obtain N|N:=step53 p 70;linarith only[e6,e2,e4,e3,e9,ut,ie,lm,high.eq,U,l,y,F,a6,K,N];obtain O|O:=step53 r 43;exact jLb fun A=>FQ.f7 J5 0 e8 e2 ya ie lm U J O;linarith only[e6,e5,e2,e4,e3,e9,ut,lm,high.eq,U,l,y,F,K,O];obtain J|J:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 JZ 2 e8 ay ie lm high.eq Q J;obtain K|K:=step53 k 44;exact jLb fun A=>FQ.f8 JZ 3 e8 e2 ie lm high.eq U I K;obtain N|N:=step53 p 70;linarith only[e6,e2,e4,e3,e9,ut,ie,lm,high.eq,U,l,y,F,a6,K,N];obtain O|O:=step53 r 43;exact jLb fun A=>FQ.f7 J5 0 e8 e2 ya ie lm U J O;linarith only[e6,e5,e2,e4,e3,e9,ut,lm,high.eq,U,l,y,F,K,O];rcases hb2 U with I|⟨I,W⟩|I;linarith only[e6,e5,e2,e4,e7,e3,e9,high.eq,U,l,y,F,S,a7,I];linarith only[e5,e2,e4,e7,e3,e9,high.eq,U,l,y,F,S,a7,I,W];linarith only[e6,e5,e2,e4,e3,e9,high.eq,high.w2,U,l,y,F,S,a7,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 U with F|⟨F,S,a3⟩|F;linarith only[e6,e5,e2,e4,e7,e3,un,ut,uv,la,high.eq,U,l,y,F];rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;rcases h.ubv high with ⟨D,Q⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6,b7⟩|⟨D,Q,a5,a6,b7⟩;linarith only[e5,e8,e2,e4,e7,e3,av,la,high.eq,U,l,y,F,S,D];obtain J|J:=h.byR74 31;exact jLb fun A=>FQ.f6 JY 3 e5 e8 e2 g0 lm U J;linarith only[e4,e7,e3,e9,ut,la,high.eq,U,l,y,F,S,I,Q,J];linarith only[e5,e4,e3,e9,ut,lm,la,high.eq,U,l,y,F,S,I,Q];linarith only[e8,e2,e4,e7,e3,e9,ut,ie,high.eq,U,l,y,F,S,Q];linarith only[e8,e2,e4,e7,e3,e9,ut,ie,high.eq,U,l,y,F,S,Q];linarith only[e5,e2,e4,e3,e9,high.eq,high.w2,U,l,y,F,S,I,W,b5];linarith only[e6,e5,e2,e4,e3,un,ut,uv,high.w2,high.w5,U,l,y,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e6,e5,e2,e4,e7,e3,un,ut,lm,la,high.eq,high.w2,U,l,y]
theorem uDdv:Rules53 .g 32 ⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,j,c2,b8⟩|⟨B,j⟩|⟨B,j⟩|⟨B,j⟩|⟨B,j⟩;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,B,j,c2,b8];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ue,ezr,erz,B,j];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ue,ezr,erz,B,j];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,B,j];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ez,kz,kwz,B,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.cz
  have e3:=h.q.he.2
  have e4:=h.bi
  have e5:=h.q.hL
  have e6:=h.q.hi
  have e7:=h.so
  have e8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,j⟩|⟨B,j⟩|⟨B,j,c2⟩|⟨B,j,c2⟩|⟨B,j⟩;rcases hf with F|F;obtain I|I:=h.byR74 31;linarith only[e5,e8,e3,h.q.hv.2,h.q.hK,e4,e7,e2,un,ut,cm,hg,j,F,I];rcases h.bucket hg with D|⟨D,Q⟩|⟨D,Q⟩|⟨D,Q⟩;obtain J|J:=ubV hb0 (by decide) (-9);linarith only[h.q.hc,e5,e8,e3,e6,h.q.hK,e4,e2,un,ut,uv,j,I,D,J];linarith only[h.q.hc,e5,e8,e6,e4,e7,e2,un,ut,uv,ie,j,I,D,J];linarith only[e5,e8,e3,e6,h.q.hK,e4,e7,e2,un,ut,uv,j,F,D,Q];linarith only[e5,e8,e3,e6,h.q.hK,e4,e7,e2,un,ut,uv,j,F,D,Q];linarith only[e5,e8,e3,e6,h.q.hK,e4,e7,e2,un,ut,uv,j,F,D,Q];linarith only[e5,e8,e3,e6,h.q.hK,e4,e7,e2,un,ut,uv,av,cm,hg,j,F];rcases h.far1 hg more B with F|F;rcases hf with I|I;linarith only[e5,e3,e6,e4,e7,e2,un,ut,uv,cm,hg,B,j,F,I];obtain D|D:=step53 r 36;rcases h.vCases with J|⟨J,a2,b4,b9,c9,c5⟩;obtain K|K:=step53 k 14;obtain N|N:=step53 b 0;linarith only[e5,e3,h.q.hv.1,h.q.ha,e7,e2,un,ut,cm,hg,B,j,F,I,K,N];linarith only[e5,e3,h.q.ha,e4,e7,e2,un,ut,cm,hg,B,j,F,I,J,N];linarith only[e5,e3,e6,h.q.ha,e4,e2,un,ut,cm,B,j,F,I,D,J,K];exact jLb fun A=>FQ.f5 Bb 1 hg B I D a2 b9;rcases h.bucket hg with J|⟨J,a2⟩|⟨J,a2⟩|⟨J,a2⟩;obtain K|K:=step53 w 28;linarith only[h.q.hc,e5,e3,e6,e4,e2,un,ut,uv,B,j,F,D,J,K];rcases h.vCases with N|⟨N,c6,d3,c7,d4,d0⟩;linarith only[h.q.hc,e5,e3,e6,e4,e7,e2,un,ut,B,j,F,D,J,N];obtain O|O:=step53 k 16;exact jLb fun A=>FQ.f2 J8 1 K c7 O;linarith only[h.q.hc,e5,e3,e6,e4,e2,h.pay.pole.1,B,j,F,J,K,N,d0,O];linarith only[e5,e3,e6,e4,e7,e2,un,ut,uv,av,B,j,F,I,J,a2];linarith only[e5,e3,e6,e4,e7,e2,un,ut,uv,av,B,j,F,I,J,a2];linarith only[e5,e3,e6,e4,e7,e2,un,ut,uv,av,B,j,F,I,J,a2];linarith only[e5,e8,e3,e6,e4,e7,e2,un,ut,uv,cm,gr,B,j,F];rcases hp with F|⟨F,S⟩|F;exact jLb fun A=>FQ.f3 Ba 0 B F;rcases hf with I|I;linarith only[e8,e3,e6,e4,e7,e2,un,ut,uv,cm,hg,B,c2,S,I];linarith only[e8,e3,e6,e4,e7,e2,un,ut,uv,av,cm,hg,B,c2,S,I];linarith only[e5,e8,e3,e6,e4,e2,un,ut,uv,cm,ef,gr,hw,c2,F];linarith only[e5,e8,e3,e6,e4,e2,un,ut,uv,cm,ef,gr,hw,B,c2];linarith only[e5,e8,e3,e6,e4,e2,un,ut,uv,cm,ef,gr,hw,B,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hi
  have e5:=h.q.he.2
  have e7:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain U|U:=h.step hg
  ·specialize eqn U
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨V,o⟩|⟨V,o,a1,b3⟩|⟨V,o,a1,b3⟩|⟨V,o,a1⟩
   ·rcases nu with F|F;linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,hL,hX,V,o,F];linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,hL,hX,V,o,F]
   ·rcases nu with F|F;linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,V,o,a1,b3,F];linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,V,o,a1,b3,F]
   ·rcases nu with F|F;linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,V,o,a1,b3,F];linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,V,o,a1,b3,F]
   ·rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩
    ·linarith only[e7,e2,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hs,U,V,o,a1,F]
    ·have vr:=hv F
     obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f2 J8 0 e5 vr I;linarith only[e7,e2,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,U,V,o,a1,F,a7,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F;linarith only[e5,e2,h.bi,h.so,h.cz,un,ut,uv,av,cm,hk,hL,hX,lmu,U,y,F];linarith only[e5,e2,h.bi,h.so,h.cz,un,ut,uv,cm,hs,rv,lmu,xmu,U,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.cz
  have e3:=h.bi
  have e4:=h.q.hi
  have e5:=h.q.he.2
  have e6:=h.q.hX
  have e7:=h.q.hL
  have e8:=h.so
  have e9:=h.pay.pole.1
  have f0:=h.q.hc
  have g0:=h.q.ha
  have g1:=h.q.hv.2
  have g2:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with U|⟨U,l⟩|⟨U,l⟩|⟨U,l⟩
  ·specialize one U
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨V,o,a1,b3⟩|⟨V,o,a1⟩|⟨V,o,a1⟩|⟨V,o⟩|⟨V,o,a1,b3⟩|⟨V,o,a1⟩|⟨V,o,a1,_⟩|⟨V,o⟩
   ·exact jLb fun A=>FQ.f8 JZ 0 g2 g1 g0 h.b0 e8 hg hw high.eq V
   ·exact jLb fun A=>FQ.f8 JZ 1 g2 g1 g0 h.b0 e8 hg hw high.eq V
   ·linarith only[f0,e6,e5,g2,e8,e2,un,ut,hg,ie,la,hw,high.eq,V,o,a1]
   ·obtain F|F:=h.byR74 14;linarith only[f0,e7,e6,e5,e4,e3,e2,un,ut,yn,ya,hg,la,high.eq,V,o,F];rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;linarith only[f0,e7,e6,h.q.he.1,e4,e3,e8,e2,un,ut,U,V,o,F,I];linarith only[f0,e7,e6,e4,e3,e2,e9,ie,high.eq,U,V,o,F,I,W,b5]
   ·linarith only[f0,e5,e4,e3,e8,e2,un,ut,uv,hg,la,high.eq,V,o,a1,b3]
   ·obtain F|F:=h.byR74 11;rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;linarith only[f0,e7,e5,e4,e3,e8,e2,un,ut,hg,la,high.eq,V,o,a1,I];exact jLb fun A=>FQ.f6 JY 1 e5 hg high.eq V F W a4;linarith only[f0,e7,e4,e3,e8,e2,un,ut,uv,ie,U,V,o,a1,F]
   ·rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩;linarith only[f0,e6,e5,e4,e3,e2,un,ut,yn,ya,lm,high.eq,U,V,o,a1,F];linarith only[f0,e6,e5,e4,e3,e2,e9,high.eq,high.w2,U,V,o,a1,F,S,a7]
   ·rcases se U V with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with F|⟨F,S,a3,b2,c3,a7⟩;linarith only[f0,e7,e6,e5,e4,e3,e2,un,ut,yn,ya,lm,high.eq,U,V,y7,F];linarith only[f0,e7,e6,e5,e4,e3,e2,e9,high.eq,high.w2,U,V,y7,F,S,a7]
    ·linarith only[f0,e7,e6,e5,e4,e3,e2,un,ut,uv,high.w2,high.w5,U,o,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 U with F|⟨F,S⟩|F;linarith only[e7,e6,e5,e4,e3,e8,e2,un,ut,uv,la,high.eq,U,l,y,F];linarith only[e6,e5,e4,e3,e8,e2,un,ut,uv,la,high.eq,U,l,y,F,S];rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;rcases h.ubv high with ⟨D,Q⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6,b7⟩|⟨D,Q,a5,a6,b7⟩;linarith only[e7,e6,e5,e4,g0,e3,e2,av,lm,high.eq,U,l,y,F,I,D];obtain J|J:=step53 k 45;obtain K|K:=step53 r 42;exact jLb fun A=>FQ.f7 J5 1 g2 g1 g0 lm high.eq U Q K;linarith only[e7,e6,e3,e2,e9,ut,high.eq,U,l,y,F,I,Q,a5,J,K];obtain K|K:=step53 e 0;linarith only[e7,e6,e4,e3,e2,e9,ut,yn,ya,high.eq,high.w2,U,l,y,I,J,K];linarith only[e7,e6,e4,g0,e3,e2,e9,ut,high.eq,U,l,y,I,a5,J,K];obtain J|J:=step53 k 45;exact jLb fun A=>FQ.f8 JZ 4 e5 lm high.eq U F I Q J;obtain K|K:=step53 p 32;obtain N|N:=step53 w 85;exact jLb fun A=>FQ.f9 Bc 1 e5 high.eq U F I a5 a6 J K N;linarith only[e7,e6,e5,e4,e3,e2,e9,ut,lm,high.eq,U,l,y,I,J,N];obtain N|N:=step53 r 42;exact jLb fun A=>FQ.f7 J5 2 e5 g0 lm high.eq high.w2 U Q N;obtain O|O:=step53 w 85;linarith only[e7,e6,e5,e4,e3,e2,e9,ut,U,l,y,F,I,N,O];linarith only[e7,e6,e5,e4,e3,e2,e9,ut,lm,high.eq,U,l,y,I,J,O];linarith only[e7,e6,h.q.he.1,e3,e2,e9,ut,ie,lm,high.eq,U,l,y,F,I,Q];linarith only[e7,e6,h.q.he.1,e3,e2,e9,ut,ie,lm,high.eq,U,l,y,F,I,Q];rcases h.ubv high with ⟨D,Q⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6⟩|⟨D,Q,a5,a6,b7⟩|⟨D,Q,a5,a6,b7⟩;exact jLb fun A=>FQ.f1 Bv 0 c4 D;obtain J|J:=h.byR74 21;exact jLb fun A=>FQ.f7 J5 3 e5 g1 high.eq high.w2 U I W J;linarith only[e7,e6,e4,e3,e2,e9,ie,high.eq,U,l,y,F,I,W,b5,J];exact jLb fun A=>FQ.f6 JY 4 e5 e4 high.w2 I W a5;exact jLb fun A=>FQ.f6 JY 5 ie high.w2 I W Q;exact jLb fun A=>FQ.f6 JY 5 ie high.w2 I W Q
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 U with F|⟨F,S,a3⟩|F;linarith only[e7,e6,e5,e4,e3,e8,e2,un,ut,uv,la,high.eq,U,l,y,F];rcases h.vCases with I|⟨I,W,a0,a4,c4,b5⟩;obtain D|D:=h.byR74 31;exact jLb fun A=>FQ.f6 JY 3 e5 g2 g1 g0 lm U D;linarith only[e4,e3,e2,un,ut,lm,la,high.eq,high.w2,U,l,y,S,a3,I,D];obtain D|D:=h.byR74 32;exact jLb fun A=>FQ.f7 J5 4 e5 g1 high.eq high.w2 U I W D;linarith only[e4,e3,e2,e9,ie,high.eq,U,l,y,F,S,a3,I,W,b5,D];linarith only[e7,e6,e5,e4,e3,e2,un,ut,uv,high.w2,high.w5,U,l,y,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain F|F:=ubV hb0 (by decide) 21;linarith only[e7,e6,e5,e4,e3,e8,e2,un,ut,uv,av,high.eq,U,l,y,F];obtain I|I:=h.byR74 44;rcases h.vCases with D|⟨D,Q,a5,a6,b7,c1⟩;linarith only[e7,e6,e5,e4,g0,e3,e2,un,ut,lm,la,high.eq,l,y,F,D];linarith only[e7,e6,e5,e4,e3,e2,e9,high.eq,high.w2,l,y,F,I,D,Q,c1];obtain D|D:=ubV hb0 (by decide) 22;obtain J|J:=step53 w 176;linarith only[e7,e6,e4,e3,e2,un,ut,uv,av,ie,high.eq,l,y,F,I,J];linarith only[e7,e6,e5,e4,e3,e8,e2,un,ut,uv,av,high.eq,l,y,D,J];obtain J|J:=h.byR74 46;rcases h.vCases with K|⟨K,b6,d5,d6,e0,e1⟩;linarith only[e7,e6,e5,e4,g0,e3,e2,un,ut,lm,la,high.eq,l,y,D,K];linarith only[e7,e6,e5,e4,e3,e2,e9,high.eq,high.w2,l,y,D,J,K,b6,e1];obtain K|K:=ubV hb0 (by decide) 23;linarith only[e7,e6,e5,e4,e3,e8,e2,un,ut,uv,av,high.eq,l,y,J,K];obtain N|N:=h.byR74 48;rcases h.vCases with O|⟨O,d1,d7,d8,d9,d2⟩;linarith only[e7,e6,e5,e4,g0,e3,e2,un,ut,lm,la,high.eq,l,y,K,O];linarith only[e7,e6,e5,e4,e3,e2,e9,high.eq,high.w2,l,y,K,N,O,d1,d2];obtain O|O:=ubV hb0 (by decide) 24;linarith only[e7,e6,e5,e4,e3,e8,e2,un,ut,uv,av,high.eq,l,y,N,O];obtain s|s:=h.byR74 50;linarith only[e7,e6,e5,e4,e3,e8,e2,un,ut,la,high.eq,high.w2,l,y,O,s];obtain a8|a8:=ubV hb0 (by decide) 25;linarith only[e7,e6,e5,e4,e3,e8,e2,un,ut,uv,av,high.eq,l,y,s,a8];obtain b1|b1:=h.byR74 52;linarith only[e7,e6,e5,e4,e3,e8,e2,un,ut,la,high.eq,high.w2,l,y,a8,b1];obtain a9|a9:=ubV hb0 (by decide) 26;linarith only[e7,e6,e5,e4,e3,e8,e2,un,ut,uv,av,high.eq,l,y,b1,a9];linarith only[e7,e6,e5,e4,e3,e8,e2,un,ut,uv,av,cm,high.eq,high.w2,y,a9]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsStationaryG32Bound64
