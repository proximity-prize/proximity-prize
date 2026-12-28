import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.uib
variable {H t L d e y : ℤ}
theorem low (hy : d*H+e*min 0 (4*t)<=y) (h : 4*t<=0) :
    4*t<=0 /\ d*H+e*(4*t)<=y := by
  rw [min_eq_right h] at hy
  exact ⟨h,hy⟩
theorem one (hy : d*H+e*min 0 (4*t)<=y) (h : 4*t=H) (hp : 0<H) :
    0<=4*t /\ 4*t<=H /\ d*H<=y := by
  have hn : 0<=4*t := h.symm ▸ hp.le
  rw [min_eq_left hn, mul_zero, add_zero] at hy
  exact ⟨hn,h.le,hy⟩
theorem middle (hy : d*H+e*min 0 (4*t)<=y) (h : 2*H<=4*t) (hp : 0<H)
    (b : 4*t<=H \/ (4*t=2*H /\ 0<=L) \/ 3*H<=4*t) :
    (4*t=2*H /\ 0<=L /\ d*H<=y) \/ (3*H<=4*t /\ d*H<=y) := by
  rw [min_eq_left (by omega : 0<=4*t), mul_zero, add_zero] at hy
  rcases b with h'|⟨j,k⟩|j
  · omega
  · exact .inl ⟨j,k,hy⟩
  · exact .inr ⟨j,hy⟩
theorem high {n : ℤ} (hy : d*H+e*min 0 (4*t)<=y) (h : n*H<=4*t) (hp : 0<H) (hn : 3<=n) :
    3*H<=4*t /\ d*H<=y := by
  have hz := (mul_le_mul_of_nonneg_right hn hp.le).trans h
  rw [min_eq_left (by omega : 0<=4*t), mul_zero, add_zero] at hy
  exact ⟨hz,hy⟩
end ProximityPrize.SubmissionBinaryLower.uib
end
section
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b->False):b<=a:=Int.not_lt.mp u
section ProofsBranchP64Cert0x66
namespace ProximityPrize.SubmissionBinaryLower
private def Yz:FQ.R:=.le (.add (.k 76) Q1) QJ
private def YA:FQ.R:=.le (.sub (.sub (.add Xi5 (.mul 35 QW)) QnZ) Q0f) Q8
private def YB:FQ.R:=.le Q8 (.k 1031)
private def YC:FQ.R:=.le Q3 Wk7
private def YD:FQ.R:=.le WD Zx5
private def YE:FQ.R:=.eq QtR (.mul 16 Qa1)
private def YF:FQ.R:=.le ZwH QF
private abbrev Js:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem JI:FQ.allOk 1 Js=true:=by decide +kernel
private abbrev Jt:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QJI,QLo,Qmn],[1,1,1]⟩,⟨[QbV,VaP,XF6],[1,1,1]⟩,⟨[Qjd,Vi,Qgx],[1,1,1]⟩]
private theorem Y2:FQ.allOk 2 Jt=true:=by decide +kernel
private abbrev JA:List FQ.C:=[⟨[Xo,Qb,QZw,Qr,Qa3],[3,2,1,1,2]⟩,⟨[Xo,Qb,Qr,QZw,Qa3],[3,2,1,1,2]⟩]
private theorem Y8:FQ.allOk 4 JA=true:=by decide +kernel
private abbrev JB:List FQ.C:=[⟨[WER,Q2g,VlR,Yz,ZH,QmO],[4,8,1,10,4,2]⟩,⟨[Qw,Qli,WER,QDS,Xfr,WFY],[4,8,(-4),1,4,8]⟩,⟨[Qli,Qj3,Vm7,ZH,QmO,XGm],[12,1,6,(-6),2,10]⟩,⟨[Qj,Qk,WaQ,Qdx,Qb2,Zh],[4,1,1,1,2,3]⟩]
private theorem Y3:FQ.allOk 5 JB=true:=by decide +kernel
private abbrev JC:List FQ.C:=[⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Qk,Wkz,Qli,WjS,VtC,Zve,XGw],[1,1,4,(-2),1,1,3]⟩,⟨[Qew,Qdm,Qk9,Qax,Vd],[1,1,1,(-5),1]⟩,⟨[Qk,QvV,QLb,Vtu,Xfi],[4,4,4,1,4]⟩,⟨[Xo,Qk,Xe,Qi,QmE,Zuq,Wbk],[5,3,3,3,4,1,6]⟩,⟨[Xo,Qk,Xe,Qi,Zuq,Zdj,ZvO],[5,3,3,3,1,(-4),6]⟩]
private theorem YZ:FQ.allOk 6 JC=true:=by decide +kernel
private abbrev JD:List FQ.C:=[⟨[Xo,Xe,Qtx,Qoq,Qdm,Qax,QA6,Qqn],[3,1,2,(-1),1,(-5),(-1),3]⟩,⟨[Xo,Xe,Qoq,Qdm,WwI,Qax,QA6,XGh],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[Qj,Qp,Qk,QcZ,Qnk,Wj5,Vaa,VbI],[14,4,2,2,2,6,1,2]⟩,⟨[Xo,Qo,WeV,Qoq,Qdm,WwI,Qgt,ZvO],[80,24,7,(-3),3,(-34),12,51]⟩]
private theorem Y4:FQ.allOk 7 JD=true:=by decide +kernel
private abbrev JE:List FQ.C:=[⟨[Qj,Qp,QM,Qk,Qb8,QdO,Qf9,Qo7,Zc3],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,QM,Qk,Qb8,QdO,Qf9,Qo7,Zc4],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qd4,XEw,QMW,QlW,Wxn,QhH,WP,XGv],[14,4,12,8,3,6,6,12]⟩,⟨[Qk,Wbv,Qew,WeV,Qoq,Zvz,VoI],[3,1,3,1,2,2,1]⟩,⟨[Qk,Xe,Qgw,XEw,QMW,QlW,Wxn,VcC],[12,8,4,4,12,8,3,12]⟩]
private theorem YX:FQ.allOk 8 JE=true:=by decide +kernel
private abbrev JF:List FQ.C:=[⟨[We,Qj,Qp,Qc,Qk,QcZ,Qsn,WaD,Vaa,YD],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qk,QcZ,WaD,Zuo,YE,QH0,Vta,Qcu,YF],[5,2,2,13,26,1,3,9,13,19]⟩]
private theorem Y9:FQ.allOk 9 JF=true:=by decide +kernel
private abbrev JG:List FQ.C:=[⟨[Qw,Qk,ZvV,QdO,Qgw,QMW,Wxn,YA,Zvf,YB,YC],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem Ja:FQ.allOk 10 JG=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem uD0W:Rules53 .p 64 ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o,j,a5,c0⟩|⟨o,j,a5,c0,c7⟩|⟨o,j⟩|⟨o,j,a5⟩|⟨o,j⟩|⟨o,j,a5⟩|⟨o,j,a5⟩|⟨o,j⟩;linarith only[e2,e3,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,o,j,a5,c0];linarith only[e2,e3,h.q.hv.1,h.bi,un,ut,ezr,erz,kz,o,j,a5,c0,c7];linarith only[e2,h.q.hL,h.q.hX,h.q.he.1,e3,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,o,j];linarith only[e2,h.q.hL,h.q.hX,h.q.he.1,e3,h.q.hr,h.bi,un,ut,ezr,erz,o,j,a5];linarith only[e2,h.q.hL,h.q.hX,h.q.he.1,e3,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,o,j];linarith only[e2,h.q.hL,h.q.he.2,e3,h.bi,h.so,h.cz,un,ut,ez,kwz,o,j,a5];linarith only[e2,h.q.hL,h.q.hX,h.q.he.2,e3,h.bi,h.so,un,ut,ez,kwz,o,j,a5];linarith only[e2,h.q.hL,h.q.hX,h.q.he.2,e3,h.bi,h.so,h.cz,un,ut,ez,kwz,o,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨o,j⟩|⟨o,j,a5⟩|⟨o,j,a5⟩|⟨o,j⟩;linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,j];linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,j,a5];rcases hf with D|D;linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,o,j,a5,D];rcases step53 r (65) with F|F;linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,o,j,a5,D,F];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,o,j,a5,D,F];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,o,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hi
  have e5:=h.q.he.2
  have e7:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with V|V
  ·specialize eqn V
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨W,l⟩|⟨W,l,a7,c1⟩|⟨W,l,a7,c1⟩|⟨W,l,a7⟩
   ·rcases nu with D|D;linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,hL,hX,W,l,D];linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,hL,hX,W,l,D]
   ·rcases nu with D|D;linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,W,l,a7,c1,D];linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,W,l,a7,c1,D]
   ·rcases nu with D|D;linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,W,l,a7,c1,D];linarith only[e7,e5,e2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,W,l,a7,c1,D]
   ·rcases h.vCases with D|⟨D,s,a6,b8,d1,c8⟩
    ·linarith only[e7,e2,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hs,V,W,l,a7,D]
    ·have vr:=hv D
     rcases ubS h.q.hp (by decide) (0) with F|F;exact jLb fun A=>FQ.f2 Y2 0 e5 vr F;linarith only[e7,e2,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,V,W,l,a7,D,c8,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[e5,e2,h.bi,h.so,h.cz,un,ut,uv,av,cm,hs,hL,hX,xmu,V,y,D];linarith only[e5,e2,h.bi,h.so,h.cz,un,ut,uv,cm,hk,rv,lmu,xmu,V,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.cz
  have e3:=h.bi
  have e4:=h.q.hi
  have e5:=h.q.hc
  have e6:=h.q.hX
  have e7:=h.q.hL
  have e8:=h.pay.pole.1
  have e9:=h.q.he.2
  have g0:=h.q.he.1
  have g1:=h.q.hv.1
  have g2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,b2⟩|⟨V,b2⟩|⟨V,b2⟩
  ·specialize one V
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨W,l,a7,c1⟩|⟨W,l,a7⟩|⟨W,l,a7⟩|⟨W,l⟩|⟨W,l,a7,c1⟩|⟨W,l,a7⟩|⟨W,l,a7,_⟩|⟨W,l⟩
   ·exact jLb fun A=>FQ.f8 YX 0 g1 g2 h.q.ha h.b0 h.so hg hw high.eq W
   ·exact jLb fun A=>FQ.f8 YX 1 g1 g2 h.q.ha h.b0 h.so hg hw high.eq W
   ·linarith only[e5,e6,g1,g2,h.so,e2,un,ut,hg,ie,la,hw,high.eq,W,l,a7]
   ·linarith only[e5,e7,e6,e4,e3,h.so,e2,un,ut,uv,hg,ie,la,high.eq,W,l]
   ·rcases step53 w (76) with D|D;linarith only[e5,e9,e4,e3,e2,un,ut,uv,av,hg,high.eq,W,l,a7,c1,D];rcases h.vCases with F|⟨F,U,b7,b6,c9,c4⟩;rcases ubS h.q.hp (by decide) (25) with I|I;linarith only[e5,e9,g1,h.b0,e2,un,ut,yn,ya,hg,la,high.eq,W,l,a7,c1,I];linarith only[e5,g0,e4,e3,h.so,e2,un,ut,V,W,l,a7,c1,F,I];exact jLb fun A=>FQ.f5 Y3 0 high.eq V W D U b6
   ·rcases ubS h.q.hp (by decide) (22) with D|D;linarith only[e5,e7,e9,e4,e3,e2,un,ut,yn,ya,hg,la,high.eq,W,l,a7,D];rcases h.vCases with F|⟨F,U,b7,b6,c9,c4⟩;linarith only[e5,e7,g0,e4,e3,h.so,e2,un,ut,V,W,l,a7,D,F];linarith only[e5,e7,e4,e3,e2,e8,ie,high.eq,V,W,l,a7,D,F,U,c4]
   ·rcases h.vCases with D|⟨D,s,a6,b8,d1,c8⟩;linarith only[e5,e6,e4,h.q.ha,e3,e2,un,ut,lm,high.eq,high.w2,V,W,l,a7,D];linarith only[e5,e6,e9,e4,e3,e2,e8,high.eq,high.w2,V,W,l,a7,D,s,c8]
   ·rcases se V W with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,s⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8,d1⟩|⟨D,s,a6,b8,d1⟩;linarith only[e5,e7,e6,e9,e4,g2,e3,e2,uv,high.w2,high.w5,V,W,l,D];rcases h.vCases with F|⟨F,U,b7,b6,c9,c4⟩;rcases ubS h.q.hp (by decide) (21) with I|I;rcases step53 k (69) with N|N;rcases step53 w (85) with O|O;exact jLb fun A=>FQ.f5 Y3 1 h.q.ha hg high.eq W N O;linarith only[e5,e7,e6,e3,e2,e8,ut,high.eq,V,W,l,s,a6,F,I,O];linarith only[e5,e7,e6,e4,h.q.ha,e3,e2,e8,ut,high.eq,V,l,eq7,a6,F,N];linarith only[e5,e7,e6,e4,e3,e2,e8,ut,high.eq,V,W,l,s,a6,F,I];rcases ubS h.q.hp (by decide) (21) with I|I;exact jLb fun A=>FQ.f7 Y4 0 e9 g2 hg high.eq high.w2 F U I;linarith only[e5,e7,e6,e4,e3,e2,e8,ie,high.eq,V,W,l,F,U,c4,I];rcases h.vCases with F|⟨F,U,b7,b6,c9,c4⟩;rcases step53 k (69) with I|I;exact jLb fun A=>FQ.f8 YX 2 e9 lm high.eq V W s F I;linarith only[e5,e7,e6,e9,e4,e3,e2,e8,ut,yn,ya,high.eq,V,l,eq7,F,I];exact jLb fun A=>FQ.f6 YZ 0 e9 e4 high.w2 a6 F U;rcases h.vCases with F|⟨F,U,b7,b6,c9,c4⟩;rcases ubS (ubj a) (by decide) (0) with I|I;exact jLb fun A=>FQ.f8 YX 3 g1 ay ie lm high.eq s I;rcases step53 p (1031) with N|N;rcases step53 w (86) with O|O;exact jLb fun A=>FQ.f10 Ja 0 g0 g1 ya hg ie high.eq W b8 I N O;rcases step53 r (44) with J|J;linarith only[e5,e7,e6,e3,e2,e8,ut,ie,lm,high.eq,V,W,l,F,O,J];linarith only[e5,e7,e6,g0,e4,e3,e2,e8,ut,high.w5,V,W,l,F,J];rcases step53 w (86) with O|O;exact jLb fun A=>FQ.f6 YZ 1 g0 ya hg high.eq s I O;rcases step53 r (44) with J|J;linarith only[e5,e7,e6,e3,e2,e8,ut,ie,lm,high.eq,V,W,l,F,O,J];linarith only[e5,e7,e6,g0,e4,e3,e2,e8,ut,high.w5,V,W,l,F,J];exact jLb fun A=>FQ.f6 YZ 2 ie high.w2 s F U;rcases h.vCases with F|⟨F,U,b7,b6,c9,c4⟩;rcases ubS (ubj a) (by decide) (0) with I|I;exact jLb fun A=>FQ.f8 YX 3 g1 ay ie lm high.eq s I;rcases step53 p (1031) with N|N;rcases step53 w (86) with O|O;exact jLb fun A=>FQ.f10 Ja 0 g0 g1 ya hg ie high.eq W b8 I N O;rcases step53 r (44) with J|J;linarith only[e5,e7,e6,e3,e2,e8,ut,ie,lm,high.eq,V,W,l,F,O,J];linarith only[e5,e7,e6,g0,e4,e3,e2,e8,ut,high.w5,V,W,l,F,J];rcases step53 w (86) with O|O;exact jLb fun A=>FQ.f6 YZ 1 g0 ya hg high.eq s I O;rcases step53 r (44) with J|J;linarith only[e5,e7,e6,e3,e2,e8,ut,ie,lm,high.eq,V,W,l,F,O,J];linarith only[e5,e7,e6,g0,e4,e3,e2,e8,ut,high.w5,V,W,l,F,J];exact jLb fun A=>FQ.f6 YZ 2 ie high.w2 s F U
    ·linarith only[e5,e7,e6,e9,e4,e3,e2,un,ut,uv,high.w2,high.w5,V,l,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 V with D|⟨D,s⟩|D;linarith only[e7,e6,e4,e3,h.so,e2,un,ut,uv,ie,la,high.eq,V,b2,y,D];linarith only[e6,e4,e3,h.so,e2,un,ut,uv,ie,la,high.eq,V,b2,y,D,s];linarith only[e7,e6,e9,e4,e3,e2,un,ut,uv,high.w2,high.w5,V,b2,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 V with D|⟨D,s,a6⟩|D;linarith only[e7,e6,e4,e3,h.so,e2,un,ut,uv,ie,la,high.eq,V,b2,y,D];rcases h.vCases with F|⟨F,U,b7,b6,c9,c4⟩;linarith only[e4,e3,h.so,e2,un,ut,lm,la,high.eq,high.w2,V,b2,y,s,a6,F];rcases ubS h.q.hp (by decide) (64) with I|I;exact jLb fun A=>FQ.f7 Y4 1 e9 g2 high.eq high.w2 V F U I;linarith only[e4,e3,e2,e8,ie,high.eq,V,b2,y,D,s,a6,F,U,c4,I];linarith only[e7,e6,e9,e4,e3,e2,un,ut,uv,high.w2,high.w5,V,b2,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e7,e6,e9,e4,e3,h.so,e2,un,ut,uv,av,cm,high.eq,high.w2,b2,y]
theorem uBXB:Rules53 .p 64 ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.bi
  have e4:=h.pay.pole.1
  have e5:=h.cz
  have e6:=h.q.hv.1
  have e7:=h.q.he.2
  have e8:=h.q.hL
  have e9:=h.q.hX
  have f0:=h.q.hi
  have g0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o,j,a5,c0⟩|⟨o,j,a5,c0,c7⟩|⟨o,j⟩|⟨o,j,a5⟩|⟨o,j⟩|⟨o,j,a5⟩|⟨o,j,a5⟩|⟨o,j⟩
  ·rcases h.ucJ with ⟨D,s⟩|⟨D,s⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8⟩;linarith only[e2,e6,e3,g0,e5,un,yn,ez,ezr,erz,o,j,a5,c0,D];rcases step53 r (0) with F|F;linarith only[e2,f0,e3,g0,e5,e4,re,ut,yn,ezr,o,j,a5,c0,F];linarith only[e2,e7,e6,e3,e5,e4,ut,yn,ez,erz,o,j,a5,c0,F];linarith only[e2,e7,f0,e6,e3,e5,e4,ut,ay,erz,o,j,a5,c0,s,a6];linarith only[e2,e7,f0,e6,e3,e5,e4,ut,ay,erz,o,j,a5,c0,s,a6];linarith only[e2,e7,f0,e6,e3,e5,e4,ut,ay,erz,o,j,a5,c0,s,a6];linarith only[e2,e7,f0,e6,e3,e5,e4,ut,ay,erz,o,j,a5,c0,s,a6];linarith only[e2,e7,f0,e6,e3,e5,e4,ut,ay,erz,o,j,a5,c0,s,a6]
  ·rcases h.ucJ with ⟨D,s⟩|⟨D,s⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8⟩;linarith only[e2,e6,e3,g0,un,yn,ez,ezr,erz,o,j,a5,c0,c7,D];rcases step53 r (0) with F|F;linarith only[e2,f0,e3,g0,e4,re,ut,yn,ezr,o,j,a5,c0,c7,F];linarith only[e2,e7,e6,e3,e4,ut,yn,ez,erz,o,j,a5,c0,c7,F];linarith only[e2,e7,f0,e6,e3,e4,ut,ay,erz,o,j,a5,c0,c7,s,a6];linarith only[e2,e7,f0,e6,e3,e4,ut,ay,erz,o,j,a5,c0,c7,s,a6];linarith only[e2,e7,f0,e6,e3,e4,ut,ay,erz,o,j,a5,c0,c7,s,a6];linarith only[e2,e7,f0,e6,e3,e4,ut,ay,erz,o,j,a5,c0,c7,s,a6];linarith only[e2,e7,f0,e6,e3,e4,ut,ay,erz,o,j,a5,c0,c7,s,a6]
  ·linarith only[e2,e8,e9,e6,h.q.hr,e3,e5,re,un,ut,yn,ez,erz,o,j]
  ·linarith only[e2,e8,e9,e6,h.q.hr,e3,re,un,ut,yn,ez,erz,o,j,a5]
  ·linarith only[e2,e8,e9,e6,h.q.hr,e3,e5,re,un,ut,yn,ez,erz,o,j]
  ·linarith only[e2,e8,e7,e6,e3,e5,un,ut,yn,ez,kz,kwz,o,j,a5]
  ·linarith only[e2,e8,e9,e7,e6,e3,un,ut,yn,ez,kz,kwz,o,j,a5]
  ·rcases ubS h.q.hp (by decide) (15) with D|D
   ·exact jLb fun A=>FQ.f6 YZ 3 e6 ez kwz o D
   ·rcases ubV hb0 (by decide) (-3) with F|F
    ·linarith only[e2,e8,e9,e7,e6,e3,g0,e5,un,ut,yn,ez,kwz,j,F]
    ·rcases h.ucJ with ⟨I,a4⟩|⟨I,a4⟩|⟨I,a4,b5,c2⟩|⟨I,a4,b5,c2⟩|⟨I,a4,b5,c2⟩|⟨I,a4,b5,c2⟩|⟨I,a4,b5,c2⟩
     ·linarith only[e2,e8,e9,f0,e3,g0,e5,av,uk,ay,ez,az,j,D,F,I]
     ·rcases ubS (ubj a) (by decide) (0) with N|N
      ·rcases h.vCases with O|⟨O,a2,c5,c6,d2,e0⟩
       ·rcases step53 w (0) with J|J;linarith only[e2,e8,e9,f0,h.q.hK,e3,e5,e4,ut,yn,j,D,F,O,J];linarith only[e2,e8,e9,e6,h.q.hv.2,g0,e5,e4,ut,ay,ez,o,j,a4,N,J]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
        linarith only[e2,e8,e9,h.q.hv.2,e3,e5,e4,yn,kz,o,j,D,O,e0,ve]
      ·rcases step53 w (0) with O|O
       ·rcases h.vCases with J|⟨J,B,a9,b1,c3,e1⟩
        ·linarith only[e2,e8,e9,f0,e3,e5,e4,ut,kwz,j,D,F,N,O,J]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
         exact jLb fun A=>FQ.f2 Y2 1 ya N B
       ·rcases step53 k (0) with J|J;linarith only[e2,e8,e9,e6,e3,g0,e5,e4,ut,ez,o,j,N,O,J];linarith only[e2,e8,e9,f0,e3,g0,e5,e4,ut,ez,o,j,N,O,J]
     ·linarith only[e2,e8,e9,e7,h.b0,e3,g0,e5,e4,ut,ay,ez,o,j,a4,b5]
     ·linarith only[e2,e8,e9,e7,h.b0,e3,g0,e5,e4,ut,ay,ez,o,j,a4,b5]
     ·linarith only[e2,e8,e9,e7,h.b0,e3,g0,e5,e4,ut,ay,ez,o,j,a4,b5]
     ·linarith only[e2,e8,e9,e7,h.b0,e3,g0,e5,e4,ut,ay,ez,o,j,a4,b5]
     ·linarith only[e2,e8,e9,e7,h.b0,e3,g0,e5,e4,ut,ay,ez,o,j,a4,b5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hX
  have e3:=h.q.he.2
  have e4:=h.cz
  have e5:=h.bi
  have e6:=h.so
  have e7:=h.q.hi
  have e8:=h.q.hv.1
  have g1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨o,j⟩|⟨o,j,a5⟩|⟨o,j,a5⟩|⟨o,j⟩;rcases hf with D|D;linarith only[h.q.hL,e2,e3,h.q.hv.2,h.q.hK,e5,e6,e4,un,ut,uv,yn,cm,hg,j,D];linarith only[h.q.hL,e2,e3,e8,h.q.ha,h.b0,e5,e6,e4,un,ut,yn,cm,hg,o,j,D];rcases hf with D|D;linarith only[h.q.hL,e2,e3,e8,h.q.hv.2,e5,e6,e4,un,ut,yn,cm,hg,j,a5,D];linarith only[h.q.hL,e2,e3,e8,h.q.ha,h.b0,e5,e6,e4,un,ut,yn,cm,hg,j,a5,D];rcases hf with D|D;linarith only[e2,e3,e8,h.q.hv.2,e5,e6,e4,un,ut,yn,cm,hg,o,j,a5,D];rcases h.vCases with F|⟨F,U,b7,b6,c9,c4⟩;rcases h.bucket hg with I|⟨I,a4⟩|⟨I,a4⟩|⟨I,a4⟩;rcases step53 k (32) with N|N;rcases step53 b (0) with O|O;linarith only[h.q.hc,e2,e7,e8,e4,un,ut,yn,ef,her,o,j,a5,I,N,O];linarith only[h.q.hc,e2,e3,e5,e4,un,ut,yn,her,hw,o,j,a5,F,I,O];linarith only[h.q.hc,e2,e3,e7,e5,e4,un,ut,yn,her,o,j,a5,F,I,N];linarith only[e2,e3,e7,e8,h.q.ha,e5,e6,e4,un,ut,yn,o,j,a5,D,I,a4];linarith only[e2,e3,e7,e8,h.q.ha,e5,e6,e4,un,ut,yn,o,j,a5,D,I,a4];linarith only[e2,e3,e7,e8,h.q.ha,e5,e6,e4,un,ut,yn,o,j,a5,D,I,a4];rcases step53 r (65) with I|I;exact jLb fun A=>FQ.f5 Y3 2 hg o D U b6 I;rcases h.bucket hg with N|⟨N,a3⟩|⟨N,a3⟩|⟨N,a3⟩;rcases ubS h.q.hp (by decide) (32) with O|O;exact jLb fun A=>FQ.f2 Y2 2 e3 I O;linarith only[h.q.hc,e2,e3,e7,e5,e6,e4,g1,yn,o,j,a5,F,c4,N,O];linarith only[e2,e3,e7,e5,e6,e4,g1,yn,o,j,a5,D,F,U,c4,N,a3];linarith only[e2,e3,e7,e5,e6,e4,g1,yn,o,j,a5,D,F,U,c4,N,a3];linarith only[e2,e3,e7,e5,e6,e4,g1,yn,o,j,a5,D,F,U,c4,N,a3];linarith only[h.q.hL,e2,e3,e7,e5,e4,un,ut,uv,yn,cm,ef,gr,hw,o,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.cz
  have e3:=h.q.he.2
  have e4:=h.q.hc
  have e5:=h.bi
  have e6:=h.so
  have e7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with V|V
  ·specialize eqn V
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨W,l⟩|⟨W,l,a7,c1⟩|⟨W,l,a7,c1⟩|⟨W,l,a7⟩
   ·rcases nu with D|D;linarith only[e4,e3,e7,h.q.ha,e5,e6,e2,un,ut,yn,hg,hk,hs,hL,hX,W,l,D];linarith only[e4,e3,e7,h.q.hv.2,e5,e6,e2,un,ut,yn,hg,hk,hL,hX,W,l,D]
   ·rcases nu with D|D;linarith only[e4,e3,e7,h.q.ha,e5,e6,e2,un,ut,yn,hg,hk,hs,W,l,a7,c1,D];linarith only[e4,e3,e7,h.q.hv.2,e5,e6,e2,un,ut,yn,hg,hk,W,l,a7,c1,D]
   ·rcases nu with D|D;linarith only[e4,e3,e7,h.q.ha,e5,e6,e2,un,ut,yn,hg,hk,hs,W,l,a7,c1,D];linarith only[e4,e3,e7,h.q.hv.2,e5,e6,e2,un,ut,yn,hg,hk,W,l,a7,c1,D]
   ·rcases h.vCases with D|⟨D,s,a6,b8,d1,c8⟩
    ·rcases step53 w (0) with F|F;linarith only[e4,h.q.hi,h.q.hr,e5,e2,re,un,ut,yn,hk,V,W,l,a7,D,F];rcases step53 b (0) with I|I;rcases step53 k (0) with N|N;rcases step53 i (0) with O|O;exact jLb fun A=>FQ.f5 Y3 3 e7 h.b0 e6 F N O;linarith only[e4,e3,e6,e2,re,un,ut,yn,hk,V,W,l,a7,D,I,O];linarith only[e4,e3,h.q.hi,e2,un,ut,yn,hk,V,W,l,a7,D,F,I,N];rcases step53 w (1) with N|N;linarith only[e4,e5,e2,re,un,ut,yn,ie,hk,V,W,l,a7,D,I,N];linarith only[e4,e3,e7,h.q.hv.2,e5,e6,e2,un,ut,yn,hk,V,W,l,a7,N]
    ·have vr:=hv D
     rcases ubS h.q.hp (by decide) (0) with F|F;exact jLb fun A=>FQ.f2 Y2 0 e3 vr F;linarith only[e4,e3,h.q.hi,e5,e6,e2,h.pay.pole.1,yn,hs,V,W,l,a7,D,c8,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[e3,h.q.hi,e7,h.q.ha,e5,e6,e2,un,ut,yn,cm,hk,hX,lmu,xmu,V,y,D];linarith only[e3,e5,e6,e2,re,un,ut,ue,yn,cm,hk,rv,lmu,xmu,V,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.he.2
  have e3:=h.cz
  have e4:=h.bi
  have e5:=h.q.hv.1
  have e6:=h.q.hX
  have e7:=h.q.hL
  have e8:=h.pay.pole.1
  have e9:=h.so
  have f0:=h.q.hi
  have g0:=h.q.hc
  have g1:=h.q.hv.2
  have g3:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,b2⟩|⟨V,b2⟩|⟨V,b2⟩
  ·specialize one V
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨W,l,a7,c1⟩|⟨W,l,a7⟩|⟨W,l,a7⟩|⟨W,l⟩|⟨W,l,a7,c1⟩|⟨W,l,a7⟩|⟨W,l,a7,_⟩|⟨W,l⟩
   ·exact jLb fun A=>FQ.f8 YX 0 e5 g1 g3 h.b0 e9 hg hw high.eq W
   ·exact jLb fun A=>FQ.f8 YX 1 e5 g1 g3 h.b0 e9 hg hw high.eq W
   ·rcases ubS h.q.hp (by decide) (31) with D|D;exact jLb fun A=>FQ.f9 Y9 0 e2 e5 g1 g3 h.b0 e9 hg high.eq W D;exact jLb fun A=>FQ.f7 Y4 2 e5 g1 h.b0 e9 ie hw W D
   ·linarith only[g0,e7,e6,e2,e5,h.b0,e4,e9,e3,un,ut,yn,hg,la,high.eq,W,l]
   ·rcases ubS h.q.hp (by decide) (25) with D|D;linarith only[g0,e2,e5,g1,e4,e3,un,ut,yn,hg,la,high.eq,W,l,a7,c1,D];linarith only[g0,e2,h.b0,e4,e9,e3,un,ut,uv,ay,high.eq,V,W,l,a7,c1,D]
   ·rcases step53 w (83) with D|D;linarith only[g0,e7,e2,e5,h.b0,e4,e3,un,ut,yn,hg,la,high.eq,W,l,a7,D];linarith only[g0,e7,e2,e5,e4,e9,e3,un,ut,yn,ie,V,W,l,a7,D]
   ·linarith only[g0,e6,e2,f0,e4,e3,un,ut,yn,ay,lm,high.eq,high.w2,V,W,l,a7]
   ·rcases se V W with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,s⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8⟩|⟨D,s,a6,b8,d1⟩|⟨D,s,a6,b8,d1⟩;linarith only[g0,e7,e6,e2,g1,e4,e3,uv,av,ay,lm,high.eq,high.w2,V,W,l,D];rcases ubS h.q.hp (by decide) (20) with F|F;exact jLb fun A=>FQ.f6 YZ 4 e2 e5 g1 g3 hg lm F;rcases h.vCases with I|⟨I,a4,b5,c2,d3,d5⟩;rcases step53 a (0) with N|N;rcases step53 k (69) with O|O;linarith only[g0,e7,e6,e4,e3,e8,ut,yn,lm,high.eq,V,W,l,F,I,N,O];linarith only[g0,e7,e6,e2,f0,g3,e4,e3,e8,ut,yn,high.eq,V,l,eq7,I,O];linarith only[g0,e7,e6,e2,e4,e3,e8,ut,yn,high.eq,V,W,l,s,a6,I,N];linarith only[g0,e7,e6,e2,f0,e4,e3,e8,yn,high.eq,high.w2,V,W,l,I,a4,d5];rcases h.vCases with F|⟨F,U,b7,b6,c9,c4⟩;rcases step53 b (0) with I|I;rcases step53 k (69) with N|N;exact jLb fun A=>FQ.f8 YX 2 e2 lm high.eq V W s F N;linarith only[g0,e7,e6,e2,f0,g3,e3,e8,ut,yn,high.eq,V,l,eq7,F,I,N];exact jLb fun A=>FQ.f4 Y8 0 e2 e4 s F I;exact jLb fun A=>FQ.f6 YZ 0 e2 f0 high.w2 a6 F U;rcases ubS (ubj a) (by decide) (0) with F|F;exact jLb fun A=>FQ.f8 YX 3 e5 ay ie lm high.eq s F;rcases step53 k (68) with I|I;exact jLb fun A=>FQ.f8 YX 4 e5 g1 ie lm high.eq V W I;linarith only[g0,e7,e6,e4,e3,e8,ut,ie,lm,high.eq,V,l,eq7,s,a6,F,I];rcases ubS (ubj a) (by decide) (0) with F|F;exact jLb fun A=>FQ.f8 YX 3 e5 ay ie lm high.eq s F;rcases step53 k (68) with I|I;exact jLb fun A=>FQ.f8 YX 4 e5 g1 ie lm high.eq V W I;linarith only[g0,e7,e6,e4,e3,e8,ut,ie,lm,high.eq,V,l,eq7,s,a6,F,I]
    ·linarith only[g0,e7,e6,e2,f0,e4,e3,un,ut,yn,ay,lm,high.eq,high.w2,V,l,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with D|⟨D,s,a6,b8,d1,c8⟩;rcases hb2 V with F|⟨F,U⟩|F;linarith only[e7,e6,e2,f0,e5,e4,e9,e3,un,ut,yn,la,high.eq,V,b2,y,F];linarith only[e6,e2,f0,e5,e4,e9,e3,un,ut,yn,la,high.eq,V,b2,y,F,U];linarith only[e7,e6,e2,g1,e4,e3,un,ut,yn,lm,high.eq,high.w2,V,b2,y,D,F];rcases hb2 V with F|⟨F,U⟩|F;linarith only[e7,e6,e2,f0,e4,e9,e3,e8,yn,high.eq,V,b2,y,D,s,c8,F];linarith only[e6,e2,f0,e4,e9,e3,e8,yn,high.eq,V,b2,y,D,s,c8,F,U];linarith only[e7,e6,e2,f0,e4,e3,e8,yn,high.eq,high.w2,V,b2,y,D,s,c8,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 V with D|⟨D,s,a6⟩|D;linarith only[e7,e6,e2,e5,h.b0,e4,e9,e3,un,ut,yn,la,high.eq,V,b2,y,D];rcases h.vCases with F|⟨F,U,b7,b6,c9,c4⟩;rcases h.ubv high with ⟨I,a4⟩|⟨I,a4,b5,c2⟩|⟨I,a4,b5,c2⟩|⟨I,a4,b5,c2,d3⟩|⟨I,a4,b5,c2,d3⟩;linarith only[e2,e4,e9,e3,av,yn,lm,la,high.eq,V,b2,y,D,s,a6,F,I];rcases ubS h.q.hp (by decide) (63) with N|N;exact jLb fun A=>FQ.f6 YZ 5 e2 e5 g1 g3 lm V N;rcases step53 r (128) with O|O;linarith only[e5,e4,e3,e8,ut,yn,ie,high.w2,V,b2,y,D,s,a6,N,O];linarith only[e2,e4,e3,e8,ut,yn,ay,high.eq,V,b2,y,D,s,a6,F,b5,O];rcases step53 b (0) with N|N;rcases ubS h.q.hp (by decide) (63) with O|O;exact jLb fun A=>FQ.f7 Y4 3 e2 g3 lm high.eq high.w2 V a4 O;rcases h.ueM high with ⟨J,B⟩|J|⟨J,B,a9,b1⟩|⟨J,B,a9,b1⟩;exact jLb fun A=>FQ.f1 JI 0 I J;rcases step53 w (256) with K|K;linarith only[f0,e3,e8,ut,yn,high.eq,V,b2,y,D,s,a6,F,b5,N,O,K];exact jLb fun A=>FQ.f9 Y9 1 e5 h.b0 e9 high.eq V D a4 O J K;linarith only[f0,e3,e8,ut,ay,high.eq,V,b2,y,D,s,a6,F,a4,N,B,a9];rcases ubS (ubj a) (by decide) (0) with K|K;exact jLb fun A=>FQ.f2 Y2 3 ay B K;rcases step53 k (128) with S|S;linarith only[e2,e5,e9,e3,e8,ut,lm,V,b2,y,D,s,a6,N,B,K,S];linarith only[e2,f0,e3,e8,ut,high.eq,V,b2,y,D,s,a6,F,N,B,K,S];exact jLb fun A=>FQ.f4 Y8 1 e2 e4 F a4 N;linarith only[e5,g1,e9,e3,e8,ut,ay,ie,lm,high.eq,V,b2,y,D,s,a6,a4];linarith only[e5,g1,e9,e3,e8,ut,ay,ie,lm,high.eq,V,b2,y,D,s,a6,a4];linarith only[e2,f0,e4,e3,e8,yn,high.eq,high.w2,V,b2,y,D,s,a6,F,U,c4];linarith only[e7,e6,e2,f0,e4,e3,un,ut,yn,ay,lm,high.eq,high.w2,V,b2,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e7,e6,e2,f0,e4,e9,e3,un,ut,yn,lm,la,high.eq,high.w2,V,b2,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsBranchP64Cert0x66
section ProofsBranchE32Cert1x66
namespace ProximityPrize.SubmissionBinaryLower
private def Yw:FQ.R:=.le WGe QJ
private def Yx:FQ.R:=.le Xij WN
private def Ys:FQ.R:=.le XLQ (.sub Xgi Q3)
private def Yt:FQ.R:=.le Q5 QJX
private def Yu:FQ.R:=.le QJ QFb
private def Yv:FQ.R:=.le Qrh (.add (.add (.add Qcz QfA) (.mul 7 Q5)) V5)
private abbrev Jb:List FQ.C:=[⟨[Vi,Qmn],[1,1]⟩,⟨[W9,WE5],[1,1]⟩,⟨[Zh,Vi],[1,1]⟩,⟨[Vi,Yt],[1,1]⟩]
private theorem YS:FQ.allOk 1 Jb=true:=by decide +kernel
private abbrev Jc:List FQ.C:=[⟨[Qjd,Vi,Qgx],[1,1,1]⟩,⟨[Qjd,XdR,Wbh],[1,1,1]⟩,⟨[QbV,Vr6,XF4],[1,1,1]⟩,⟨[Qjd,WE5,Wbh],[1,1,1]⟩,⟨[Qjd,Wbh,WE5],[1,1,1]⟩,⟨[Qjd,Vsx,XF5],[1,1,1]⟩,⟨[Qjd,Vsz,Xfa],[1,1,1]⟩]
private theorem YO:FQ.allOk 2 Jc=true:=by decide +kernel
private abbrev Ji:List FQ.C:=[⟨[Qa,WP,QBe,Qr],[2,1,1,3]⟩]
private theorem Y6:FQ.allOk 3 Ji=true:=by decide +kernel
private abbrev Jj:List FQ.C:=[⟨[WjT,Yw,Xo,Qxg,Qa3,Yx],[1,1,1,2,1,1]⟩,⟨[Qk,WjT,Qxg,Wkq,VbD,VcJ],[4,1,2,1,3,2]⟩]
private theorem YY:FQ.allOk 5 Jj=true:=by decide +kernel
private abbrev Jk:List FQ.C:=[⟨[Xo,Qw,QwE,QlY,WP,Qgt,Xfe],[19,6,8,2,3,3,12]⟩,⟨[Xo,QwE,QlY,WP,Qgt,ZQV,Yu],[7,8,2,3,3,6,12]⟩,⟨[Xo,QwE,QlY,WP,Qgt,Vna,Vcb],[19,8,2,3,3,6,12]⟩,⟨[Qk,WkI,QK4,QY9,Wkq,Wxv,VbD],[4,2,1,2,1,2,3]⟩]
private theorem YV:FQ.allOk 6 Jk=true:=by decide +kernel
private abbrev Jl:List FQ.C:=[⟨[Qa,Qhj,QZa,WP,We,Qgt,Qll,XFz],[8,3,6,4,6,1,3,9]⟩,⟨[Qk,Qew,QkY,Qhj,We,Qk9],[3,3,1,2,1,2]⟩,⟨[Qk,Qew,QkY,Qhj,XGL,Qk9],[3,3,1,2,1,2]⟩,⟨[Qk,QjP,Qew,Qhj,ZdT,Ys,Qk9,Vcb],[12,2,8,(-1),2,4,3,3]⟩,⟨[Qa,Qhj,QZa,WP,Qll,Qgt,Vs2,VuK],[8,3,6,4,3,1,9,6]⟩,⟨[Qk,Xe,QjP,Qew,Qhj,Q2O,Vsy,Vul],[5,3,6,2,(-5),1,5,9]⟩]
private theorem YR:FQ.allOk 7 Jl=true:=by decide +kernel
private abbrev Jm:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,Xew,ZQF],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qf9,QiQ,Xew,XeN],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[Qd4,QEL,Qtp,Zea,QHO,WP,QhH,VcB],[7,2,6,3,4,3,3,6]⟩,⟨[Qk,Qgw,Zea,QHO,Zv,VbE,Yv,Qg3,Vuo],[14,14,5,8,4,2,2,12,10]⟩]
private theorem YW:FQ.allOk 8 Jm=true:=by decide +kernel
private abbrev Jo:List FQ.C:=[⟨[Qj,Qk,QcZ,Qnk,Qmo,Zvk,Vsf,QnY,WET,QD],[7,1,1,3,2,1,5,2,4,3]⟩]
private theorem Y7:FQ.allOk 9 Jo=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem uCns:EvenRules53 32 ⟨224498208,107239096,-115101627,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.q.hv.1
  have e4:=h.bi
  have e5:=h.so
  have e6:=h.pay.pole.1
  have e8:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with D|D|D;rcases h.ucJ with ⟨F,U⟩|⟨F,U⟩|⟨F,U,b7,b6⟩|⟨F,U,b7,b6⟩|⟨F,U,b7,b6⟩|⟨F,U,b7,b6⟩|⟨F,U,b7,b6⟩;linarith only[e2,e3,h.b0,e4,e5,un,yn,ay,erz,az,D,F];rcases step53 w (0) with I|I;linarith only[e2,h.q.hi,e3,e4,e6,un,yn,ezr,kwz,D,I];rcases ubS h.q.hp (by decide) (0) with N|N;linarith only[e2,e3,e5,e6,un,ay,ez,erz,D,U,I,N];linarith only[e2,e8,e3,h.b0,e4,e5,e6,un,ay,erz,U,N];rcases ubS (ubj a) (by decide) (1) with I|I;linarith only[e2,e3,e4,e5,e6,un,ay,erz,az,D,U,I];linarith only[e2,e8,e3,h.b0,e4,e5,e6,un,ya,D,U,I];rcases ubS (ubj a) (by decide) (1) with I|I;linarith only[e2,e3,e4,e5,e6,un,ay,erz,az,D,U,I];linarith only[e2,e8,e3,h.b0,e4,e5,e6,un,ya,D,U,I];rcases ubS (ubj a) (by decide) (1) with I|I;linarith only[e2,e3,e4,e5,e6,un,ay,erz,az,D,U,I];linarith only[e2,e8,e3,h.b0,e4,e5,e6,un,ya,D,U,I];rcases ubS (ubj a) (by decide) (1) with I|I;linarith only[e2,e3,e4,e5,e6,un,ay,erz,az,D,U,I];linarith only[e2,e8,e3,h.b0,e4,e5,e6,un,ya,D,U,I];rcases ubS (ubj a) (by decide) (1) with I|I;linarith only[e2,e3,e4,e5,e6,un,ay,erz,az,D,U,I];linarith only[e2,e8,e3,h.b0,e4,e5,e6,un,ya,D,U,I];linarith only[e2,h.q.he.1,e3,h.b0,e4,e5,un,ut,ay,erz,az,D];linarith only[e2,e8,e3,h.b0,e4,e5,un,ut,yn,kwz,D]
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
  have e2:=h.bi
  have e3:=h.pay.pole.1
  have e4:=h.q.hc
  have e5:=h.q.hv.1
  have e6:=h.q.he.1
  have e7:=h.q.hi
  have e8:=h.so
  have e9:=h.q.he.2
  have f0:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with D|D
  ·rcases step53 w (38) with F|F;rcases ubV hb0 (by decide) (1) with I|I;linarith only[e9,e5,e8,un,ut,yn,cm,hg,ie,la,hw,high.eq,I];linarith only[e7,e2,e8,un,ut,av,yn,cm,hg,ie,high.eq,F,I];rcases h.ueM high.toHigh53 with ⟨I,a4⟩|I|⟨I,a4,b5,c2⟩|⟨I,a4,b5,c2⟩;linarith only[e6,e5,h.b0,e2,e8,un,ay,cm,hg,high.eq,D,F,I];rcases h.bucket hg with N|⟨N,a3⟩|⟨N,a3⟩|⟨N,a3⟩;rcases step53 e (0) with O|O;exact jLb fun A=>FQ.f9 Y7 0 e5 h.b0 e8 ie high.eq D F I N O;rcases ubS h.q.hp (by decide) (12) with J|J;linarith only[e4,e9,e5,f0,un,ut,yn,hg,la,high.eq,D,F,J];exact jLb fun A=>FQ.f5 YY 0 high.eq F I N O J;linarith only[e9,e5,e8,un,ut,yn,ie,la,hw,high.eq,D,N,a3];exact jLb fun A=>FQ.f8 YW 0 e5 f0 h.q.ha h.b0 e8 hw high.eq D N;exact jLb fun A=>FQ.f8 YW 1 e5 f0 h.q.ha h.b0 e8 hw high.eq D N;rcases ubS (ubj a) (by decide) (0) with N|N;exact jLb fun A=>FQ.f2 YO 0 ay a4 N;rcases ubS h.q.hp (by decide) (13) with O|O;rcases step53 k (19) with J|J;linarith only[e5,e2,e8,e3,un,cm,hg,ie,high.eq,D,a4,N,J];rcases h.vCases with K|⟨K,d4,d6,d7,d8,d9⟩;linarith only[e9,e7,e2,e3,un,cm,hg,D,N,O,J,K];exact jLb fun A=>FQ.f1 YS 0 a4 d4;rcases ubS (ubj a) (by decide) (1) with J|J;linarith only[e6,e5,h.b0,e2,e8,e3,un,ay,cm,high.eq,D,O,J];linarith only[e6,e5,h.b0,e2,e8,e3,un,cm,hg,D,O,J];linarith only[e9,e5,h.b0,e2,e8,e3,un,ay,cm,hg,high.eq,D,b5]
  ·rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩
   ·rcases h.vCases with I|⟨I,a4,b5,c2,d3,d5⟩
    ·rcases h.ueM high.toHigh53 with ⟨N,a3⟩|N|⟨N,a3,b3,d0⟩|⟨N,a3,b3,d0⟩
     ·linarith only[e4,e6,e2,un,ay,ie,lm,high.eq,high.w5,D,F,I,N]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with O|O|O;rcases h.ubv high.toHigh53 with ⟨J,B⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1,c3⟩|⟨J,B,a9,b1,c3⟩;linarith only[e4,e6,e7,e2,un,yn,lm,high.eq,D,F,I,N,J];rcases ubS h.q.hp (by decide) (10) with K|K;linarith only[e4,e5,e2,e3,un,yn,high.eq,high.w2,D,F,B,a9,K];linarith only[e4,e7,e5,e2,e3,un,yn,ie,high.eq,D,F,N,K];rcases ubS h.q.hp (by decide) (10) with K|K;exact jLb fun A=>FQ.f6 YV 0 e9 h.q.ha hg lm I B K;exact jLb fun A=>FQ.f7 YR 0 e7 high.eq F I N B a9 K;exact jLb fun A=>FQ.f7 YR 1 e5 ie lm high.eq N B;exact jLb fun A=>FQ.f7 YR 1 e5 ie lm high.eq N B;rcases h.ubv high.toHigh53 with ⟨J,B⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1,c3⟩|⟨J,B,a9,b1,c3⟩;linarith only[e4,e6,e7,e2,un,yn,lm,high.eq,D,F,I,O,J];rcases ubS h.q.hp (by decide) (10) with K|K;linarith only[e4,f0,h.q.ha,e2,e3,un,yn,lm,high.eq,D,F,I,K];linarith only[e4,e6,e7,e2,e3,un,yn,high.eq,D,F,I,O,K];linarith only[e4,e7,e2,e3,un,yn,lm,high.eq,D,F,I,O,B];exact jLb fun A=>FQ.f7 YR 2 e5 ie lm high.eq O B;exact jLb fun A=>FQ.f7 YR 2 e5 ie lm high.eq O B;exact jLb fun A=>FQ.f1 YS 1 N O
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with O|O|O;rcases h.ubv high.toHigh53 with ⟨J,B⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1,c3⟩|⟨J,B,a9,b1,c3⟩;exact jLb fun A=>FQ.f1 YS 2 N J;linarith only[e4,e7,e2,e3,un,ay,high.eq,D,F,I,a3,b3,B];linarith only[e4,e7,e2,e3,un,ay,high.eq,D,F,I,a3,b3,B];rcases ubS h.q.hp (by decide) (11) with K|K;exact jLb fun A=>FQ.f7 YR 3 e5 hg ie high.eq a3 b3 B K;linarith only[e4,e6,e2,e3,un,ay,ie,high.eq,D,F,I,b3,K];rcases ubS h.q.hp (by decide) (11) with K|K;exact jLb fun A=>FQ.f7 YR 3 e5 hg ie high.eq a3 b3 B K;linarith only[e4,e6,e2,e3,un,ay,ie,high.eq,D,F,I,b3,K];exact jLb fun A=>FQ.f1 YS 3 a3 O;linarith only[e4,e6,e2,e3,un,ay,ie,high.eq,D,F,I,b3,O]
     ·rcases h.ubv high.toHigh53 with ⟨O,a2⟩|⟨O,a2,c5,c6⟩|⟨O,a2,c5,c6⟩|⟨O,a2,c5,c6,d2⟩|⟨O,a2,c5,c6,d2⟩
      ·exact jLb fun A=>FQ.f1 YS 2 N O
      ·linarith only[e4,e7,e2,e3,un,ay,high.eq,D,F,I,a3,a2,c5]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with J|J|J;rcases step53 a (3) with K|K;rcases step53 p (53) with S|S;rcases step53 k (26) with Q|Q;exact jLb fun A=>FQ.f8 YW 2 e9 lm high.eq D F I a2 Q;linarith only[e4,e9,e2,e3,un,ay,lm,high.eq,F,I,d0,K,S,Q];rcases step53 e (0) with Q|Q;exact jLb fun A=>FQ.f3 Y6 0 e7 I a2 Q;linarith only[e4,e2,e3,un,ay,lm,high.eq,high.w5,D,F,I,K,Q];rcases ubS (ubj a) (by decide) (1) with S|S;exact jLb fun A=>FQ.f2 YO 1 ay K S;rcases step53 r (23) with Q|Q;exact jLb fun A=>FQ.f6 YV 1 e9 hg lm I a2 K Q;rcases step53 p (35) with a0|a0;rcases ubS h.q.hp (by decide) (11) with a1|a1;exact jLb fun A=>FQ.f2 YO 2 e9 Q a1;linarith only[e4,e2,e3,un,ay,high.eq,high.w5,D,F,I,a2,J,a1];rcases ubS h.q.hp (by decide) (11) with a1|a1;exact jLb fun A=>FQ.f2 YO 2 e9 Q a1;linarith only[e4,e2,e3,un,ay,high.eq,high.w5,D,F,I,a2,J,a1];exact jLb fun A=>FQ.f1 YS 3 a3 J;rcases ubS (ubj a) (by decide) (1) with K|K;exact jLb fun A=>FQ.f2 YO 3 ay J K;rcases ubS h.q.hp (by decide) (11) with S|S;exact jLb fun A=>FQ.f6 YV 2 e9 hg lm I a2 J S;rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with Q|Q|Q;linarith only[e4,e2,e3,un,ay,high.eq,high.w5,D,F,I,a2,S,Q];exact jLb fun A=>FQ.f7 YR 4 e7 high.eq F I b3 a2 S Q;linarith only[e4,e7,e2,e3,un,ay,high.eq,high.w5,D,F,I,a2,Q]
      ·rcases ubS (ubj a) (by decide) (1) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases step53 k (26) with S|S;linarith only[e4,e2,e3,un,ay,ie,lm,high.eq,D,F,I,J,S];rcases ubS h.q.hp (by decide) (11) with Q|Q;linarith only[e4,e2,e3,un,ay,high.eq,F,I,a3,a2,K,S,Q];exact jLb fun A=>FQ.f6 YV 3 e6 ay high.eq F a2 J Q;exact jLb fun A=>FQ.f1 YS 3 a3 K;exact jLb fun A=>FQ.f2 YO 4 ay J K;rcases ubS h.q.hp (by decide) (11) with K|K;linarith only[e4,e2,e3,un,ya,ie,high.eq,high.w5,D,F,I,J,K];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 e (0) with Q|Q;rcases step53 k (27) with a0|a0;exact jLb fun A=>FQ.f8 YW 3 e5 ie D F N K S Q a0;linarith only[e4,e6,e7,e2,e3,un,ay,high.eq,D,F,I,S,a0];linarith only[e4,f0,e2,e3,un,ay,high.eq,high.w5,D,F,I,K,Q];exact jLb fun A=>FQ.f5 YY 1 e6 high.eq F a2 K S;rcases ubS (ubj a) (by decide) (3) with Q|Q;exact jLb fun A=>FQ.f2 YO 5 ay S Q;rcases step53 r (25) with a0|a0;exact jLb fun A=>FQ.f7 YR 5 e5 f0 hg ie high.eq high.w5 S a0;rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with a1|a1|a1;rcases step53 e (0) with a8|a8;linarith only[e4,e2,e3,un,ie,D,F,I,Q,a0,a1,a8];linarith only[e4,f0,e2,e3,un,ay,high.eq,high.w5,D,F,I,a0,a8];linarith only[e4,e6,e7,e2,e3,un,high.eq,D,F,I,Q,a0,a1];rcases ubS (ubj a) (by decide) (5) with a8|a8;exact jLb fun A=>FQ.f2 YO 6 ay a1 a8;rcases step53 k (27) with b4|b4;linarith only[e4,e2,e3,un,ie,high.eq,high.w5,D,F,I,a1,a8,b4];rcases ubS (ubj a) (by decide) (7) with b9|b9;linarith only[e4,e6,e7,e2,e3,un,ay,high.eq,high.w5,F,I,b4,b9];linarith only[e4,e6,e7,e2,e3,un,high.w5,D,F,I,b4,b9]
      ·rcases ubS (ubj a) (by decide) (1) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases step53 k (26) with S|S;linarith only[e4,e2,e3,un,ay,ie,lm,high.eq,D,F,I,J,S];rcases ubS h.q.hp (by decide) (11) with Q|Q;linarith only[e4,e2,e3,un,ay,high.eq,F,I,a3,a2,K,S,Q];exact jLb fun A=>FQ.f6 YV 3 e6 ay high.eq F a2 J Q;exact jLb fun A=>FQ.f1 YS 3 a3 K;exact jLb fun A=>FQ.f2 YO 4 ay J K;rcases ubS h.q.hp (by decide) (11) with K|K;linarith only[e4,e2,e3,un,ya,ie,high.eq,high.w5,D,F,I,J,K];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 e (0) with Q|Q;rcases step53 k (27) with a0|a0;exact jLb fun A=>FQ.f8 YW 3 e5 ie D F N K S Q a0;linarith only[e4,e6,e7,e2,e3,un,ay,high.eq,D,F,I,S,a0];linarith only[e4,f0,e2,e3,un,ay,high.eq,high.w5,D,F,I,K,Q];exact jLb fun A=>FQ.f5 YY 1 e6 high.eq F a2 K S;rcases ubS (ubj a) (by decide) (3) with Q|Q;exact jLb fun A=>FQ.f2 YO 5 ay S Q;rcases step53 r (25) with a0|a0;exact jLb fun A=>FQ.f7 YR 5 e5 f0 hg ie high.eq high.w5 S a0;rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with a1|a1|a1;rcases step53 e (0) with a8|a8;linarith only[e4,e2,e3,un,ie,D,F,I,Q,a0,a1,a8];linarith only[e4,f0,e2,e3,un,ay,high.eq,high.w5,D,F,I,a0,a8];linarith only[e4,e6,e7,e2,e3,un,high.eq,D,F,I,Q,a0,a1];rcases ubS (ubj a) (by decide) (5) with a8|a8;exact jLb fun A=>FQ.f2 YO 6 ay a1 a8;rcases step53 k (27) with b4|b4;linarith only[e4,e2,e3,un,ie,high.eq,high.w5,D,F,I,a1,a8,b4];rcases ubS (ubj a) (by decide) (7) with b9|b9;linarith only[e4,e6,e7,e2,e3,un,ay,high.eq,high.w5,F,I,b4,b9];linarith only[e4,e6,e7,e2,e3,un,high.w5,D,F,I,b4,b9]
    ·linarith only[e4,e7,e2,e3,un,yn,ie,high.eq,high.w2,D,F,I,a4]
   ·linarith only[e6,e5,h.b0,e2,e8,un,ut,yn,lm,high.eq,high.w2,F,U]
   ·linarith only[e6,e5,h.b0,e2,e8,un,ut,yn,lm,high.eq,high.w2,F,U]
   ·linarith only[e6,e7,e5,e2,e8,un,ut,yn,cm,lm,high.eq,high.w2,U]
theorem uCnt:EvenRules53 32 ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.q.hc
  have e3:=h.q.hv.1
  have e4:=h.bi
  have e5:=h.so
  have e6:=h.pay.pole.1
  have e7:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with D|D|D;rcases h.ucJ with ⟨F,U⟩|⟨F,U⟩|⟨F,U,b7,b6⟩|⟨F,U,b7,b6⟩|⟨F,U,b7,b6⟩|⟨F,U,b7,b6⟩|⟨F,U,b7,b6⟩;linarith only[e2,e3,h.b0,e4,e5,un,yn,ay,erz,az,D,F];rcases step53 w (0) with I|I;linarith only[e2,h.q.he.1,h.q.hi,e4,e6,un,yn,ezr,kwz,D,I];rcases ubS h.q.hp (by decide) (0) with N|N;linarith only[e2,e3,e5,e6,un,ay,ez,erz,D,U,I,N];linarith only[e2,e7,e3,h.b0,e4,e5,e6,un,ay,erz,U,N];rcases ubS (ubj a) (by decide) (1) with I|I;linarith only[e2,e3,e4,e5,e6,un,ay,erz,az,D,U,I];linarith only[e2,e7,h.q.hi,e3,e4,e5,e6,un,ya,D,U,I];rcases ubS (ubj a) (by decide) (1) with I|I;linarith only[e2,e3,e4,e5,e6,un,ay,erz,az,D,U,I];linarith only[e2,e7,h.q.hi,e3,e4,e5,e6,un,ya,D,U,I];rcases ubS (ubj a) (by decide) (1) with I|I;linarith only[e2,e3,e4,e5,e6,un,ay,erz,az,D,U,I];linarith only[e2,e7,h.q.hi,e3,e4,e5,e6,un,ya,D,U,I];rcases ubS (ubj a) (by decide) (1) with I|I;linarith only[e2,e3,e4,e5,e6,un,ay,erz,az,D,U,I];linarith only[e2,e7,h.q.hi,e3,e4,e5,e6,un,ya,D,U,I];rcases ubS (ubj a) (by decide) (1) with I|I;linarith only[e2,e3,e4,e5,e6,un,ay,erz,az,D,U,I];linarith only[e2,e7,h.q.hi,e3,e4,e5,e6,un,ya,D,U,I];linarith only[e2,h.q.he.1,e3,h.b0,e4,e5,un,ut,ay,erz,az,D];linarith only[e2,e7,e3,h.b0,e4,e5,un,ut,yn,kwz,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.hr,h.b0,h.bi,h.so,un,ut,ue,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e2:=h.bi
  have e3:=h.pay.pole.1
  have e4:=h.q.hc
  have e5:=h.q.hv.1
  have e6:=h.q.hi
  have e7:=h.q.he.1
  have e8:=h.so
  have e9:=h.b0
  have f0:=h.q.he.2
  have g0:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with D|D
  ·rcases step53 w (38) with F|F;rcases ubV hb0 (by decide) (1) with I|I;linarith only[e5,h.q.ha,e9,e8,un,ut,yn,cm,hg,ie,hw,high.eq,I];linarith only[e6,e2,e8,un,ut,av,yn,cm,hg,ie,high.eq,F,I];rcases h.ueM high.toHigh53 with ⟨I,a4⟩|I|⟨I,a4,b5,c2⟩|⟨I,a4,b5,c2⟩;linarith only[e7,e5,e9,e2,e8,un,ay,cm,hg,high.eq,D,F,I];rcases h.bucket hg with N|⟨N,a3⟩|⟨N,a3⟩|⟨N,a3⟩;rcases step53 e (0) with O|O;exact jLb fun A=>FQ.f9 Y7 0 e5 e9 e8 ie high.eq D F I N O;rcases ubS h.q.hp (by decide) (12) with J|J;linarith only[e4,f0,e5,e8,un,ut,yn,hg,la,high.eq,D,F,J];exact jLb fun A=>FQ.f5 YY 0 high.eq F I N O J;linarith only[e5,h.q.ha,e9,e8,un,ut,yn,ie,hw,high.eq,D,N,a3];exact jLb fun A=>FQ.f8 YW 0 e5 g0 h.q.ha e9 e8 hw high.eq D N;exact jLb fun A=>FQ.f8 YW 1 e5 g0 h.q.ha e9 e8 hw high.eq D N;rcases ubS (ubj a) (by decide) (0) with N|N;exact jLb fun A=>FQ.f2 YO 0 ay a4 N;rcases ubS h.q.hp (by decide) (13) with O|O;rcases step53 k (19) with J|J;linarith only[e5,e9,e8,e3,un,cm,hg,ie,high.eq,D,a4,N,J];rcases h.vCases with K|⟨K,d4,d6,d7,d8,d9⟩;linarith only[f0,e6,e2,e3,un,cm,hg,D,N,O,J,K];exact jLb fun A=>FQ.f1 YS 0 a4 d4;rcases ubS (ubj a) (by decide) (1) with J|J;linarith only[e7,e5,e9,e2,e8,e3,un,ay,cm,high.eq,D,O,J];linarith only[e7,e5,e9,e2,e8,e3,un,ya,cm,hg,high.eq,D,J];linarith only[f0,e5,e9,e2,e8,e3,un,ay,cm,hg,high.eq,D,b5]
  ·rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩
   ·rcases h.vCases with I|⟨I,a4,b5,c2,d3,d5⟩
    ·rcases h.ueM high.toHigh53 with ⟨N,a3⟩|N|⟨N,a3,b3,d0⟩|⟨N,a3,b3,d0⟩
     ·linarith only[e4,e7,e2,un,ay,ie,lm,high.eq,high.w5,D,F,I,N]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with O|O|O;rcases h.ubv high.toHigh53 with ⟨J,B⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1,c3⟩|⟨J,B,a9,b1,c3⟩;linarith only[e4,e7,e6,e2,un,yn,lm,high.eq,D,F,I,N,J];rcases ubS h.q.hp (by decide) (10) with K|K;linarith only[e4,e5,e2,e3,un,yn,high.eq,high.w2,D,F,B,a9,K];linarith only[e4,e6,e5,e2,e3,un,yn,ie,high.eq,D,F,N,K];rcases ubS h.q.hp (by decide) (10) with K|K;exact jLb fun A=>FQ.f6 YV 0 f0 h.q.ha hg lm I B K;exact jLb fun A=>FQ.f7 YR 0 e6 high.eq F I N B a9 K;exact jLb fun A=>FQ.f7 YR 1 e5 ie lm high.eq N B;exact jLb fun A=>FQ.f7 YR 1 e5 ie lm high.eq N B;rcases h.ubv high.toHigh53 with ⟨J,B⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1,c3⟩|⟨J,B,a9,b1,c3⟩;linarith only[e4,e7,e6,e5,e2,un,yn,high.eq,high.w2,D,F,O,J];rcases ubS h.q.hp (by decide) (10) with K|K;linarith only[e4,e5,e2,e3,un,yn,high.eq,high.w2,D,F,O,a9,K];linarith only[e4,e7,e6,e2,e3,un,yn,high.eq,D,F,I,O,K];linarith only[e4,e6,e2,e3,un,yn,lm,high.eq,D,F,I,O,B];exact jLb fun A=>FQ.f7 YR 2 e5 ie lm high.eq O B;exact jLb fun A=>FQ.f7 YR 2 e5 ie lm high.eq O B;exact jLb fun A=>FQ.f1 YS 1 N O
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with O|O|O;rcases h.ubv high.toHigh53 with ⟨J,B⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1⟩|⟨J,B,a9,b1,c3⟩|⟨J,B,a9,b1,c3⟩;exact jLb fun A=>FQ.f1 YS 2 N J;linarith only[e4,e6,e2,e3,un,ay,high.eq,D,F,I,a3,b3,B];linarith only[e4,e6,e2,e3,un,ay,high.eq,D,F,I,a3,b3,B];rcases ubS h.q.hp (by decide) (11) with K|K;exact jLb fun A=>FQ.f7 YR 3 e5 hg ie high.eq a3 b3 B K;linarith only[e4,e6,e5,e2,e3,un,ay,ie,high.eq,D,F,b3,K];rcases ubS h.q.hp (by decide) (11) with K|K;exact jLb fun A=>FQ.f7 YR 3 e5 hg ie high.eq a3 b3 B K;linarith only[e4,e6,e5,e2,e3,un,ay,ie,high.eq,D,F,b3,K];exact jLb fun A=>FQ.f1 YS 3 a3 O;linarith only[e4,e7,e2,e3,un,ay,ie,high.eq,D,F,I,b3,O]
     ·rcases h.ubv high.toHigh53 with ⟨O,a2⟩|⟨O,a2,c5,c6⟩|⟨O,a2,c5,c6⟩|⟨O,a2,c5,c6,d2⟩|⟨O,a2,c5,c6,d2⟩
      ·exact jLb fun A=>FQ.f1 YS 2 N O
      ·linarith only[e4,e6,e2,e3,un,ay,high.eq,D,F,I,a3,a2,c5]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with J|J|J;rcases step53 a (3) with K|K;rcases step53 p (53) with S|S;rcases step53 k (26) with Q|Q;exact jLb fun A=>FQ.f8 YW 2 f0 lm high.eq D F I a2 Q;linarith only[e4,f0,e2,e3,un,ay,lm,high.eq,F,I,d0,K,S,Q];rcases step53 e (0) with Q|Q;exact jLb fun A=>FQ.f3 Y6 0 e6 I a2 Q;linarith only[e4,e2,e3,un,ay,lm,high.eq,high.w5,D,F,I,K,Q];rcases ubS (ubj a) (by decide) (1) with S|S;exact jLb fun A=>FQ.f2 YO 1 ay K S;rcases step53 r (23) with Q|Q;exact jLb fun A=>FQ.f6 YV 1 f0 hg lm I a2 K Q;rcases step53 p (35) with a0|a0;rcases ubS h.q.hp (by decide) (11) with a1|a1;exact jLb fun A=>FQ.f2 YO 2 f0 Q a1;linarith only[e4,e2,e3,un,ay,high.eq,high.w5,D,F,I,a2,J,a1];rcases ubS h.q.hp (by decide) (11) with a1|a1;exact jLb fun A=>FQ.f2 YO 2 f0 Q a1;linarith only[e4,e2,e3,un,ay,high.eq,high.w5,D,F,I,a2,J,a1];exact jLb fun A=>FQ.f1 YS 3 a3 J;rcases ubS (ubj a) (by decide) (1) with K|K;exact jLb fun A=>FQ.f2 YO 3 ay J K;rcases ubS h.q.hp (by decide) (11) with S|S;exact jLb fun A=>FQ.f6 YV 2 f0 hg lm I a2 J S;rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with Q|Q|Q;linarith only[e4,e2,e3,un,ay,high.eq,high.w5,D,F,I,a2,S,Q];exact jLb fun A=>FQ.f7 YR 4 e6 high.eq F I b3 a2 S Q;linarith only[e4,e6,e2,e3,un,ay,high.eq,high.w5,D,F,I,a2,Q]
      ·rcases ubS (ubj a) (by decide) (1) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases step53 k (26) with S|S;linarith only[e4,e2,e3,un,ay,ie,lm,high.eq,D,F,I,J,S];rcases ubS h.q.hp (by decide) (11) with Q|Q;linarith only[e4,e2,e3,un,ay,high.eq,F,I,a3,a2,K,S,Q];exact jLb fun A=>FQ.f6 YV 3 e7 ay high.eq F a2 J Q;exact jLb fun A=>FQ.f1 YS 3 a3 K;exact jLb fun A=>FQ.f2 YO 4 ay J K;rcases ubS h.q.hp (by decide) (11) with K|K;linarith only[e4,e2,e3,un,ya,ie,high.eq,high.w5,D,F,I,J,K];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 e (0) with Q|Q;rcases step53 k (27) with a0|a0;exact jLb fun A=>FQ.f8 YW 3 e5 ie D F N K S Q a0;linarith only[e4,e7,e6,e2,e3,un,ay,high.eq,D,F,I,S,a0];linarith only[e4,g0,e2,e3,un,ay,high.eq,high.w5,D,F,I,K,Q];exact jLb fun A=>FQ.f5 YY 1 e7 high.eq F a2 K S;rcases ubS (ubj a) (by decide) (3) with Q|Q;exact jLb fun A=>FQ.f2 YO 5 ay S Q;rcases step53 r (25) with a0|a0;exact jLb fun A=>FQ.f7 YR 5 e5 g0 hg ie high.eq high.w5 S a0;rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with a1|a1|a1;rcases step53 e (0) with a8|a8;linarith only[e4,e2,e3,un,ie,D,F,I,Q,a0,a1,a8];linarith only[e4,g0,e2,e3,un,ay,high.eq,high.w5,D,F,I,a0,a8];linarith only[e4,e7,e6,e2,e3,un,high.eq,D,F,I,Q,a0,a1];rcases ubS (ubj a) (by decide) (5) with a8|a8;exact jLb fun A=>FQ.f2 YO 6 ay a1 a8;rcases step53 k (27) with b4|b4;linarith only[e4,e2,e3,un,ie,high.eq,high.w5,D,F,I,a1,a8,b4];rcases ubS (ubj a) (by decide) (7) with b9|b9;linarith only[e4,e7,e6,e2,e3,un,ay,high.eq,high.w5,F,I,b4,b9];linarith only[e4,e7,e6,e2,e3,un,high.w5,D,F,I,b4,b9]
      ·rcases ubS (ubj a) (by decide) (1) with J|J;rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with K|K|K;rcases step53 k (26) with S|S;linarith only[e4,e2,e3,un,ay,ie,lm,high.eq,D,F,I,J,S];rcases ubS h.q.hp (by decide) (11) with Q|Q;linarith only[e4,e2,e3,un,ay,high.eq,F,I,a3,a2,K,S,Q];exact jLb fun A=>FQ.f6 YV 3 e7 ay high.eq F a2 J Q;exact jLb fun A=>FQ.f1 YS 3 a3 K;exact jLb fun A=>FQ.f2 YO 4 ay J K;rcases ubS h.q.hp (by decide) (11) with K|K;linarith only[e4,e2,e3,un,ya,ie,high.eq,high.w5,D,F,I,J,K];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with S|S|S;rcases step53 e (0) with Q|Q;rcases step53 k (27) with a0|a0;exact jLb fun A=>FQ.f8 YW 3 e5 ie D F N K S Q a0;linarith only[e4,e7,e6,e2,e3,un,ay,high.eq,D,F,I,S,a0];linarith only[e4,g0,e2,e3,un,ay,high.eq,high.w5,D,F,I,K,Q];exact jLb fun A=>FQ.f5 YY 1 e7 high.eq F a2 K S;rcases ubS (ubj a) (by decide) (3) with Q|Q;exact jLb fun A=>FQ.f2 YO 5 ay S Q;rcases step53 r (25) with a0|a0;exact jLb fun A=>FQ.f7 YR 5 e5 g0 hg ie high.eq high.w5 S a0;rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with a1|a1|a1;rcases step53 e (0) with a8|a8;linarith only[e4,e2,e3,un,ie,D,F,I,Q,a0,a1,a8];linarith only[e4,g0,e2,e3,un,ay,high.eq,high.w5,D,F,I,a0,a8];linarith only[e4,e7,e6,e2,e3,un,high.eq,D,F,I,Q,a0,a1];rcases ubS (ubj a) (by decide) (5) with a8|a8;exact jLb fun A=>FQ.f2 YO 6 ay a1 a8;rcases step53 k (27) with b4|b4;linarith only[e4,e2,e3,un,ie,high.eq,high.w5,D,F,I,a1,a8,b4];rcases ubS (ubj a) (by decide) (7) with b9|b9;linarith only[e4,e7,e6,e2,e3,un,ay,high.eq,high.w5,F,I,b4,b9];linarith only[e4,e7,e6,e2,e3,un,high.w5,D,F,I,b4,b9]
    ·linarith only[e4,e6,e2,e3,un,yn,ie,high.eq,high.w2,D,F,I,a4]
   ·linarith only[e7,e5,e9,e2,e8,un,ut,yn,lm,high.eq,high.w2,F,U]
   ·linarith only[e7,e5,e9,e2,e8,un,ut,yn,lm,high.eq,high.w2,F,U]
   ·linarith only[e7,e6,e5,e2,e8,un,ut,yn,cm,lm,high.eq,high.w2,U]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsBranchE32Cert1x66
end
