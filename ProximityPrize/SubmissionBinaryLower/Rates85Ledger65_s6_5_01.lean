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
section UnitLocalA64At256x65
namespace ProximityPrize.SubmissionBinaryLower
private abbrev JE:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩,⟨[VaG,Qmn],[1,1]⟩,⟨[Vi,Zh],[1,1]⟩,⟨[XFI,XEj],[1,1]⟩]
private theorem Jx:FQ.allOk 1 JE=true:=by decide +kernel
private abbrev JF:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QbV,Vr3,Vos],[1,1,1]⟩]
private theorem JA:FQ.allOk 2 JF=true:=by decide +kernel
private abbrev JK:List FQ.C:=[⟨[.le QbP QJ,.eq QH (.sub (.add VE QW) QI),.eq QJW QSs,ZH,QnH,Vcq],[12,(-6),1,(-6),2,10]⟩]
private theorem JB:FQ.allOk 5 JK=true:=by decide +kernel
private abbrev JL:List FQ.C:=[⟨[Qk,QvV,QLb,.eq QpY WbT,VtW],[4,4,4,1,4]⟩,⟨[Qj,Qp,Qk,Qb8,Zc5,ZST,.le (.add (.k 333) Q1) Q3],[14,6,2,2,1,4,6]⟩,⟨[Xo,Qk,Xe,Qi,QM9,QK8,Voy],[5,3,3,3,4,1,6]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩]
private theorem Jy:FQ.allOk 6 JL=true:=by decide +kernel
private abbrev JN:List FQ.C:=[⟨[Qi,Qj,Qp,Qk,QcZ,WPx,WF2,.eq QtR QbP,WOB],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[Qw,Xe,.eq (.mul 4 (.add Qid QF)) QbP,.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub Q3t Qea) Q9) QW)) QlH) QaX) WQV) (.mul 10 (.add (.sub (.sub (.mul 7 Q9) (.mul 12 QF)) QfA) QbK))) XT,.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub Q3t Qea) Q9) QW)) (.mul 40 QH)) Wf1) Zn) (.mul 3 (.add (.add Q3 QkI) Qvm)),.le Q3 (.k 974),Qax,QRw,QCl],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[Qj,Qp,Qo,Qk,Qf,Wfi,XS,QsH,.eq ZU ZfS],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qf,Wfi,XS,QsH,.eq ZU (.mul 1 QbP)],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qo,Qk,Qf,Wfi,QsH,Qj4,ZST,Zh],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[Qj,Qp,Qo,Qk,Qf,Wfi,QsH,Qj4,VuB],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qp,Qk,QcZ,Wfi,.eq QF (.sub (.add XT Q9) QW),.eq QtR QSs,ZST,QpJ],[14,6,2,2,12,(-6),1,10,6]⟩,⟨[Qd4,.le ZTz (.mul 2 (.sub Qhn XT)),.eq Q9 (.sub W2c QH),WjV,.eq (.mul 4 (.add Qid Q9)) QyA,QhH,WP,.le QJ Wq8],[14,4,12,8,(-3),6,6,12]⟩]
private theorem Jv:FQ.allOk 8 JN=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWm:Rules53 .a 256 ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.hc
  have d4:=h.bi
  have d5:=h.q.hL
  have d6:=h.cz
  have d7:=h.q.hi
  have d8:=h.pay.pole.1
  have d9:=h.q.hX
  have e0:=h.q.he.2
  have e1:=h.so
  have e2:=h.pay.pos
  have e3:=h.q.hv.1
  have e4:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨K,N,l,b8⟩|⟨K,N,l,b8,c5⟩|⟨K,N⟩|⟨K,N,l⟩|⟨K,N⟩|⟨K,N,l⟩|⟨K,N,l⟩|⟨K,N⟩
  ·linarith only[d3,d7,d4,e1,d6,e2,d8,un,ue,ezr,erz,K,N,l,b8]
  ·linarith only[d3,d7,d4,e1,e2,d8,un,ue,ezr,erz,K,N,l,b8,c5]
  ·rcases h.ucJ with ⟨D,W⟩|⟨D,W⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩
   ·linarith only[d3,d5,d9,e3,h.q.hr,d4,d6,h.pay.floor,av,ez,ezr,erz,hz.hw,K,N,W]
   ·linarith only[d3,d5,d9,e0,d7,d4,d6,h.limit,d8,ut,rb,ez,ezr,K,N,W]
   ·linarith only[d3,d5,d9,d7,e3,h.q.hr,d4,d6,h.limit,re,ut,erz,K,N,D,B]
   ·linarith only[d3,d5,d9,e0,d7,e3,d4,d6,h.limit,d8,un,ezr,erz,K,N,B]
   ·linarith only[d3,d5,d9,e3,h.q.ha,d4,d6,d8,re,ut,ue,erz,K,N,o,B]
   ·rcases h.noGPay with F|⟨F,j⟩|F
    ·exact jLb fun A=>FQ.f8 Jv 0 e4 e3 h.q.hv.2 h.b0 e1 az hz.hw K F
    ·exact jLb fun A=>FQ.f1 Jx 0 D F
    ·obtain J|J:=step53 k 71
     ·linarith only[d3,d5,d9,e0,d7,d4,d6,h.limit,d8,un,ez,ezr,K,N,B,J]
     ·obtain S|S:=step53 p 974
      ·rcases h.vCases with V|⟨V,a4,a6,b1,c6,c8⟩
       ·linarith only[d3,d5,d9,e0,d4,d6,ut,ez,K,N,D,B,F,J,S,V]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
        exact jLb fun A=>FQ.f8 Jv 1 e4 h.q.hv.2 K B F S V a4 vr
      ·obtain V|V:=step53 a 2
       ·linarith only[d3,d5,d9,d7,e3,d4,d6,d8,un,ezr,K,N,B,F,J,V]
       ·obtain a0|a0:=step53 p 975
        ·rcases h.vCases with a2|⟨a2,c7,c9,d0,d1,d2⟩
         ·obtain b4|b4:=step53 r 1;linarith only[d3,d5,d9,d4,d6,ut,ez,K,N,D,F,J,V,a0,a2,b4];linarith only[d3,d5,d9,e0,d7,d4,d6,ut,N,D,J,S,a2,b4]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a2
          exact jLb fun A=>FQ.f1 Jx 1 V c7
        ·linarith only[d3,d5,d9,d7,d4,d6,h.limit,d8,ut,ez,ezr,N,J,V,a0]
   ·linarith only[d3,d5,d9,e0,d7,d4,d6,h.limit,d8,un,ez,ezr,erz,K,N,B]
  ·linarith only[d3,d5,d9,e4,e3,d4,d8,ut,rb,ez,ezr,erz,K,N,l]
  ·linarith only[d3,d5,d9,e4,e3,d4,d6,d8,ut,rb,ez,ezr,erz,K,N]
  ·obtain D|D:=h.byR74 31
   ·exact jLb fun A=>FQ.f6 Jy 0 e3 ez kwz K D
   ·rcases h.neg hz with F|⟨F,j⟩
    ·rcases h.vCases with J|⟨J,a9,c0,b9,c3,b6⟩
     ·rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;rcases h.ucJ with ⟨V,a4⟩|⟨V,a4⟩|⟨V,a4,a6,b1⟩|⟨V,a4,a6,b1⟩|⟨V,a4,a6,b1⟩|⟨V,a4,a6,b1⟩|⟨V,a4,a6,b1⟩;linarith only[d3,d5,e0,d7,d4,e1,d6,e2,K,N,l,D,J,S,V];obtain a0|a0:=ubS (ubj a) (by decide) 0;obtain a2|a2:=step53 w 0;linarith only[d3,d5,e4,d7,d4,d6,e2,d8,K,N,l,D,J,S,a2];linarith only[d3,d5,e3,h.b0,e1,d6,e2,d8,ay,ez,N,l,D,S,a4,a0,a2];obtain a2|a2:=step53 w 0;linarith only[d3,d5,e4,d7,d4,d6,e2,d8,K,N,l,D,J,S,a2];linarith only[d3,d5,e0,e3,h.b0,e1,d6,e2,d8,ez,K,N,l,S,a2];linarith only[d3,d5,e0,d7,d4,e1,d6,d8,h.pay.floor,K,N,l,J,S,a4,a6];linarith only[d3,d5,e0,d7,d4,e1,d6,d8,K,N,l,J,S,a4,a6,b1];linarith only[d3,d5,e0,d7,d4,e1,d6,d8,h.pay.floor,K,N,l,J,S,a4,a6];linarith only[d3,d5,e0,d7,d4,e1,d6,d8,K,N,l,J,S,a4,a6,b1];linarith only[d3,d5,e0,d7,d4,e1,d6,d8,K,N,l,J,S,a4,a6,b1];rcases h.fix with V|⟨V,a4,a6⟩;exact jLb fun A=>FQ.f1 Jx 2 a7 V;linarith only[d3,d5,e0,d4,d6,e2,uk,ez,K,N,l,F,J,S,a5,a6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[d3,d5,d7,d4,d6,e2,d8,K,N,l,F,J,b9,b6,ve]
    ·rcases h.vCases with J|⟨J,a9,c0,b9,c3,b6⟩
     ·linarith only[d3,d5,d7,d4,d6,e2,um,ut,kwz,K,N,l,D,F,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[d3,d5,d7,d4,d6,e2,d8,kz,K,N,l,j,J,b6,ve]
  ·linarith only[d3,d5,d9,e0,d7,d4,e1,e2,ut,uk,ez,kwz,K,N,l]
  ·linarith only[d3,d5,d9,e0,d7,d4,e1,d6,e2,ut,uk,ez,kwz,K,N]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d4:=h.q.he.2
  have d7:=h.pay.pole.1
  have d9:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨K,N⟩|⟨K,N,l⟩|⟨K,N,l⟩|⟨K,N⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hX,d4,h.q.hi,h.q.hK,h.bi,h.cz,d9,d7,un,uv,cm,hg,N,D];linarith only[h.q.hL,h.q.hX,d4,h.q.hi,h.q.ha,h.b0,h.so,h.cz,d9,d7,ut,av,cm,hg,K,N,D];rcases hf with D|D;linarith only[h.q.hL,h.q.hX,d4,h.q.hi,h.bi,h.so,h.cz,d9,d7,un,uv,cm,hg,K,l,D];linarith only[h.q.hL,h.q.hX,d4,h.q.hi,h.q.ha,h.b0,h.so,h.cz,d9,d7,ut,av,cm,hg,N,l,D];linarith only[h.q.hX,d4,h.q.hi,h.bi,h.so,h.cz,d9,d7,un,uv,cm,gr,her,K,N,l];linarith only[h.q.hL,h.q.hX,d4,h.q.hi,h.bi,h.cz,d7,h.pay.floor,un,uv,av,cm,gr,her,hw,K,N]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.he.2
  have d4:=h.cz
  have d5:=h.pay.pos
  have d6:=h.q.hi
  have d7:=h.so
  have d8:=h.pay.pole.1
  have e0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,O⟩|⟨I,O,U,a1⟩|⟨I,O,U,a1⟩|⟨I,O,U⟩
   ·rcases nu with D|D;linarith only[e0,d3,d6,h.q.ha,h.b0,d7,d4,d5,d8,ut,av,hg,hk,hL,hX,I,O,D];linarith only[e0,d3,d6,h.bi,d7,d4,d5,d8,un,uv,hg,hk,hL,hX,I,O,D]
   ·rcases nu with D|D;linarith only[e0,d3,d6,h.q.ha,h.b0,d7,d4,d5,d8,ut,av,hg,hk,I,O,U,a1,D];linarith only[e0,d3,d6,h.bi,d7,d4,d5,d8,un,uv,hg,hk,I,O,U,a1,D]
   ·rcases nu with D|D;linarith only[e0,d3,d6,h.q.ha,h.b0,d7,d4,d5,d8,ut,av,hg,hk,I,O,U,a1,D];linarith only[e0,d3,d6,h.bi,d7,d4,d5,d8,un,uv,hg,hk,I,O,U,a1,D]
   ·rcases h.vCases with D|⟨D,W,o,B,b7,c2⟩
    ·obtain F|F:=step53 w 0;linarith only[e0,d6,h.bi,d4,d5,re,ut,ur,ue,hk,Q,I,O,U,D,F];linarith only[e0,d3,h.q.hv.1,d7,d4,d5,re,ut,uk,hk,hs,Q,I,O,U,F]
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;exact jLb fun A=>FQ.f2 JA 0 d3 vr F;linarith only[e0,d3,d6,h.bi,d7,d4,d5,d8,hk,Q,I,O,U,D,c2,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[d3,d6,h.q.hv.1,h.q.ha,h.bi,d7,d4,d5,d8,av,ue,cm,hs,lmu,xmu,Q,y,D]
   ·rcases uca nuq with F|⟨F,j⟩
    ·linarith only[d3,d6,h.q.hv.2,h.bi,d7,d4,d5,ut,uv,cm,hk,lmu,xmu,Q,y,D,F]
    ·rcases h.bucket hg with J|⟨J,a9⟩|⟨J,a9⟩|⟨J,a9⟩
     ·exact jLb fun A=>FQ.f1 Jx 3 Q J
     ·linarith only[d3,d6,h.bi,d7,d4,d5,d8,ut,ue,hk,rv,xmu,Q,y,F,j,a9]
     ·rcases h.vCases with S|⟨S,a7,a5,b2,c1,c4⟩
      ·obtain V|V:=step53 w 0;linarith only[d6,h.bi,d4,d5,re,ut,ur,ue,hk,xmu,y,F,j,J,a9,S,V];linarith only[d3,h.q.hv.1,d7,d4,d5,re,ut,uk,hk,hs,xmu,y,F,j,J,a9,V]
      ·have vr:=hv S
       obtain V|V:=h.byR74 0;exact jLb fun A=>FQ.f2 JA 0 d3 vr V;linarith only[d3,d6,h.bi,d7,d4,d5,d8,hk,xmu,y,F,j,J,a9,S,c4,V]
     ·linarith only[d3,d6,h.bi,d7,d4,d5,d8,ut,ue,cm,hk,rv,xmu,y,F,j,a9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.he.2
  have d4:=h.cz
  have d5:=h.q.hc
  have d6:=h.q.hX
  have d7:=h.q.hi
  have d8:=h.q.hv.1
  have d9:=h.b0
  have e0:=h.bi
  have e1:=h.q.hL
  have e2:=h.pay.pos
  have e3:=h.pay.pole.1
  have e4:=h.q.hv.2
  have e6:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with Q|⟨Q,a8⟩|⟨Q,a8⟩|⟨Q,a8⟩
  ·specialize one Q
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,O,U,a1⟩|⟨I,O,U⟩|⟨I,O,U⟩|⟨I,O⟩|⟨I,O,U,a1⟩|⟨I,O,U⟩|⟨I,O,U,_⟩|⟨I,O⟩
   ·exact jLb fun A=>FQ.f8 Jv 2 d8 e4 e6 d9 h.so hg hw high.eq I
   ·exact jLb fun A=>FQ.f8 Jv 3 d8 e4 e6 d9 h.so hg hw high.eq I
   ·linarith only[d5,d6,d3,d8,d9,d4,e2,e3,ut,av,hg,la,hw,high.eq,I,O,U]
   ·linarith only[d5,e1,d6,d3,d7,d8,d9,d4,e2,e3,ut,av,hg,la,high.eq,I,O]
   ·linarith only[d5,d3,d7,d8,d9,d4,e2,e3,ut,av,hg,la,high.eq,I,O,U,a1]
   ·obtain D|D:=step53 r 179;obtain F|F:=step53 i 0;exact jLb fun A=>FQ.f8 Jv 4 d8 e6 d9 h.so hg high.eq I D F;obtain J|J:=step53 r 178;exact jLb fun A=>FQ.f8 Jv 5 d8 e4 e6 d9 h.so hg high.eq I J;rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;obtain V|V:=step53 w 333;linarith only[d5,e1,d3,e4,e0,d4,e2,e3,Q,I,O,U,F,J,S,V];exact jLb fun A=>FQ.f6 Jy 1 d8 e4 d9 h.so I D V;exact jLb fun A=>FQ.f8 Jv 6 d8 e4 d9 h.so hg high.eq I D a5;rcases h.vCases with F|⟨F,j,a3,s,b3,b5⟩;rcases h.uCases with J|⟨J,a9,c0,b9,c3⟩;rcases h.ueM high with ⟨S,a7⟩|S|⟨S,a7,a5,b2⟩|⟨S,a7,a5,b2⟩;linarith only[d5,e1,d3,d7,e0,h.so,d4,e2,Q,I,O,U,D,F,J,S];obtain V|V:=h.byR74 89;exact jLb fun A=>FQ.f2 JA 1 d3 D V;linarith only[d5,e1,d7,e0,d4,e2,e3,high.eq,Q,I,O,U,D,F,J,S,V];linarith only[d5,e1,d3,d7,d9,h.so,d4,e2,e3,hg,high.eq,I,O,U,F,J,a7];linarith only[d5,e1,d3,d7,d8,d9,h.so,d4,e3,h.pay.floor,hg,high.eq,I,O,U,J,a5];linarith only[d5,e1,d3,d7,d9,h.so,d4,e2,um,hg,high.eq,I,O,U,F,a9,c0];obtain J|J:=step53 r 180;exact jLb fun A=>FQ.f5 JB 0 hg high.eq I j s J;linarith only[d5,e1,d3,d7,e0,d4,e2,e3,high.eq,Q,I,O,U,F,j,b5,J]
   ·rcases h.ubv high with ⟨D,W⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B,b7⟩|⟨D,W,o,B,b7⟩;linarith only[d5,d6,d3,e4,e0,d4,h.pay.floor,uv,av,lm,high.eq,high.w2,Q,I,O,U,W];obtain F|F:=h.byR74 84;exact jLb fun A=>FQ.f6 Jy 2 d3 d8 e4 e6 hg lm F;rcases h.vCases with J|⟨J,a9,c0,b9,c3,b6⟩;obtain S|S:=step53 k 213;obtain V|V:=step53 b 0;linarith only[d5,d6,d4,ut,lm,high.eq,Q,I,O,U,D,o,B,F,J,S,V];linarith only[d5,d6,d3,e0,d4,ut,high.eq,Q,I,O,U,D,W,B,F,J,V];obtain V|V:=step53 p 834;linarith only[d5,d6,d3,e6,e0,d4,ut,high.eq,Q,I,O,U,D,B,J,S,V];linarith only[d5,d6,d3,d7,e6,e0,d4,ut,hg,high.eq,I,O,U,D,J,S,V];linarith only[d5,d6,d3,d7,e0,d4,e3,high.eq,high.w2,Q,I,O,U,B,J,a9,b6];rcases h.vCases with F|⟨F,j,a3,s,b3,b5⟩;obtain J|J:=step53 k 213;exact jLb fun A=>FQ.f8 Jv 7 d3 lm high.eq Q I W F J;obtain S|S:=step53 p 834;linarith only[d5,d6,d3,d7,e0,d4,ut,high.eq,Q,I,O,U,D,B,F,J,S];linarith only[d5,d6,d3,d7,e6,e0,d4,ut,hg,high.eq,I,O,U,D,F,J,S];exact jLb fun A=>FQ.f6 Jy 3 d3 d7 high.w2 o F j;linarith only[d5,d6,d3,d8,e0,d4,ut,ie,lm,high.eq,Q,I,O,U,D,W,B];linarith only[d5,d6,d8,e4,e0,d4,ut,ie,lm,high.eq,Q,I,O,U,D,W,B]
   ·rcases se Q I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[d5,e1,d6,d3,d8,e4,e0,d4,h.pay.floor,ut,av,lm,high.eq,high.w2,Q,I,O]
    ·linarith only[d5,e1,d6,d3,d8,e4,e0,d4,h.pay.floor,ut,av,lm,high.eq,high.w2,Q,O,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e1,d6,d3,d7,d9,d4,e2,e3,ut,av,lm,la,high.eq,high.w2,Q,a8,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e1,d6,d3,d7,d9,d4,e2,e3,ut,av,lm,la,high.eq,high.w2,Q,a8,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e1,d6,d3,d7,d9,d4,e2,e3,ut,av,lm,la,high.eq,high.w2,Q,a8,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitLocalA64At256x65



section UnitLedger65_s6_5_01
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBb9:MixRules62 .skip 16 ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨K,N,l,b8⟩|⟨K,N⟩|⟨K,N⟩|⟨K,N⟩|⟨K,N⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,yn,ezr,K,N,l,b8]
  ·rcases h.ucJ with ⟨D,W⟩|⟨D,W⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,av,yn,ezr,erz,K,N,W]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,h.pay.floor,un,uv,ay,ezr,K,N,W]
   ·obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ay,erz,K,N,D,B,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,K,N,D,B,F]
   ·obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ay,ezr,erz,K,N,B,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,K,N,B,F]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,yn,erz,K,N,D,o,B]
   ·obtain F|F:=step53 w 0
    ·rcases h.vCases with J|⟨J,a9,c0,b9,c3,b6⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,ut,yn,K,N,D,B,F,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,yn,K,N,B,F,J,a9,b6,vr]
    ·obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,un,ay,ezr,hz.hw,K,N,o,B,F,J];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,erz,K,N,D,F,J]
   ·obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ay,ezr,erz,K,N,B,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,un,ezr,erz,K,N,F]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,yn,ezr,erz,K,N]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,yn,rb,ezr,erz,az,K,N]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,yn,kz,kwz,K,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,N⟩|⟨K,N⟩|⟨K,N,l⟩|⟨K,N,l⟩|⟨K,N⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,hg,ie,N,D];linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,K,N,D];rcases h.far1 hg more K with D|D;linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,ie,gr,her,K,N,D];linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,ie,gr,K,N,D];rcases hp with D|⟨D,W⟩|D;linarith only[K,D];rcases hf with F|F;linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,hg,ie,K,l,W,F];rcases h.vCases with J|⟨J,a9,c0,b9,c3,b6⟩;linarith only[h.q.hX,h.q.he.1,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,yn,cm,hg,ef,hw,K,l,W,F,J];obtain S|S:=step53 r 17;linarith only[hg,D,F,a9,b9,S];linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,ie,K,l,W,F,J,a9,b6,S];linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,ie,gr,her,hw,l,D];linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,K,l];linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,K,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,O⟩|⟨I,O,U,a1⟩|⟨I,O,U,a1⟩|⟨I,O,U⟩;rcases nu with D|D;linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hs,hL,hX,I,O,D];linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,hg,ie,hs,hL,hX,I,O,D];rcases nu with D|D;linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hs,I,O,U,a1,D];linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,hg,ie,hs,I,O,U,a1,D];rcases nu with D|D;linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hs,I,O,U,a1,D];linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,hg,ie,hs,I,O,U,a1,D];linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,yn,ie,hs,rv,Q,I,O,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,cm,ie,hs,hL,hX,xmu,Q,y,D];linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,ur,ay,cm,ie,hs,rv,lmu,xmu,Q,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with Q|⟨Q,a8⟩|⟨Q,a8⟩|⟨Q,a8⟩
  ·have extra:=mainY Q
   simp only[Main,ubq,skipSpec] at extra
   specialize one Q
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,O,U,a1⟩|⟨I,O,U⟩|⟨I,O,U⟩|⟨I,O⟩|⟨I,O,U,a1⟩|⟨I,O,U⟩|⟨I,O,U,_⟩|⟨I,O⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,I]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,I]
   ·obtain D|D:=step53 r 15;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,I,D];linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ie,hw,high.eq,Q,I,O,U,D]
   ·obtain D|D:=h.byR74 6;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,I,D];rcases h.vCases with F|⟨F,j,a3,s,b3,b5⟩;obtain J|J:=step53 k 8;rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,high.eq,Q,I,O,D,J,S];linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,I,J,a5];obtain S|S:=step53 r 14;linarith only[h.q.ha,hg,high.eq,I,J,S];rcases h.uCases with V|⟨V,a4,a6,b1,c6⟩;obtain a0|a0:=h.byR74 7;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,Q,I,O,F,J,S,V,a0];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,Q,I,O,F,V,a0];linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,ie,high.eq,I,O,F,J,a4,a6];obtain J|J:=h.byR74 7;linarith only[h.q.he.2,hg,high.eq,I,j,s,J];linarith only[h.q.hi,ie,hw,high.eq,Q,F,j,J]
   ·obtain D|D:=h.byR74 5;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,I,D];rcases h.vCases with F|⟨F,j,a3,s,b3,b5⟩;obtain J|J:=step53 r 12;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,I,D,J];rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;obtain V|V:=h.byR74 6;obtain a0|a0:=step53 w 19;linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,Q,I,O,U,a1,F,J,S,V,a0];obtain a2|a2:=step53 i 0;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,I,V,a0,a2];obtain b4|b4:=step53 k 8;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,I,J,b4];linarith only[h.q.hc,h.cz,h.pay.pos,h.pay.pole.1,yn,Q,I,O,U,a1,F,J,S,V,a2,b4];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,Q,I,O,U,a1,F,S,V];linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,ie,high.eq,I,O,U,a1,F,a7,a5];obtain J|J:=h.byR74 6;linarith only[h.q.he.2,hg,high.eq,I,j,s,J];linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,ie,high.eq,Q,I,O,U,a1,F,j,b5,J]
   ·obtain D|D:=step53 r 10;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,I,D];rcases h.vCases with F|⟨F,j,a3,s,b3,b5⟩;obtain J|J:=h.byR74 5;rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;obtain V|V:=step53 w 21;obtain a0|a0:=step53 i 0;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,I,J,a0];linarith only[h.q.hc,h.q.hL,h.cz,h.pay.pos,h.pay.pole.1,yn,Q,I,O,U,D,F,J,S,V,a0];linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,I,J,V];linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,I,J,a5];rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;obtain V|V:=step53 k 10;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,high.eq,Q,I,O,U,J,S,V];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,Q,I,O,U,F,J,S,V];linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,ie,high.eq,I,O,U,F,J,a7,a5];obtain J|J:=step53 r 12;linarith only[hg,high.eq,I,j,s,J];linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,ie,high.eq,Q,I,O,U,F,j,b5,J]
   ·clear * - I extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se Q I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with D|⟨D,W,o,B,b7,c2⟩;rcases h.ubv high with ⟨F,j⟩|⟨F,j,a3,s⟩|⟨F,j,a3,s⟩|⟨F,j,a3,s,b3⟩|⟨F,j,a3,s,b3⟩;obtain J|J:=h.byT74 3;rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;obtain V|V:=h.byR74 5;linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,yn,ie,lm,high.eq,high.w2,Q,I,y7,D,j,J,S,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,ay,ie,lm,high.eq,Q,I,y7,D,j,J,S,V];obtain V|V:=step53 T 13;obtain a0|a0:=step53 p 27;obtain a2|a2:=step53 k 17;obtain b4|b4:=step53 e 0;linarith only[h.q.hv.1,ie,lm,high.eq,Q,I,a2,b4];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,um,ay,lm,high.eq,Q,I,y7,D,j,a5,b4];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,ay,high.eq,Q,eq7,y7,D,j,V,a0,a2];obtain a2|a2:=step53 k 17;linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,um,ay,ie,lm,high.eq,Q,I,y7,D,j,a5,a0,a2];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,Q,eq7,y7,D,j,a5,V,a2];obtain a0|a0:=step53 k 17;obtain a2|a2:=step53 e 0;linarith only[h.q.hv.1,ie,lm,high.eq,Q,I,a0,a2];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,um,ay,lm,high.eq,Q,I,y7,D,a5,V,a2];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,Q,eq7,y7,D,j,J,a5,a0];obtain S|S:=h.byR74 5;obtain V|V:=step53 r 10;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,av,ay,lm,high.eq,Q,I,y7,D,J,S,V];rcases h.uCases with V|⟨V,a4,a6,b1,c6⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,ay,ie,lm,high.eq,Q,I,y7,D,J,S,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,um,ay,ie,lm,high.eq,Q,I,y7,D,J,a6];obtain J|J:=h.byR74 5;obtain S|S:=step53 r 10;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,j,S];linarith only[h.q.hL,h.q.hX,h.cz,ut,yn,cm,high.eq,Q,I,y7,D,F,j,a3,s,J,S];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,ay,high.eq,Q,I,y7,D,F,j,s,J];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,yn,lm,high.eq,Q,I,y7,D,F,j,s];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,ut,ay,ie,lm,high.eq,Q,I,y7,D,F,j,s];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,ut,ay,ie,lm,high.eq,Q,I,y7,D,F,j,s];rcases h.ubv high with ⟨F,j⟩|⟨F,j,a3,s⟩|⟨F,j,a3,s⟩|⟨F,j,a3,s,b3⟩|⟨F,j,a3,s,b3⟩;linarith only[b7,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,high.w2,Q,I,y7,D,W,c2,s];linarith only[h.q.he.2,h.q.hi,high.w2,D,W,a3];linarith only[ie,high.w2,D,W,j];linarith only[ie,high.w2,D,W,j]
    ·rcases h.vCases with D|⟨D,W,o,B,b7,c2⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,ut,av,yn,ie,lm,high.eq,high.w2,Q,O,ge8,D];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,yn,ie,high.eq,high.w2,Q,O,ge8,D,W,c2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ie,high.eq,high.w2,Q,a8,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 Q with D|⟨D,W,o⟩|D;linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ie,high.eq,Q,a8,y,D];linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ie,high.eq,high.w2,Q,a8,y,D,W,o];linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,ay,ie,high.eq,high.w2,high.w5,Q,a8,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,ie,high.eq,high.w2,a8,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitLedger65_s6_5_01
