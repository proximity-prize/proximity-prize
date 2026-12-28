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
section ProofsPointA3263
namespace ProximityPrize.SubmissionBinaryLower
private abbrev JG:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩,⟨[Wa4,QY6],[1,1]⟩,⟨[Zh,Vi],[1,1]⟩]
private theorem Jm:FQ.allOk 1 JG=true:=by decide +kernel
private abbrev JH:List FQ.C:=[⟨[Zh,Qtw,QGC],[2,1,1]⟩,⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QbV,XdK,Vb8],[1,1,1]⟩]
private theorem Jj:FQ.allOk 2 JH=true:=by decide +kernel
private abbrev JM:List FQ.C:=[⟨[Qk,QvV,QLb,.eq QpY QUQ,ZSA],[4,4,4,1,4]⟩,⟨[Xo,Qw,QwE,QlY,WP,Qgt,XGu],[7,6,8,2,3,3,12]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩]
private theorem Jg:FQ.allOk 6 JM=true:=by decide +kernel
private abbrev JN:List FQ.C:=[⟨[Qw,Xe,W0j,Wks,Wku,XGN,Qax,QRw,QCl],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[Qk,QvV,W0j,Wks,XdJ,Qdx,W1S,QD],[93,93,(-10),1,15,98,3,60]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQq],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQr],[14,6,1,2,2,2,5,(-1),1]⟩]
private theorem Jk:FQ.allOk 8 JN=true:=by decide +kernel
private abbrev JO:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,Q6i,Qmo,WEJ,W1D],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,QM,Qk,QcZ,Q6i,Qnk,Qmo,WEJ,WxG,XFA],[14,6,2,2,12,6,(-6),1,16,6]⟩]
private theorem Jp:FQ.allOk 9 JO=true:=by decide +kernel




end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uC7O:Rules53 .a 32 ⟨17773454,17773354,-16694470,6571981,7221814,-13793195,-1339487,0,2406226,50,250950,1504247,-6471978,1283510,414185,535521,213915⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.q.hL
  have d4:=h.cz
  have d5:=h.bi
  have d6:=h.q.hX
  have d7:=h.q.hi
  have d8:=h.pay.pole.1
  have d9:=h.q.hv.1
  have e0:=h.pay.pos
  have e1:=h.q.he.2
  have e2:=h.so
  have e4:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨W,B,a2,c4⟩|⟨W,B,a2,c4,c7⟩|⟨W,B⟩|⟨W,B,a2⟩|⟨W,B⟩|⟨W,B,a2⟩|⟨W,B,a2⟩|⟨W,B⟩
  ·linarith only[d2,d7,d9,e2,d4,e0,d8,un,ezr,erz,kz,W,B,a2,c4]
  ·linarith only[d2,d7,d9,e2,e0,d8,un,ezr,erz,kz,W,B,a2,c4,c7]
  ·rcases h.noGPay with F|⟨F,a0⟩|F
   ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩;linarith only[d2,d3,d6,d9,d5,d4,e0,un,ezr,erz,az,hz.hw,W,B,F,K];linarith only[d2,d3,d6,d9,h.q.hv.2,e2,d4,h.limit,e0,ut,ez,W,B,F,D,K];linarith only[d2,d3,d6,e4,d9,d5,d4,h.limit,ut,ezr,erz,W,B,F,D,O];linarith only[d2,d3,d6,d9,d5,d4,h.limit,d8,un,ez,ezr,erz,W,B,F,O];linarith only[d2,d3,d6,e4,d9,d5,d4,d8,ut,ezr,erz,W,B,F,l,O];linarith only[d2,d3,d6,d5,d4,h.limit,d8,re,ut,ez,ezr,erz,W,B,F,O];linarith only[d2,d3,d6,d5,d4,h.limit,re,ut,ez,ezr,erz,W,B,F,D,O]
   ·linarith only[d2,d3,d6,d9,d5,d4,e0,h.pay.floor,un,ezr,erz,az,hz.hw,W,B,a0]
   ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩
    ·linarith only[d2,d3,d6,d9,d5,d4,un,ez,ezr,erz,az,hz.hw,W,B,F,K]
    ·linarith only[d2,d3,d6,e1,d7,d5,d4,h.limit,d8,un,ez,ezr,W,B,F,K]
    ·linarith only[d2,d3,d6,e4,d7,d9,d5,d4,h.limit,ut,ezr,erz,W,B,D,O]
    ·linarith only[d2,d3,d6,d7,d5,d4,h.limit,d8,re,ut,ez,ezr,erz,W,B,O]
    ·linarith only[d2,d3,d6,e4,d7,d9,d5,d4,d8,ut,ezr,erz,W,B,l,O]
    ·obtain I|I:=step53 p 62
     ·rcases h.vCases with N|⟨N,a3,a4,b3,c2,c3⟩
      ·obtain U|U:=step53 w 0;linarith only[d2,d3,d6,h.q.hr,d5,d4,re,ut,W,B,F,D,O,I,N,U];obtain j|j:=step53 e 0;linarith only[d2,d3,d6,h.q.hv.2,d5,d4,h.limit,ut,W,B,D,O,I,N,U,j];linarith only[d2,d3,d6,d9,d5,d4,ut,ez,erz,W,B,F,D,O,I,j]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv N
       exact jLb fun A=>FQ.f8 Jk 0 e4 h.q.hv.2 W F O I N a3 vr
     ·obtain N|N:=step53 a 2;obtain U|U:=ubS (ubj a) (by decide) 0;linarith only[d2,d3,d6,d7,d9,h.q.hr,d5,d4,d8,un,ay,ezr,erz,W,B,O,U];linarith only[d2,d3,d6,d7,d5,d4,d8,h.oddLimit,re,un,ezr,erz,W,B,O,N,U];obtain U|U:=step53 e 0;linarith only[d2,d3,d6,d5,d4,h.limit,ut,erz,W,B,F,D,O,I,N,U];obtain j|j:=step53 p 88;obtain o|o:=step53 w 0;exact jLb fun A=>FQ.f8 Jk 1 d9 ez W F N U j o;linarith only[d2,d3,d6,d9,d5,d4,ut,ez,erz,W,B,F,D,O,U,o];linarith only[d2,d3,d6,d7,d5,d4,re,ut,ez,erz,W,B,D,U,j]
    ·obtain I|I:=step53 k 8;linarith only[d2,d3,d6,d5,d4,h.limit,re,ut,ez,ezr,erz,W,B,D,O,I];obtain N|N:=step53 p 87;obtain U|U:=step53 a 2;linarith only[d2,d3,d6,d9,d5,d4,d8,un,ezr,W,B,F,O,I,N,U];obtain j|j:=step53 r 1;linarith only[d2,d3,d6,d5,d4,d8,un,ez,ezr,W,B,F,I,N,U,j];linarith only[d2,d3,d6,e1,d7,d5,d4,ut,erz,W,B,F,D,O,I,j];obtain U|U:=step53 a 2;linarith only[d2,d3,d6,d7,d9,d5,d4,d8,un,ezr,W,B,F,O,I,U];obtain j|j:=step53 p 88;obtain o|o:=step53 r 1;linarith only[d2,d3,d6,d5,d4,d8,un,ez,ezr,W,B,F,I,U,j,o];linarith only[d2,d3,d6,e1,d7,d5,d4,ut,ez,erz,W,B,D,N,o];linarith only[d2,d3,d6,e1,d7,d5,d4,d8,un,ezr,erz,W,B,I,j]
  ·linarith only[d2,d3,d6,d9,d5,e0,d8,h.pay.floor,un,ezr,erz,az,hz.hw,W,B,a2]
  ·linarith only[d2,d3,d6,e4,d9,d5,d4,h.pay.floor,ut,rb,ez,ezr,erz,az,W,B]
  ·obtain F|F:=h.byR74 3
   ·exact jLb fun A=>FQ.f6 Jg 0 d9 ez kwz W F
   ·rcases h.vCases with D|⟨D,K,l,O,b1,c1⟩
    ·rcases h.uCases with I|⟨I,s,b4,b2,b7⟩;rcases h.ucJ with ⟨N,a3⟩|⟨N,a3⟩|⟨N,a3,a4,b3⟩|⟨N,a3,a4,b3⟩|⟨N,a3,a4,b3⟩|⟨N,a3,a4,b3⟩|⟨N,a3,a4,b3⟩;obtain U|U:=h.byT74 0;exact jLb fun A=>FQ.f2 Jj 0 I N U;linarith only[d2,d3,e1,d7,h.b0,e2,d4,e0,W,B,a2,F,D,I,U];obtain U|U:=ubS (ubj a) (by decide) 0;obtain j|j:=step53 r 8;linarith only[d2,d3,d7,h.q.hK,d5,d4,e0,d8,W,B,a2,F,D,I,j];linarith only[d2,d3,e1,d7,d5,d4,e0,d8,ay,W,B,a2,D,I,a3,U,j];obtain j|j:=step53 k 0;obtain o|o:=step53 r 8;linarith only[d2,d3,d7,h.b0,e2,d4,e0,d8,W,B,a2,F,D,I,o];linarith only[d2,d3,d9,h.b0,e2,d4,e0,d8,ez,W,B,a2,I,j,o];linarith only[d2,d3,e1,d7,d5,d4,e0,d8,W,B,a2,F,D,I,j];linarith only[d2,d3,e1,d7,h.b0,e2,d4,e0,d8,W,B,a2,D,I,a3,a4];linarith only[d2,d3,e1,d7,h.b0,e2,d4,e0,d8,W,B,a2,D,I,a3,a4];linarith only[d2,d3,e1,d7,h.b0,e2,d4,e0,d8,W,B,a2,D,I,a3,a4];linarith only[d2,d3,e1,d7,h.b0,e2,d4,d8,W,B,a2,D,I,a3,a4,b3];linarith only[d2,d3,e1,d7,h.b0,e2,d4,d8,W,B,a2,D,I,a3,a4,b3];rcases h.fix with N|⟨N,a3,a4⟩;exact jLb fun A=>FQ.f1 Jm 0 s N;obtain U|U:=h.byT74 0;linarith only[d2,d3,e1,d5,d4,uk,ez,W,B,a2,F,D,I,b4,a4,U];linarith only[d2,d3,e1,d7,d5,d4,e0,uk,W,B,a2,F,D,I,U]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     rcases h.neg hz with I|⟨I,s⟩;linarith only[d2,d3,d7,d5,d4,e0,d8,W,B,a2,D,O,c1,ve,I];linarith only[d2,d3,d7,d5,d4,e0,d8,kz,W,B,a2,D,c1,ve,s]
  ·obtain F|F:=h.byR74 3;exact jLb fun A=>FQ.f6 Jg 0 d9 ez kwz W F;linarith only[d2,d3,d6,d7,h.b0,e2,e0,ut,uk,ez,kz,W,B,a2,F]
  ·linarith only[d2,d3,d6,e1,d7,e2,d4,e0,ut,uk,ez,kz,kwz,W,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hX
  have d3:=h.q.he.2
  have d4:=h.q.hi
  have d8:=h.pay.pos
  have e0:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨W,B⟩|⟨W,B,a2⟩|⟨W,B,a2⟩|⟨W,B⟩;rcases hf with F|F;linarith only[h.q.hL,d2,d3,d4,h.b0,h.so,h.cz,d8,e0,un,uv,uk,cm,hg,B,F];linarith only[h.q.hL,d2,d3,d4,h.q.hv.1,h.b0,h.so,h.cz,d8,ut,av,yn,ya,cm,hg,W,B,F];rcases hf with F|F;linarith only[h.q.hL,d2,d3,d4,h.b0,h.so,h.cz,d8,e0,un,uv,cm,hg,W,a2,F];linarith only[h.q.hL,d2,d3,d4,h.q.hv.1,h.b0,h.so,h.cz,d8,e0,av,yn,ya,cm,hg,B,a2,F];rcases hf with F|F;linarith only[d2,d3,d4,h.b0,h.so,h.cz,d8,e0,un,uv,cm,hg,W,B,a2,F];linarith only[d2,d3,d4,h.b0,h.so,h.cz,d8,un,ut,av,cm,hg,her,W,B,a2,F];linarith only[h.q.hL,d2,d3,d4,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,W,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.cz
  have d4:=h.pay.pos
  have d5:=h.so
  have d6:=h.q.hi
  have d7:=h.q.hc
  have d8:=h.pay.pole.1
  have d9:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,Q⟩|⟨J,Q,V,a1⟩|⟨J,Q,V,a1⟩|⟨J,Q,V⟩
   ·rcases nu with F|F;linarith only[d7,d2,d6,d9,h.q.ha,d5,d3,d4,d8,av,hg,hk,hs,hL,hX,J,Q,F];linarith only[d7,d2,d6,d5,d3,d4,d8,un,uv,hg,hk,hs,hL,hX,J,Q,F]
   ·rcases nu with F|F;linarith only[d7,d2,d6,d9,h.q.ha,d5,d3,d4,ut,av,hg,hk,hs,J,Q,V,a1,F];linarith only[d7,d2,d6,d5,d3,d4,d8,un,uv,hg,hk,hs,J,Q,V,a1,F]
   ·rcases nu with F|F;linarith only[d7,d2,d6,d9,h.q.ha,d5,d3,d4,ut,av,hg,hk,hs,J,Q,V,a1,F];linarith only[d7,d2,d6,d5,d3,d4,d8,un,uv,hg,hk,hs,J,Q,V,a1,F]
   ·rcases h.vCases with F|⟨F,a0,b5,a8,b8,c0⟩
    ·obtain D|D:=step53 k 0;rcases h.uCases with I|⟨I,s,b4,b2,b7⟩;obtain N|N:=step53 i 0;linarith only[d7,d9,h.b0,d5,d3,d4,d8,un,ue,hk,S,J,Q,V,D,N];linarith only[d7,d2,d5,d3,d4,d8,re,hk,hs,S,J,Q,V,F,I,N];linarith only[d7,d2,h.bi,d3,d4,uk,hk,S,J,Q,V,F,D,I,s,b2];linarith only[d7,d2,d6,h.bi,d3,d4,re,ut,ue,hk,S,J,Q,V,F,D]
    ·have vr:=hv F
     obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f2 Jj 1 d2 vr D;linarith only[d7,d2,d6,h.b0,d5,d3,d4,d8,hk,S,J,Q,V,F,c0,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[d2,d6,d9,h.q.ha,d5,d3,d4,d8,av,cm,hk,hs,hX,lmu,xmu,S,y,F]
   ·rcases h.bucket hg with D|⟨D,K⟩|⟨D,K⟩|⟨D,K⟩
    ·exact jLb fun A=>FQ.f1 Jm 1 S D
    ·linarith only[d2,d6,d5,d3,d4,ut,uv,ue,hk,hs,rv,lmu,xmu,S,y,F,K]
    ·rcases uca nuq with I|⟨I,s⟩
     ·linarith only[d2,d6,h.q.hv.2,d5,d3,d4,ut,uv,hk,hs,lmu,xmu,y,F,D,K,I]
     ·rcases h.vCases with N|⟨N,a3,a4,b3,c2,c3⟩
      ·obtain U|U:=step53 k 0;rcases h.uCases with j|⟨j,c5,c8,c6,c9⟩;obtain o|o:=step53 i 0;linarith only[d9,h.b0,d5,d3,d4,d8,un,ue,hk,xmu,y,D,K,I,s,U,o];linarith only[d2,d5,d3,d4,d8,re,hk,hs,xmu,y,D,K,I,s,N,j,o];linarith only[d2,h.bi,d3,d4,uk,hk,xmu,y,D,K,I,s,N,U,j,c5,c6];linarith only[d2,d6,h.bi,d3,d4,re,ut,ue,hk,xmu,y,D,K,I,s,N,U]
      ·have vr:=hv N
       obtain U|U:=h.byR74 0;exact jLb fun A=>FQ.f2 Jj 1 d2 vr U;linarith only[d2,d6,h.b0,d5,d3,d4,d8,hk,xmu,y,D,K,I,s,N,c3,U]
    ·linarith only[d2,d6,d5,d3,d4,ut,uv,ue,cm,hk,hs,rv,lmu,xmu,y,F,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.cz
  have d4:=h.q.hc
  have d5:=h.q.hX
  have d6:=h.b0
  have d7:=h.q.hv.1
  have d8:=h.q.hi
  have d9:=h.pay.pos
  have e1:=h.q.hL
  have e3:=h.q.hv.2
  have e4:=h.q.ha
  have e5:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with S|⟨S,a5⟩|⟨S,a5⟩|⟨S,a5⟩
  ·specialize one S
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,Q,V,a1⟩|⟨J,Q,V⟩|⟨J,Q,V⟩|⟨J,Q⟩|⟨J,Q,V,a1⟩|⟨J,Q,V⟩|⟨J,Q,V,_⟩|⟨J,Q⟩
   ·exact jLb fun A=>FQ.f8 Jk 2 d7 e3 e4 d6 h.so hg hw high.eq J
   ·exact jLb fun A=>FQ.f8 Jk 3 d7 e3 e4 d6 h.so hg hw high.eq J
   ·linarith only[d4,d5,d2,d7,d6,h.so,d3,d9,ut,av,hg,la,hw,high.eq,J,Q,V]
   ·linarith only[d4,e1,d5,d2,d8,d7,d6,h.so,d3,d9,ut,av,hg,la,high.eq,J,Q]
   ·linarith only[d4,d2,d8,d7,d6,h.so,d3,d9,ut,av,hg,la,high.eq,J,Q,V,a1]
   ·rcases h.uCases with F|⟨F,a0,b5,a8,b8⟩;obtain D|D:=step53 r 22;obtain I|I:=h.byR74 10;exact jLb fun A=>FQ.f9 Jp 0 d2 d7 e3 e4 d6 h.so hg high.eq J I;exact jLb fun A=>FQ.f9 Jp 1 d7 e4 d6 h.so hg ie high.eq J D I;rcases h.vCases with I|⟨I,s,b4,b2,b7,b6⟩;linarith only[d4,e1,d2,d8,d6,d3,d9,e5,hg,la,high.eq,J,Q,V,F,D,I];linarith only[d4,e1,d2,d8,d6,h.so,d3,d9,e5,hg,high.eq,J,Q,V,F,I,s];linarith only[d4,e1,d2,d8,d7,d6,h.so,d3,d9,um,hg,high.eq,J,Q,V,a0,b5]
   ·rcases h.vCases with F|⟨F,a0,b5,a8,b8,c0⟩;rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O,b1⟩|⟨D,K,l,O,b1⟩;linarith only[d4,d5,d2,e4,h.bi,d3,d9,h.pay.floor,av,lm,high.eq,S,J,Q,V,F,K];obtain I|I:=step53 p 53;linarith only[d4,d5,d7,e3,h.bi,d3,ut,high.eq,S,J,Q,V,D,K,l,O,I];obtain N|N:=step53 b 0;obtain U|U:=step53 i 0;linarith only[d4,d5,e4,d3,ut,lm,high.eq,S,J,Q,V,F,D,l,O,N,U];linarith only[d4,d5,d2,d7,d3,ut,high.eq,high.w2,S,J,Q,V,D,K,I,N,U];linarith only[d4,d5,d2,d7,h.bi,d3,ut,high.eq,high.w2,S,J,Q,V,D,K,I,N];obtain I|I:=step53 r 21;exact jLb fun A=>FQ.f6 Jg 1 d2 e4 hg lm F K I;obtain N|N:=h.byR74 10;exact jLb fun A=>FQ.f2 Jj 2 d2 I N;linarith only[d4,d5,d2,d8,h.bi,d3,ut,lm,high.w5,S,J,Q,V,F,D,O,N];linarith only[d4,d5,e3,h.bi,d3,ut,ie,lm,high.eq,S,J,Q,V,F,D,K,O];linarith only[d4,d5,e3,h.bi,d3,ut,ie,lm,high.eq,S,J,Q,V,F,D,K,O];rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O,b1⟩|⟨D,K,l,O,b1⟩;exact jLb fun A=>FQ.f1 Jm 2 b8 D;linarith only[d4,d5,d2,d8,h.bi,d3,e5,high.eq,high.w2,S,J,Q,V,F,a0,c0,O];exact jLb fun A=>FQ.f6 Jg 2 d2 d8 high.w2 F a0 l;exact jLb fun A=>FQ.f6 Jg 3 ie high.w2 F a0 K;exact jLb fun A=>FQ.f6 Jg 3 ie high.w2 F a0 K
   ·rcases se S J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[d4,e1,d5,d2,e3,h.bi,d3,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,S,J,Q]
    ·linarith only[d4,e1,d5,d2,h.bi,d3,h.pay.floor,ut,uv,av,ie,lm,high.eq,high.w2,S,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e1,d5,d2,d8,d6,d3,d9,e5,ut,av,lm,la,high.eq,high.w2,S,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e1,d5,d2,d8,d6,d3,d9,e5,ut,av,lm,la,high.eq,high.w2,S,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e1,d5,d2,d8,d6,d3,d9,un,ut,av,lm,la,high.eq,high.w2,S,a5,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPointA3263

section ProofsPointF3263
namespace ProximityPrize.SubmissionBinaryLower
private def YF:FQ.R:=.le QbD QpY
private abbrev Jr:List FQ.C:=[⟨[Wa4,QY6],[1,1]⟩,⟨[Zh,Vi],[1,1]⟩,⟨[Vi,Zh],[1,1]⟩]
private theorem Jh:FQ.allOk 1 Jr=true:=by decide +kernel
private abbrev Js:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QbV,XdK,Vb8],[1,1,1]⟩]
private theorem Jl:FQ.allOk 2 Js=true:=by decide +kernel
private abbrev Jx:List FQ.C:=[⟨[Qk,QvV,QLb,Vtv,ZSA],[4,4,4,1,4]⟩,⟨[Qc3,QwE,QRv,X96,ZH,QnH,W1x],[10,12,(-6),1,(-6),2,10]⟩,⟨[Xo,Qw,QwE,QlY,WP,Qgt,XGu],[7,6,8,2,3,3,12]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩,⟨[Xo,Xe,ZdU,.le Q3 Qrg,.le (.sub Qcr (.mul 2 QNv)) Q3,Qax,.le Qid Zgc],[2,2,4,1,1,(-2),2]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩]
private theorem Y8:FQ.allOk 6 Jx=true:=by decide +kernel
private abbrev Jy:List FQ.C:=[⟨[Qw,Xe,YF,Wks,Wku,XGN,Qax,QRw,QCl],[10,135,20,1,1,5,(-135),65,80]⟩,⟨[Qk,QvV,YF,Wks,XdJ,Qdx,W1S,QD],[93,93,10,1,15,98,3,60]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQq],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQr],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,QiQ,.eq Qqq Qrg,VuD],[14,6,6,2,2,12,(-6),1,10]⟩]
private theorem Ja:FQ.allOk 8 Jy=true:=by decide +kernel
private abbrev Jz:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,Q6i,Qmo,WEJ,W1D],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,QM,Qk,QcZ,Q6i,Qnk,Qmo,WEJ,WxG,XFA],[14,6,2,2,12,6,(-6),1,16,6]⟩]
private theorem Jo:FQ.allOk 9 Jz=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uC7S:Rules53 .f 32 ⟨18540540,17517523,-16452444,4584629,9010005,-13594034,-1700649,0,2473057,50,247329,2894909,-6022633,0,384569,94624,140018⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.q.hL
  have d4:=h.q.hX
  have d5:=h.bi
  have d6:=h.q.hv.1
  have d7:=h.q.hi
  have d8:=h.pay.pole.1
  have d9:=h.q.he.2
  have e0:=h.pay.pos
  have e2:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[d2,d7,d5,e0,d8,un,ue,ezr,erz,kz,t0,l0,x0,y0]
  ·rcases h.noGPay with F|⟨F,a0⟩|F
   ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩;linarith only[d2,d3,d4,d6,d5,e0,un,ezr,erz,az,hz.hw,t0,y0,F,K];linarith only[d2,d3,d4,d6,h.q.hv.2,h.so,h.limit,e0,ut,ez,t0,y0,F,D,K];linarith only[d2,d3,d4,e2,d6,h.q.hr,d5,h.limit,ut,erz,t0,y0,F,D,O];linarith only[d2,d3,d4,d6,d5,h.limit,d8,un,ez,ezr,erz,t0,y0,F,O];linarith only[d2,d3,d4,d6,h.q.hr,d5,d8,ut,ezr,erz,t0,y0,F,l,O];linarith only[d2,d3,d4,d6,d5,h.limit,d8,un,ez,ezr,erz,t0,y0,F,O];linarith only[d2,d3,d4,d6,d5,h.limit,d8,un,ez,ezr,erz,t0,y0,F,O]
   ·linarith only[d2,d3,d4,e2,d6,h.q.hr,d5,e0,h.pay.floor,av,ezr,erz,t0,y0,a0]
   ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩
    ·linarith only[d2,d3,d4,e2,d6,h.q.hv.2,h.q.hr,d5,av,ezr,erz,t0,y0,F,K]
    ·linarith only[d2,d3,d4,d9,d7,d5,h.limit,d8,un,ez,ezr,t0,y0,F,K]
    ·linarith only[d2,d3,d4,e2,d7,d6,h.q.hr,d5,h.limit,ut,erz,t0,y0,D,O]
    ·linarith only[d2,d3,d4,d9,d7,d6,d5,h.limit,d8,un,ezr,erz,t0,y0,O]
    ·linarith only[d2,d3,d4,d6,h.q.ha,d5,d8,re,ut,ue,erz,t0,y0,l,O]
    ·obtain I|I:=ubS (ubj a) (by decide) 0
     ·linarith only[d2,d3,d4,d7,d6,h.q.hr,d5,d8,un,ay,ezr,t0,y0,F,O,I]
     ·obtain N|N:=step53 p 62
      ·rcases h.vCases with U|⟨U,a6,a9,b9,d0,d1⟩
       ·obtain j|j:=step53 r 0;linarith only[d2,d3,d4,d5,h.oddLimit,re,ut,ar,t0,y0,F,D,O,I,U,j];linarith only[d2,d3,d4,d6,d5,ut,ez,erz,t0,y0,F,D,O,N,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
        exact jLb fun A=>FQ.f8 Ja 0 e2 h.q.hv.2 t0 F O N U a6 vr
      ·obtain U|U:=step53 a 2;linarith only[d2,d3,d4,d7,d5,d8,h.oddLimit,re,un,ezr,t0,y0,F,O,I,U];obtain j|j:=step53 e 0;linarith only[d2,d3,d4,d5,h.limit,ut,erz,t0,y0,F,D,O,N,U,j];obtain o|o:=step53 p 88;obtain a7|a7:=step53 w 0;exact jLb fun A=>FQ.f8 Ja 1 d6 ez t0 F U j o a7;linarith only[d2,d3,d4,d6,d5,ut,ez,erz,t0,y0,F,D,O,j,a7];obtain a7|a7:=step53 k 9;linarith only[d2,d3,d4,d7,d5,re,ut,ez,erz,y0,D,j,o,a7];linarith only[d2,d3,d4,d9,d7,d6,d5,re,ut,erz,y0,F,D,U,a7]
    ·obtain I|I:=step53 a 2;linarith only[d2,d3,d4,d7,d5,h.limit,d8,un,ue,ezr,erz,t0,y0,O,I];obtain N|N:=step53 k 8;linarith only[d2,d3,d4,d6,d5,h.limit,ut,ez,erz,t0,y0,D,O,I,N];obtain U|U:=step53 p 88;obtain j|j:=step53 r 1;linarith only[d2,d3,d4,d6,d5,ut,ez,erz,y0,F,D,I,N,U,j];linarith only[d2,d3,d4,d9,d7,d5,ut,ez,erz,y0,F,D,O,N,j];obtain j|j:=step53 k 9;linarith only[d2,d3,d4,d9,d7,d5,h.limit,ut,erz,t0,y0,D,I,U,j];linarith only[d2,d3,d4,d9,d7,d6,d5,d8,ut,ezr,erz,y0,F,I,j]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   obtain F|F:=h.byR74 3
   ·exact jLb fun A=>FQ.f6 Y8 0 d6 ez kwz tf F
   ·obtain D|D:=ubV hb0 (by decide) (-2)
    ·linarith only[d2,d3,d4,d9,d7,h.b0,h.so,e0,ut,uk,ez,kwz,y0,D]
    ·rcases h.vCases with I|⟨I,s,b4,b2,b7,b6⟩
     ·rcases h.uCases with N|⟨N,a3,a4,b3,c2⟩;linarith only[d2,d3,d4,d9,d7,h.b0,h.so,e0,d8,y0,F,D,I,N];linarith only[d2,d3,d4,d9,d7,d5,e0,um,uk,y0,F,D,I,a3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[d2,d3,d4,d7,d5,e0,d8,kz,y0,F,D,I,b6,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d4:=h.q.he.2
  have d8:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨W,B⟩|⟨W,B⟩;rcases hf with F|F;rcases more (by omega) with D|D;linarith only[h.q.hL,h.q.hX,d4,h.q.hi,h.q.ha,h.b0,h.so,d8,h.pay.pole.1,un,av,cm,hg,B,F,D];linarith only[h.q.hL,h.q.hX,d4,h.q.hi,h.b0,h.so,d8,un,ut,uv,cm,hg,W,B,D];rcases more (by omega) with D|D;linarith only[h.q.hL,h.q.hX,d4,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,d8,h.pay.pole.1,av,cm,hg,W,B,D];linarith only[h.q.hL,h.q.hX,d4,h.q.hi,h.b0,h.so,d8,un,ut,uv,cm,hg,W,B,D];linarith only[h.q.hL,h.q.hX,d4,h.q.hi,h.q.hv.2,h.b0,h.so,d8,ut,uv,cm,gr,her,W,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.pay.pos
  have d4:=h.q.hi
  have d5:=h.b0
  have d6:=h.so
  have d7:=h.pay.pole.1
  have d8:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,Q⟩|⟨J,Q,V,a1⟩|⟨J,Q,V,a1⟩|⟨J,Q,V⟩
   ·rcases nu with F|F;linarith only[d8,d2,d4,h.q.ha,d5,d6,d3,un,ut,av,hg,hk,hL,hX,J,Q,F];linarith only[d8,d2,d4,d5,d6,d3,d7,un,uv,hg,hk,hL,hX,J,Q,F]
   ·rcases nu with F|F;linarith only[d8,d2,d4,h.q.ha,d5,d6,d3,un,ut,av,hg,hk,J,Q,V,a1,F];linarith only[d8,d2,d4,d5,d6,d3,d7,un,uv,hg,hk,J,Q,V,a1,F]
   ·rcases nu with F|F;linarith only[d8,d2,d4,h.q.ha,d5,d6,d3,un,ut,av,hg,hk,J,Q,V,a1,F];obtain D|D:=h.byR74 7;linarith only[d8,d2,h.q.hv.2,d5,d6,d3,ut,uv,hg,hk,J,Q,V,a1,F,D];linarith only[d8,d2,d4,d5,d6,d3,d7,un,uv,hk,S,Q,V,a1,D]
   ·rcases h.vCases with F|⟨F,a0,b5,a8,b8,c0⟩
    ·obtain D|D:=step53 w 0;linarith only[d8,d4,h.bi,d3,re,ut,ur,ue,hk,S,J,Q,V,F,D];rcases h.uCases with I|⟨I,s,b4,b2,b7⟩;obtain N|N:=step53 i 0;linarith only[d8,d2,h.q.hv.1,d5,d6,d3,d7,hk,S,J,Q,V,D,I,N];linarith only[d8,d2,d5,d6,d3,d7,re,hk,S,J,Q,V,F,I,N];linarith only[d8,d2,d4,h.bi,d3,uk,ur,hk,S,J,Q,V,F,I,s]
    ·have vr:=hv F
     obtain D|D:=h.byR74 0;exact jLb fun A=>FQ.f2 Jl 0 d2 vr D;linarith only[d8,d2,d4,d5,d6,d3,d7,hk,S,J,Q,V,F,c0,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[d2,d4,h.q.hv.1,h.q.ha,d5,d6,d3,d7,av,ue,cm,hs,lmu,xmu,S,y,F]
   ·rcases h.bucket hg with D|⟨D,K⟩|⟨D,K⟩|⟨D,K⟩
    ·exact jLb fun A=>FQ.f1 Jh 0 S D
    ·linarith only[d2,d4,d5,d6,d3,d7,ut,ue,hk,rv,lmu,xmu,S,y,F,K]
    ·rcases uca nuq with I|⟨I,s⟩
     ·linarith only[d2,d4,h.bi,d3,d7,un,uv,hk,hs,lmu,xmu,y,F,D,K,I]
     ·rcases h.vCases with N|⟨N,a3,a4,b3,c2,c3⟩
      ·obtain U|U:=step53 w 0;linarith only[d4,h.bi,d3,re,ut,ur,ue,hk,xmu,y,D,K,I,s,N,U];rcases h.uCases with j|⟨j,c5,c8,c6,c9⟩;obtain o|o:=step53 i 0;linarith only[d2,h.q.hv.1,d5,d6,d3,d7,hk,xmu,y,D,K,I,s,U,j,o];linarith only[d2,d5,d6,d3,d7,re,hk,xmu,y,D,K,I,s,N,j,o];linarith only[d2,d4,h.bi,d3,uk,ur,hk,xmu,y,D,K,I,s,N,j,c5]
      ·have vr:=hv N
       obtain U|U:=h.byR74 0;exact jLb fun A=>FQ.f2 Jl 0 d2 vr U;linarith only[d2,d4,d5,d6,d3,d7,hk,xmu,y,D,K,I,s,N,c3,U]
    ·linarith only[d2,d4,d5,d6,d3,d7,ut,ue,cm,hk,rv,lmu,xmu,y,F,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.q.hc
  have d4:=h.q.hX
  have d5:=h.pay.pole.1
  have d6:=h.q.hv.1
  have d8:=h.q.hi
  have d9:=h.pay.pos
  have e0:=h.q.hL
  have e3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with S|⟨S,a5⟩|⟨S,a5⟩|⟨S,a5⟩
  ·specialize one S
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,Q,V,a1⟩|⟨J,Q,V⟩|⟨J,Q,V⟩|⟨J,Q⟩|⟨J,Q,V,a1⟩|⟨J,Q,V⟩|⟨J,Q,V,_⟩|⟨J,Q⟩
   ·exact jLb fun A=>FQ.f8 Ja 2 d6 e3 h.q.ha h.b0 h.so hg hw high.eq J
   ·exact jLb fun A=>FQ.f8 Ja 3 d6 e3 h.q.ha h.b0 h.so hg hw high.eq J
   ·linarith only[d3,d4,d2,d6,h.b0,d9,d5,ut,av,hg,la,hw,high.eq,J,Q,V]
   ·linarith only[d3,e0,d4,d2,d8,d6,h.b0,d9,d5,ut,av,hg,la,high.eq,J,Q]
   ·linarith only[d3,d2,d8,d6,h.b0,d9,d5,ut,av,hg,la,high.eq,J,Q,V,a1]
   ·obtain F|F:=step53 r 22;linarith only[d3,e0,d2,d6,h.b0,d9,d5,un,av,hg,la,high.eq,J,Q,V,F];rcases h.vCases with D|⟨D,K,l,O,b1,c1⟩;rcases h.uCases with I|⟨I,s,b4,b2,b7⟩;linarith only[d3,e0,d2,d8,h.b0,h.so,d9,d5,S,J,Q,V,F,D,I];linarith only[d3,e0,d2,d8,h.b0,h.so,d9,um,hg,high.eq,J,Q,V,D,s,b4];obtain I|I:=h.byR74 11;exact jLb fun A=>FQ.f6 Y8 1 d2 hg high.eq J K O I;linarith only[d3,e0,d8,h.bi,d5,h.pay.floor,ie,high.eq,S,J,Q,V,D,K,c1,I]
   ·rcases h.vCases with F|⟨F,a0,b5,a8,b8,c0⟩;rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O,b1⟩|⟨D,K,l,O,b1⟩;linarith only[d3,d4,d2,h.q.ha,h.bi,d9,av,lm,high.eq,high.w2,S,J,Q,V,F,K];obtain I|I:=step53 p 53;linarith only[d3,d4,d6,e3,h.bi,ut,high.eq,S,J,Q,V,D,K,l,O,I];obtain N|N:=step53 b 0;linarith only[d3,d4,h.q.ha,ut,lm,high.eq,S,J,Q,V,F,D,l,O,I,N];linarith only[d3,d4,d2,h.q.ha,h.bi,ut,lm,high.eq,S,J,Q,V,F,D,I,N];obtain I|I:=step53 r 21;exact jLb fun A=>FQ.f6 Y8 2 d2 h.q.ha hg lm F K I;obtain N|N:=h.byR74 10;exact jLb fun A=>FQ.f2 Jl 1 d2 I N;linarith only[d3,d4,d2,d8,h.bi,ut,lm,high.w5,S,J,Q,V,F,D,O,N];linarith only[d3,d4,d6,e3,h.bi,ut,ie,lm,high.eq,S,J,Q,V,D,K,O];linarith only[d3,d4,d6,e3,h.bi,ut,ie,lm,high.eq,S,J,Q,V,D,K,O];rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O,b1⟩|⟨D,K,l,O,b1⟩;exact jLb fun A=>FQ.f1 Jh 1 b8 D;linarith only[d3,d4,d2,d8,h.bi,d5,high.eq,high.w2,S,J,Q,V,F,a0,c0,O];exact jLb fun A=>FQ.f6 Y8 3 d2 d8 high.w2 F a0 l;exact jLb fun A=>FQ.f6 Y8 4 ie high.w2 F a0 K;exact jLb fun A=>FQ.f6 Y8 4 ie high.w2 F a0 K
   ·rcases se S J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[d3,e0,d4,d2,d6,h.bi,d5,h.pay.floor,ut,av,lm,high.eq,high.w2,S,J,y7]
    ·linarith only[d3,e0,d4,d2,d6,h.bi,d5,h.pay.floor,ut,av,lm,high.eq,high.w2,S,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e0,d4,d2,d8,h.b0,d9,d5,ut,av,lm,la,high.eq,high.w2,S,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e0,d4,d2,d8,h.b0,d9,d5,ut,av,lm,la,high.eq,high.w2,S,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e0,d4,d2,d8,h.b0,d9,d5,ut,av,lm,la,high.eq,high.w2,S,a5,y]
theorem uC7T:Rules53 .f 32 ⟨17662273,17810434,-16729549,4841073,8981588,-13822061,-1702505,0,2884682,21100895,251475,2104480,-6676885,0,467304,0,160257⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.b0
  have d4:=h.q.hL
  have d5:=h.q.hi
  have d6:=h.pay.pole.1
  have d7:=h.q.hv.1
  have d8:=h.pay.pos
  have d9:=h.q.he.2
  have e1:=h.q.he.1
  have e2:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[d2,d5,d3,h.so,d8,d6,un,ue,ezr,erz,t0,l0,y0]
  ·rcases h.noGPay with F|⟨F,a0⟩|F
   ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩;linarith only[d2,d4,e1,d7,e2,d3,d8,av,ezr,erz,t0,y0,F,K];linarith only[d2,d4,e1,d7,d3,h.limit,d8,ut,ez,t0,y0,F,D,K];linarith only[d2,d4,e1,d7,e2,d3,h.limit,ut,erz,t0,y0,F,D,O];linarith only[d2,d4,d3,h.limit,d6,re,ut,ez,ezr,erz,t0,y0,F,O];linarith only[d2,d4,d7,e2,d3,re,ut,erz,t0,y0,F,D,l,O];linarith only[d2,d4,d3,h.limit,d6,re,ut,ez,ezr,erz,t0,y0,F,O];linarith only[d2,d4,d3,h.limit,d6,re,ut,ez,ezr,erz,t0,y0,F,O]
   ·linarith only[d2,d4,e1,d7,e2,h.q.ha,d3,d8,h.pay.floor,ezr,erz,t0,y0,a0]
   ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩|⟨D,K,l,O⟩
    ·linarith only[d2,d4,e1,d7,h.q.hv.2,e2,d3,av,ezr,erz,t0,y0,F,K]
    ·linarith only[d2,d4,d9,d5,d3,h.limit,d6,un,ez,ezr,t0,y0,F,K]
    ·linarith only[d2,d4,e1,d5,d7,e2,d3,h.limit,ut,erz,t0,y0,D,O]
    ·linarith only[d2,d4,d5,d3,h.limit,d6,un,ue,ez,ezr,erz,t0,y0,O]
    ·linarith only[d2,d4,d7,d3,d6,ut,av,ue,ezr,erz,t0,y0,l,O]
    ·obtain I|I:=ubS (ubj a) (by decide) 0
     ·linarith only[d2,d4,d5,e2,d3,d6,un,ue,ay,ezr,t0,y0,F,O,I]
     ·obtain N|N:=step53 p 62
      ·rcases h.vCases with U|⟨U,a6,a9,b9,d0,d1⟩
       ·obtain j|j:=step53 r 0;linarith only[d2,d4,d3,h.oddLimit,re,ut,ar,t0,y0,F,D,O,I,U,j];linarith only[d2,d4,d7,d3,ut,ez,erz,t0,y0,F,D,O,N,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
        exact jLb fun A=>FQ.f8 Ja 0 e1 h.q.hv.2 t0 F O N U a6 vr
      ·obtain U|U:=step53 a 2;linarith only[d2,d4,d3,d6,h.oddLimit,un,ue,ez,ezr,t0,y0,F,O,I,U];obtain j|j:=step53 e 0;linarith only[d2,d4,d3,h.limit,ut,erz,t0,y0,F,D,O,N,U,j];obtain o|o:=step53 p 88;obtain a7|a7:=step53 w 0;exact jLb fun A=>FQ.f8 Ja 1 d7 ez t0 F U j o a7;linarith only[d2,d4,d7,d3,ut,ez,erz,t0,y0,F,D,O,j,a7];obtain a7|a7:=step53 k 9;linarith only[d2,d4,d5,d3,re,ut,ez,erz,y0,D,j,o,a7];linarith only[d2,d4,d9,d5,d7,d3,re,ut,erz,y0,F,D,U,a7]
    ·obtain I|I:=step53 a 2;linarith only[d2,d4,d5,d3,h.limit,d6,un,ue,ezr,erz,t0,y0,O,I];obtain N|N:=step53 k 8;linarith only[d2,d4,d7,d3,h.limit,ut,ez,erz,t0,y0,D,O,I,N];obtain U|U:=step53 p 88;obtain j|j:=step53 w 0;linarith only[d2,d4,d3,d6,un,ez,ezr,t0,y0,F,I,N,U,j];linarith only[d2,d4,d7,d3,h.limit,ut,ez,erz,y0,F,D,O,N,j];obtain j|j:=step53 k 9;linarith only[d2,d4,d9,d5,d3,h.limit,ut,erz,t0,y0,D,I,U,j];linarith only[d2,d4,d9,d7,d3,h.limit,ut,ez,erz,y0,F,D,I,j]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   obtain F|F:=h.byR74 3
   ·exact jLb fun A=>FQ.f6 Y8 0 d7 ez kwz tf F
   ·obtain D|D:=ubV hb0 (by decide) (-2)
    ·linarith only[d2,d4,d9,d5,d3,h.so,d8,ut,uk,ez,kwz,y0,D]
    ·rcases h.vCases with I|⟨I,s,b4,b2,b7,b6⟩
     ·rcases h.uCases with N|⟨N,a3,a4,b3,c2⟩;rcases h.ucJ with ⟨U,a6⟩|⟨U,a6⟩|⟨U,a6,a9,b9⟩|⟨U,a6,a9,b9⟩|⟨U,a6,a9,b9⟩|⟨U,a6,a9,b9⟩|⟨U,a6,a9,b9⟩;linarith only[d2,d4,d9,d5,d3,h.so,d8,y0,F,D,I,N,U];obtain j|j:=ubS (ubj a) (by decide) 0;obtain o|o:=step53 r 8;linarith only[d2,d4,d5,h.q.hK,d3,d8,d6,y0,F,D,I,N,o];linarith only[d2,d4,d9,d5,d3,d8,d6,ay,y0,D,I,N,a6,j,o];obtain o|o:=step53 w 0;linarith only[d2,d4,d5,d3,d8,d6,kwz,y0,F,D,I,N,o];linarith only[d2,d4,d9,d7,d3,h.so,d8,d6,ez,tf,y0,N,o];linarith only[d2,d4,d9,d5,d3,h.so,d8,d6,tf,y0,I,N,a6,a9];linarith only[d2,d4,d9,d5,d3,h.so,d8,d6,tf,y0,I,N,a6,a9];linarith only[d2,d4,d9,d5,d3,h.so,d8,d6,tf,y0,I,N,a6,a9];linarith only[d2,d4,d9,d5,d3,h.so,d6,tf,y0,I,N,a6,a9,b9];linarith only[d2,d4,d9,d5,d3,h.so,d6,tf,y0,I,N,a6,a9,b9];rcases h.fix with U|⟨U,a6,a9⟩;exact jLb fun A=>FQ.f1 Jh 2 a3 U;linarith only[d2,d4,d9,d5,d3,d8,uk,y0,F,D,I,N,a4,a9]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases h.neg hz with N|⟨N,a3⟩;linarith only[d2,d4,d5,d3,d8,d6,tf,y0,I,b2,b6,ve,N];linarith only[d2,d4,d5,d3,d8,d6,kz,tf,y0,I,b6,ve,a3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.he.1
  have d6:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨W,B⟩|⟨W,B⟩;rcases hf with F|F;rcases more (by omega) with D|D;linarith only[h.q.hL,d3,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,d6,h.pay.pole.1,av,cm,hg,B,F,D];linarith only[h.q.hL,d3,h.q.hi,h.b0,h.so,d6,ut,uv,cm,hg,ie,W,B,D];rcases more (by omega) with D|D;linarith only[h.q.hL,d3,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,d6,h.pay.pole.1,av,cm,hg,W,B,D];linarith only[h.q.hL,d3,h.q.hi,h.b0,h.so,d6,ut,uv,cm,hg,ie,W,B,D];rcases hf with F|F;linarith only[h.q.hL,d3,h.q.hi,h.b0,h.so,d6,ut,uv,cm,hg,ie,W,B,F];linarith only[h.q.hL,d3,h.q.hi,h.q.ha,h.b0,d6,h.pay.pole.1,av,cm,hg,ie,ef,hw,B,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.b0
  have d3:=h.pay.pos
  have d4:=h.q.hi
  have d6:=h.q.hc
  have d7:=h.q.he.1
  have d8:=h.pay.pole.1
  have d9:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,Q⟩|⟨J,Q,V,a1⟩|⟨J,Q,V,a1⟩|⟨J,Q,V⟩
   ·rcases nu with F|F;linarith only[d6,d7,d4,d9,h.q.ha,d2,h.so,d3,d8,av,hg,hk,hL,J,Q,F];linarith only[d6,d7,d4,d2,h.so,d3,ut,uv,hg,ie,hk,hL,J,Q,F]
   ·rcases nu with F|F;linarith only[d6,d7,d4,d9,h.q.ha,d2,h.so,d3,d8,av,hg,hk,J,Q,a1,F];linarith only[d6,d7,d4,d2,h.so,d3,ut,uv,hg,ie,hk,J,Q,a1,F]
   ·rcases nu with F|F
    ·linarith only[d6,d7,d4,d9,h.q.ha,d2,h.so,d3,d8,av,hg,hk,J,Q,a1,F]
    ·obtain D|D:=step53 w 10
     ·rcases h.vCases with I|⟨I,s,b4,b2,b7,b6⟩
      ·rcases h.fix with N|⟨N,a3,a4⟩;linarith only[d6,d7,d4,d2,d3,ut,hg,hk,J,Q,a1,F,D,I,N];linarith only[d6,d7,d2,d3,um,av,hg,ie,hk,J,Q,a1,F,D,I,a4]
      ·have vr:=hv I
       obtain N|N:=h.byR74 7;exact jLb fun A=>FQ.f6 Y8 5 h.q.he.2 h.q.hv.2 hg J F I N;linarith only[d6,d4,d2,d3,d8,ie,hk,S,Q,a1,D,I,b6,N]
     ·linarith only[d6,d7,d9,d2,h.so,d3,um,ut,ie,hs,S,Q,a1,D]
   ·linarith only[d6,d4,d2,h.so,d3,d8,un,ur,ue,ie,hk,S,J,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F;linarith only[d7,d4,d9,h.q.ha,d2,h.so,d3,d8,av,ur,cm,hs,lmu,S,y,F];rcases h.bucket hg with D|⟨D,K⟩|⟨D,K⟩|⟨D,K⟩;exact jLb fun A=>FQ.f1 Jh 0 S D;linarith only[d4,d2,h.so,d3,d8,un,ur,ie,hk,rv,lmu,S,y,F,K];rcases uca nuq with I|⟨I,s⟩;linarith only[d7,d4,d2,d3,ut,uv,ie,hk,hs,lmu,y,F,D,K,I];linarith only[d4,d2,h.so,d3,d8,un,ur,ue,ie,hk,y,D,K,I,s];linarith only[d4,d2,h.so,d3,d8,un,ur,ue,cm,ie,hk,lmu,y,F,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.b0
  have d3:=h.q.hc
  have d4:=h.q.hi
  have d5:=h.so
  have d6:=h.q.he.1
  have d7:=h.q.hv.1
  have d8:=h.pay.pos
  have d9:=h.pay.pole.1
  have e0:=h.q.hL
  have e1:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with S|⟨S,a5⟩|⟨S,a5⟩|⟨S,a5⟩
  ·specialize one S
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,Q,V,a1⟩|⟨J,Q,V⟩|⟨J,Q,V⟩|⟨J,Q⟩|⟨J,Q,V,a1⟩|⟨J,Q,V⟩|⟨J,Q,V,_⟩|⟨J,Q⟩
   ·exact jLb fun A=>FQ.f8 Ja 2 d7 h.q.hv.2 e1 d2 d5 hg hw high.eq J
   ·exact jLb fun A=>FQ.f8 Ja 3 d7 h.q.hv.2 e1 d2 d5 hg hw high.eq J
   ·linarith only[d3,d7,e1,d2,d5,d8,d9,av,hg,ie,hw,high.eq,J,Q,V]
   ·obtain F|F:=h.byR74 14;obtain D|D:=step53 r 28;exact jLb fun A=>FQ.f8 Ja 4 d7 h.q.hv.2 e1 d2 d5 hg high.eq J D;linarith only[d3,e0,d4,d2,d8,un,ut,av,hg,la,high.eq,J,Q,F,D];rcases h.uCases with D|⟨D,K,l,O,b1⟩;linarith only[d3,e0,d6,d4,d2,d5,d8,d9,ie,S,J,Q,F,D];linarith only[d3,e0,d6,d4,d2,d5,d8,um,uv,hg,high.eq,J,Q,K,l]
   ·linarith only[d3,d6,d4,d7,e1,d2,d5,d8,d9,av,hg,high.eq,J,Q,a1]
   ·obtain F|F:=step53 r 22;obtain D|D:=h.byR74 10;exact jLb fun A=>FQ.f9 Jo 0 h.q.he.2 d7 h.q.hv.2 e1 d2 d5 hg high.eq J D;exact jLb fun A=>FQ.f9 Jo 1 d7 e1 d2 d5 hg ie high.eq J F D;rcases h.uCases with D|⟨D,K,l,O,b1⟩;rcases h.vCases with I|⟨I,s,b4,b2,b7,b6⟩;obtain N|N:=h.byR74 11;linarith only[d3,e0,d4,d2,d5,d8,d9,S,J,V,F,D,I,N];linarith only[d3,e0,d6,d4,d2,d5,d8,d9,S,J,V,D,I,N];obtain N|N:=h.byR74 11;exact jLb fun A=>FQ.f6 Y8 1 h.q.he.2 hg high.eq J s b2 N;linarith only[d3,e0,d4,d2,d9,h.pay.floor,ie,high.eq,S,J,V,D,I,s,N];linarith only[d3,e0,d6,d4,d2,d5,d8,um,uv,hg,high.eq,J,V,K,l]
   ·rcases h.ubv high with ⟨F,a0⟩|⟨F,a0,b5,a8⟩|⟨F,a0,b5,a8⟩|⟨F,a0,b5,a8,b8⟩|⟨F,a0,b5,a8,b8⟩;obtain D|D:=h.byR74 10;linarith only[d3,h.q.he.2,d7,e1,d2,d8,av,lm,high.w2,S,J,Q,V,a0,D];linarith only[d3,d6,d4,d2,h.pay.floor,av,ie,lm,high.eq,S,J,Q,V,a0,D];obtain D|D:=h.byR74 10;linarith only[d3,d7,e1,d2,ut,high.eq,high.w2,S,J,Q,V,F,b5,a8,D];rcases h.vCases with I|⟨I,s,b4,b2,b7,b6⟩;obtain N|N:=step53 p 79;linarith only[d3,d2,ut,ie,high.eq,S,J,Q,V,F,a0,a8,D,I,N];linarith only[d3,d6,d4,d2,ut,high.eq,S,J,Q,V,F,a0,D,I,N];linarith only[d3,d4,d2,d9,ie,high.eq,S,J,Q,V,a8,D,I,s,b6];rcases h.vCases with D|⟨D,K,l,O,b1,c1⟩;linarith only[d3,d4,e1,d2,ut,lm,high.eq,S,J,Q,V,F,a0,a8,D];exact jLb fun A=>FQ.f6 Y8 6 h.q.he.2 d4 high.w2 b5 D K;linarith only[d3,d6,d7,d2,ut,ie,lm,high.eq,S,J,Q,V,F,a0,a8];linarith only[d3,d6,d7,d2,ut,ie,lm,high.eq,S,J,Q,V,F,a0,a8]
   ·rcases se S J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[d3,e0,d6,d2,d9,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,S,J,y7]
    ·linarith only[d3,e0,d6,d2,d9,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,S,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e0,d6,d4,d2,d5,d8,d9,un,av,lm,high.eq,high.w2,S,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e0,d6,d4,d2,d5,d8,d9,un,av,lm,high.eq,high.w2,S,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e0,d6,d4,d7,e1,d2,d5,d8,d9,av,high.eq,high.w2,S,a5,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPointF3263
