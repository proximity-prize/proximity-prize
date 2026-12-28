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
namespace ProximityPrize.SubmissionBinaryLower
private def Jg:FQ.R:=.eq Q3 (.sub WQs QW)
private abbrev UN:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem UF:FQ.allOk 1 UN=true:=by decide +kernel
private abbrev UO:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩]
private theorem UK:FQ.allOk 2 UO=true:=by decide +kernel
private abbrev UZ:List FQ.C:=[⟨[Wp6,.le XK QiB,.le QiB QH],[1,1,1]⟩]
private theorem UL:FQ.allOk 4 UZ=true:=by decide +kernel
private abbrev U1:List FQ.C:=[⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Qa,Qgw,Zdh,Qax,Vbq,XFw,Wbr],[1,1,(-1),(-1),1,1,3]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩]
private theorem Uz:FQ.allOk 6 U1=true:=by decide +kernel
private abbrev U2:List FQ.C:=[⟨[Qc3,Wfd,WqF,.eq QJW QW,.le W2c WkY,.le WlB (.mul 2 Wk7),QA6,QnH],[20,27,24,(-3),12,20,(-12),4]⟩,⟨[Xo,Qo,WeV,Qoq,Qdm,Qgt,.le QAh (.add (.sub ZWf QF) Qhn)],[80,24,7,14,3,12,17]⟩]
private theorem UC:FQ.allOk 7 U2=true:=by decide +kernel
private abbrev U3:List FQ.C:=[⟨[Xo,Xe,QGc,Qdm,.eq QF XT,Qax,QRw,.le (.sub Xkf QH) (.mul 2 (.neg QFe)),.le Q3 W2O],[3,1,(-1),1,1,(-5),(-1),3,2]⟩]
private theorem UD:FQ.allOk 8 U3=true:=by decide +kernel
private abbrev U4:List FQ.C:=[⟨[Qj,Qp,Qc,Qk,Qb8,Qmq,QPK,Qf9,Jg,X99],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qc,Qk,Qb8,Qmq,QPK,Qf9,Jg,Xdl],[14,6,1,2,2,1,2,5,(-1),1]⟩,⟨[Qa,Qgw,Q5Q,ZeL,.eq Q9 V5,.le (.mul 11 QF) QpY,Qax,Vn,VsW,.le Xgl (.mul 4 WbG)],[16,24,4,8,8,3,(-56),(-8),17,12]⟩]
private theorem UE:FQ.allOk 9 U4=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uD0U {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨S,U,c0,f3⟩|⟨S,U⟩|⟨S,U⟩|⟨S,U⟩|⟨S,U⟩;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,S,U,f3];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,hmin,ezr,erz,S,U];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,S,U];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,S,U];linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,hmin,ez,kz,kwz,S,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.q.he.2
  have k6:=h.q.hi
  have k7:=h.bi
  have k8:=h.cz
  have k9:=h.q.hL
  have l0:=h.so
  have l1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨S,U⟩|⟨S,U⟩|⟨S,U,c0⟩|⟨S,U,c0⟩|⟨S,U⟩;rcases hf with D|D;linarith only[l1,k9,k5,k6,h.q.hK,k7,l0,k8,un,ut,uv,hmin,hg,U,D];linarith only[l1,k9,k5,k6,h.q.hK,k7,l0,k8,un,ut,uv,av,hmin,hg,U,D];rcases hf with D|D;linarith only[l1,k9,k5,k6,k7,l0,k8,un,ut,uv,hmin,hg,S,U,D];rcases h.far1 hg more S with I|I;obtain W|W:=ubV hwke (by decide) 86;rcases h.vCases with Q|⟨Q,e8,h5,h6,k1,k2⟩;linarith only[l1,k9,k5,k6,h.q.ha,k7,l0,k8,un,ut,hmin,hg,S,U,D,Q];exact jLb fun A=>FQ.f7 UC 0 k5 hmin hg S D W e8 h6;obtain Q|Q:=h.byH74 8;rcases h.bucket hg with V|⟨V,b3⟩|⟨V,b3⟩|⟨V,b3⟩;linarith only[l1,k9,k5,k6,k7,l0,k8,un,ut,uv,S,U,W,Q,V];linarith only[k9,k5,k6,k7,l0,k8,un,ut,uv,av,hmin,S,U,D,V,b3];linarith only[k9,k5,k6,k7,l0,k8,un,ut,uv,av,hmin,S,U,D,V,b3];linarith only[k9,k5,k6,k7,l0,k8,un,ut,uv,av,hmin,S,U,D,V,b3];obtain V|V:=h.byR74 79;linarith only[l1,k9,k5,k6,k7,l0,k8,un,ut,av,hg,S,U,D,Q,V];obtain B|B:=h.byH74 9;linarith only[k9,k5,k6,k7,l0,k8,un,ut,uv,av,cm,S,U,D,V,B];obtain l|l:=step53 r 177;linarith only[l1,k9,k5,k6,k7,l0,k8,un,ut,av,hg,S,U,D,B,l];obtain j|j:=h.byH74 10;linarith only[k9,k5,k6,k7,l0,k8,un,ut,uv,av,cm,S,U,D,l,j];linarith only[l1,k9,k5,k6,k7,l0,k8,un,ut,uv,av,hg,S,U,D,j];linarith only[k9,k5,k6,k7,l0,k8,un,ut,uv,av,cm,hmin,S,U,D,I];rcases hp with D|⟨D,K⟩|D;exact jLb fun A=>FQ.f4 UL 0 hmin S D;linarith only[k5,k6,k7,l0,k8,un,ut,uv,cm,hmin,gr,her,S,c0,K];linarith only[k9,k5,k6,k7,k8,un,ut,uv,cm,hmin,gr,her,hw,c0,D];linarith only[k9,k5,k6,k7,k8,un,ut,uv,cm,hmin,gr,her,hw,S,c0];linarith only[k9,k5,k6,k7,k8,un,ut,uv,cm,hmin,gr,her,hw,S,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.q.he.2
  have k6:=h.cz
  have k7:=h.q.hi
  have k8:=h.bi
  have k9:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,O⟩|⟨J,O,N,a9⟩|⟨J,O,N,a9⟩|⟨J,O,N⟩
   ·rcases nu with D|D;linarith only[k9,k5,k7,k8,h.so,k6,un,ut,uv,av,hmin,hg,hs,hL,J,O,D];linarith only[k9,k5,k7,k8,h.so,k6,un,ut,uv,hmin,hg,hk,hL,J,O,D]
   ·rcases nu with D|D;linarith only[k9,k5,k7,k8,h.so,k6,un,ut,uv,av,hmin,hg,hs,J,O,a9,D];linarith only[k9,k5,k7,k8,h.so,k6,un,ut,uv,hmin,hg,hk,J,O,a9,D]
   ·rcases nu with D|D;linarith only[k9,k5,k7,k8,h.so,k6,un,ut,uv,av,hmin,hg,hs,lmu,J,a9,D];linarith only[k9,k5,k7,k8,h.so,k6,un,ut,uv,hmin,hg,hk,lmu,J,a9,D]
   ·rcases h.vCases with D|⟨D,K,o,b1,c7,h7⟩
    ·obtain I|I:=step53 w 0;linarith only[k9,k7,h.q.hr,k8,k6,re,un,ut,hmin,hk,F,J,N,D,I];obtain W|W:=step53 k 0;obtain Q|Q:=step53 b 0;linarith only[k9,k5,h.q.hv.1,h.so,k6,un,ut,hmin,hs,F,J,N,I,W,Q];linarith only[k9,k5,k8,h.so,k6,re,un,ut,hmin,hk,F,J,N,D,Q];linarith only[k9,k5,k7,k8,k6,un,ut,hmin,hk,F,J,N,D,I,W]
    ·have vr:=hv D
     obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f2 UK 0 k5 vr I;obtain W|W:=step53 k 2;exact jLb fun A=>FQ.f6 Uz 1 k7 ie hk D b1 I W;linarith only[k9,k5,k7,k8,k6,h.pay.pole.1,hmin,hk,F,J,N,D,h7,I,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[k5,k7,k8,h.so,k6,un,ut,uv,av,cm,hmin,hs,hL,lmu,F,y,D];linarith only[k5,k7,k8,h.so,k6,un,ut,uv,cm,hmin,hs,rv,lmu,F,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.q.hi
  have k6:=h.cz
  have k7:=h.bi
  have k8:=h.q.he.2
  have k9:=h.q.hL
  have l0:=h.q.hc
  have l1:=h.pay.pole.1
  have l2:=h.so
  have l3:=h.q.ha
  have l4:=h.q.hv.2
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
  rcases h.bucket hg with F|⟨F,a0⟩|⟨F,a0⟩|⟨F,a0⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,O,N,a9⟩|⟨J,O,N⟩|⟨J,O,N⟩|⟨J,O⟩|⟨J,O,N,a9⟩|⟨J,O,N⟩|⟨J,O,N,_⟩|⟨J,O⟩
   ·exact jLb fun A=>FQ.f9 UE 0 h.q.hv.1 l4 l3 h.b0 l2 hmin hg hw high.eq J
   ·exact jLb fun A=>FQ.f9 UE 1 h.q.hv.1 l4 l3 h.b0 l2 hmin hg hw high.eq J
   ·linarith only[l0,k8,h.q.hv.1,l4,l2,k6,un,ut,hmin,hg,la,hw,high.eq,J,O,N]
   ·obtain D|D:=ubV hgre (by decide) (-46);obtain I|I:=h.byH74 8;linarith only[l0,k9,k8,k5,k7,l2,k6,un,ut,uv,high.eq,F,J,O,D,I];linarith only[l0,k9,k8,k5,k7,l2,k6,un,ut,uv,av,hg,high.eq,J,O,I];linarith only[l0,k9,k8,k5,k7,k6,un,ut,av,hmin,hg,la,high.eq,J,O,D]
   ·linarith only[l0,k8,k5,k7,l2,k6,un,ut,uv,av,hmin,hg,high.eq,J,O,a9]
   ·linarith only[l0,k9,k8,k5,k7,l2,k6,un,ut,uv,av,hmin,hg,high.eq,J,N]
   ·rcases h.ubv high with ⟨D,K⟩|⟨D,K,o,b1⟩|⟨D,K,o,b1⟩|⟨D,K,o,b1,c7⟩|⟨D,K,o,b1,c7⟩;linarith only[l0,k8,k5,l4,k7,k6,uv,hmin,high.w2,high.w5,F,J,O,N,D];rcases h.vCases with I|⟨I,s,b7,b8,b6,a5⟩;linarith only[l0,k5,l3,k7,k6,l1,ut,hmin,lm,high.eq,F,J,O,N,o,I];linarith only[l0,k8,k5,k7,k6,l1,hmin,high.eq,high.w2,F,J,O,N,I,s,a5];rcases h.vCases with I|⟨I,s,b7,b8,b6,a5⟩;linarith only[l0,k8,k5,l3,k7,k6,l1,ut,hmin,lm,high.eq,F,J,O,N,I];exact jLb fun A=>FQ.f6 Uz 0 k8 k5 high.w2 o I s;linarith only[l0,k5,k7,k6,l1,ut,hmin,ie,lm,high.eq,F,J,O,N,K,o];linarith only[l0,k5,k7,k6,l1,ut,hmin,ie,lm,high.eq,F,J,O,N,K,o]
   ·rcases se F J with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨D,K⟩|⟨D,K,o,b1⟩|⟨D,K,o,b1⟩|⟨D,K,o,b1,c7⟩|⟨D,K,o,b1,c7⟩;linarith only[l0,k9,k8,k5,l4,k7,k6,uv,hmin,high.w2,high.w5,F,J,y7,D];rcases h.vCases with I|⟨I,s,b7,b8,b6,a5⟩;linarith only[l0,k9,k5,l3,k7,k6,l1,ut,hmin,lm,high.eq,F,J,y7,o,I];linarith only[l0,k9,k8,k5,k7,k6,l1,hmin,high.eq,high.w2,F,J,y7,I,s,a5];rcases h.vCases with I|⟨I,s,b7,b8,b6,a5⟩;linarith only[l0,k9,k8,k5,l3,k7,k6,l1,ut,hmin,lm,high.eq,F,J,y7,I];exact jLb fun A=>FQ.f6 Uz 0 k8 k5 high.w2 o I s;linarith only[l0,k9,k5,k7,k6,l1,ut,hmin,ie,lm,high.eq,F,J,y7,K,o];linarith only[l0,k9,k5,k7,k6,l1,ut,hmin,ie,lm,high.eq,F,J,y7,K,o]
    ·linarith only[l0,k9,k8,k5,k7,k6,un,ut,uv,hmin,high.w2,high.w5,F,O,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 F with D|⟨D,K⟩|D;linarith only[k9,k8,k5,k7,l2,k6,un,ut,uv,av,hmin,high.eq,F,a0,y,D];linarith only[k8,k5,k7,l2,k6,un,ut,uv,av,hmin,high.eq,F,a0,y,D,K];rcases h.vCases with I|⟨I,s,b7,b8,b6,a5⟩;rcases h.ubv high with ⟨W,a3⟩|⟨W,a3,c1,d0⟩|⟨W,a3,c1,d0⟩|⟨W,a3,c1,d0,f5⟩|⟨W,a3,c1,d0,f5⟩;linarith only[k9,k8,k5,l3,k7,k6,av,hmin,lm,high.eq,F,a0,y,D,I,W];linarith only[k9,k5,l3,k7,k6,l1,ut,hmin,lm,high.eq,F,a0,y,D,I,c1];obtain Q|Q:=ubV hgre (by decide) 1;linarith only[k9,k8,k5,k7,k6,l1,ut,hmin,lm,high.eq,F,a0,y,D,I,Q];exact jLb fun A=>FQ.f7 UC 1 k8 l3 lm high.eq high.w2 a3 Q;linarith only[k9,k8,l4,k7,k6,l1,ut,hmin,lm,high.eq,F,a0,y,D,I,a3];linarith only[k9,k8,l4,k7,k6,l1,ut,hmin,lm,high.eq,F,a0,y,D,I,a3];rcases h.ubv high with ⟨W,a3⟩|⟨W,a3,c1,d0⟩|⟨W,a3,c1,d0⟩|⟨W,a3,c1,d0,f5⟩|⟨W,a3,c1,d0,f5⟩;exact jLb fun A=>FQ.f1 UF 0 b6 W;obtain Q|Q:=ubV hrp (by decide) (-43);obtain V|V:=h.byH74 8;exact jLb fun A=>FQ.f8 UD 0 k8 l4 high.eq high.w2 F I s Q V;obtain B|B:=ubV hkpe (by decide) 52;exact jLb fun A=>FQ.f9 UE 2 k5 ie high.eq high.w2 F D I s V B;obtain l|l:=h.byH74 9;linarith only[k9,k8,k5,k7,k6,l1,high.eq,high.w2,F,a0,y,I,s,a5,B,l];linarith only[k9,k8,k5,k7,k6,l1,high.eq,high.w2,F,a0,y,D,I,s,a5,l];linarith only[k9,k5,k7,k6,l1,hmin,ie,high.eq,F,a0,y,D,I,s,a5,Q];exact jLb fun A=>FQ.f6 Uz 2 k8 k5 high.w2 I s c1;exact jLb fun A=>FQ.f6 Uz 3 ie high.w2 I s a3;exact jLb fun A=>FQ.f6 Uz 3 ie high.w2 I s a3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 F with D|⟨D,K,o⟩|D;linarith only[k9,k8,k5,k7,l2,k6,un,ut,uv,av,cm,hmin,high.eq,F,y,D];linarith only[k8,k5,k7,l2,k6,un,ut,cm,hmin,la,high.eq,high.w2,F,y,D,K];linarith only[k9,k8,k5,k7,k6,un,ut,uv,cm,hmin,high.w2,high.w5,F,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[k9,k8,k5,k7,l2,k6,un,ut,uv,av,hmin,high.eq,high.w2,F,a0,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
