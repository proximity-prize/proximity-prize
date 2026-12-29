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
private abbrev YZ:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem YY:FQ.allOk 1 YZ=true:=by decide +kernel
private abbrev Y0:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QbV,XdK,Vb8],[1,1,1]⟩,⟨[Zh,Qtw,QGC],[2,1,1]⟩]
private theorem YV:FQ.allOk 2 Y0=true:=by decide +kernel
private abbrev Y9:List FQ.C:=[⟨[Qj,Qk,WaQ,Qdx,Zh,Qb2],[4,1,1,1,3,2]⟩]
private theorem Jh:FQ.allOk 5 Y9=true:=by decide +kernel
private abbrev Ja:List FQ.C:=[⟨[Qk,Xe,QwE,Qew,QlY,WaY,VcA],[3,2,4,1,1,3,6]⟩,⟨[Xo,Qw,QwE,QlY,Qgt,WP,XGu],[7,6,8,2,3,3,12]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Xo,Qk,Xe,Qw,QlY,ZQy,Xff],[5,3,3,3,1,(-4),6]⟩,⟨[Xo,Qk,Xe,QlY,ZQy,WaY,ZSw],[5,3,3,1,(-4),3,6]⟩]
private theorem YU:FQ.allOk 6 Ja=true:=by decide +kernel
private abbrev Jb:List FQ.C:=[⟨[Xo,Xe,Qhj,Qdm,W0y,Qax,Vd,ZSw],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem YX:FQ.allOk 7 Jb=true:=by decide +kernel
private abbrev Jc:List FQ.C:=[⟨[Qw,Xe,W0j,Wks,Wku,XGN,Qax,QRw,QCl],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[Qk,QvV,W0j,Wks,XdJ,Qdx,W1S,QD],[93,93,(-10),1,15,98,3,60]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQq],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQr],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Wbn,Qk9],[3,1,3,1,2,1,2]⟩]
private theorem YS:FQ.allOk 8 Jc=true:=by decide +kernel
private abbrev Jd:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,Q6i,Qmo,WEJ,W1D],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,QM,Qk,QcZ,Q6i,Qnk,Qmo,WEJ,WxG,XFA],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[Qj,Qk,Qb8,Wbo,XEs,Vat,.eq Qqq Xic,ZdY,Zwb,Zh],[32,8,8,4,(-4),(-8),(-1),4,20,24]⟩]
private theorem YW:FQ.allOk 9 Jd=true:=by decide +kernel
private abbrev Je:List FQ.C:=[⟨[Qj,Qk,QcZ,WkM,QZb,Zup,.eq QtR Xic,VbI,.le WlF Qi4,QH0,Zwb],[40,16,16,28,28,56,(-11),72,28,24,76]⟩]
private theorem Ji:FQ.allOk 10 Je=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCXe:MixRules62 .skip 32 ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.bi
  have d4:=h.q.hX
  have d5:=h.q.hv.1
  have d6:=h.pay.pole.1
  have d7:=h.q.hi
  have d8:=h.q.he.1
  have d9:=h.q.hr
  have e0:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨I,K,a4,c0⟩|⟨I,K⟩|⟨I,K⟩|⟨I,K⟩|⟨I,K⟩
  ·linarith only[d2,d7,d3,e0,d6,un,ue,ezr,erz,kwz,I,a4,c0]
  ·rcases h.noGPay with D|⟨D,U⟩|D
   ·rcases h.ucJ with ⟨F,l⟩|⟨F,l⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩;linarith only[d2,d4,d8,d5,d9,h.q.ha,d3,e0,ezr,erz,I,K,D,l];linarith only[d2,d4,d8,d5,h.so,h.limit,e0,ut,ez,I,K,D,F,l];linarith only[d2,d4,d8,d5,d9,d3,h.limit,ut,erz,I,K,D,F,V];linarith only[d2,d4,d5,d3,h.limit,d6,un,ez,ezr,erz,I,K,D,V];linarith only[d2,d4,d5,d9,d3,ut,ezr,erz,I,K,D,F,a1,V];linarith only[d2,d4,d5,d3,h.limit,d6,ut,ez,ezr,erz,I,K,D,V];linarith only[d2,d4,d5,d3,h.limit,d6,ut,ez,ezr,erz,I,K,D,V]
   ·linarith only[d2,d4,d8,d5,d9,h.q.ha,d3,e0,h.pay.floor,ezr,erz,I,K,U]
   ·rcases h.ucJ with ⟨F,l⟩|⟨F,l⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩|⟨F,l,a1,V⟩
    ·linarith only[d2,d4,d8,d5,h.q.ha,d3,av,ez,ezr,erz,I,K,D,l]
    ·linarith only[d2,d4,d7,d3,h.limit,d6,un,uv,ez,ezr,I,K,D,l]
    ·linarith only[d2,d4,d8,d7,d5,d9,d3,h.limit,ut,erz,I,K,F,V]
    ·linarith only[d2,d4,d7,d3,h.limit,d6,un,ue,ez,ezr,erz,I,K,V]
    ·linarith only[d2,d4,d5,h.q.ha,d3,re,ut,ue,erz,I,K,F,a1,V]
    ·obtain N|N:=step53 p 62
     ·rcases h.vCases with S|⟨S,a8,a9,b8,b4,c4⟩
      ·obtain Q|Q:=step53 w 0;linarith only[d2,d4,d9,d3,re,ut,I,K,D,F,V,N,S,Q];obtain W|W:=step53 e 0;linarith only[d2,d4,h.q.hv.2,d3,h.limit,ut,I,K,F,V,N,S,Q,W];linarith only[d2,d4,d5,d3,ut,ez,erz,I,K,D,F,V,N,W]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv S
       exact jLb fun A=>FQ.f8 YS 0 d8 h.q.hv.2 I D V N S a8 vr
     ·obtain S|S:=step53 a 2;obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[d2,d4,d7,d9,d3,d6,un,ue,ay,ezr,erz,I,K,V,Q];linarith only[d2,d4,d3,d6,h.oddLimit,un,ue,ez,ezr,erz,I,K,V,S,Q];obtain Q|Q:=step53 e 0;linarith only[d2,d4,d3,h.limit,ut,erz,I,K,D,F,V,N,S,Q];obtain W|W:=step53 p 88;obtain B|B:=step53 w 0;exact jLb fun A=>FQ.f8 YS 1 d5 ez I D S Q W B;linarith only[d2,d4,d5,d3,ut,ez,erz,I,K,D,F,V,Q,B];linarith only[d2,d4,d7,d3,re,ut,ez,erz,I,K,F,Q,W]
    ·obtain N|N:=step53 k 8;linarith only[d2,d4,d5,d3,h.limit,d6,un,ez,ezr,erz,I,K,V,N];obtain S|S:=step53 p 87;obtain Q|Q:=step53 a 2;linarith only[d2,d4,d3,d6,re,un,ezr,I,K,D,V,N,S,Q];obtain W|W:=step53 r 1;linarith only[d2,d4,d3,d6,un,ez,ezr,I,K,D,N,S,Q,W];linarith only[d2,d4,h.q.he.2,d7,d3,ut,erz,I,K,D,F,V,N,W];obtain Q|Q:=step53 a 2;linarith only[d2,d4,d7,d3,d6,un,ue,ezr,I,K,D,V,N,Q];obtain W|W:=step53 p 88;obtain B|B:=step53 w 0;linarith only[d2,d4,d3,d6,un,ez,ezr,I,K,D,N,Q,W,B];linarith only[d2,d4,h.q.he.2,d7,d3,ut,erz,I,K,F,N,S,B];linarith only[d2,d4,h.q.he.2,d7,d3,h.limit,ut,ezr,erz,I,K,F,Q,W]
  ·rcases h.noGPay with D|⟨D,U⟩|D;linarith only[d2,d4,d8,d5,d3,e0,um,ut,ez,erz,az,I,K,D];linarith only[d2,d4,d8,d5,d9,h.q.ha,d3,h.pay.floor,ez,ezr,erz,I,K,U];linarith only[d2,d4,d8,d5,d3,d6,ut,av,ez,ezr,erz,I,K,D]
  ·linarith only[d2,d4,d8,d5,d3,h.pay.floor,um,rb,ez,ezr,erz,az,I,K]
  ·linarith only[d2,d4,h.q.he.2,d7,d3,e0,ut,uk,ez,kz,kwz,I,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.q.hi
  have d6:=h.pay.pos
  have d8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨I,K⟩|⟨I,K⟩|⟨I,K,a4⟩|⟨I,K,a4⟩|⟨I,K⟩;rcases hf with D|D;linarith only[h.q.hX,d2,d3,h.bi,h.so,d6,d8,un,uv,uk,cm,hg,K,D];linarith only[h.q.hX,d2,d3,h.q.hv.1,h.q.ha,h.b0,h.so,d6,d8,av,cm,hg,I,K,D];rcases h.far1 hg more I with D|D;rcases hf with F|F;linarith only[d2,d3,h.b0,h.so,d6,ut,uv,cm,hg,ie,I,K,D,F];linarith only[d2,d3,h.q.hv.1,h.q.ha,h.b0,h.so,d6,d8,av,cm,hg,I,K,D,F];linarith only[h.q.hX,d2,d3,h.b0,h.so,d6,ut,uv,cm,ie,gr,I,K,D];linarith only[h.q.hX,d2,d3,h.b0,h.so,d6,d8,un,uv,cm,gr,her,I,a4];linarith only[h.q.hX,d2,d3,h.q.hv.2,h.bi,h.pay.floor,ut,uv,av,cm,gr,her,hw,I,a4];linarith only[h.q.hX,d2,d3,h.bi,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,I,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.pay.pos
  have d4:=h.q.hi
  have d5:=h.pay.pole.1
  have d6:=h.q.hc
  have d9:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step hg
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,j⟩|⟨O,j,o,a3⟩|⟨O,j,o,a3⟩|⟨O,j,o⟩
   ·rcases nu with D|D;linarith only[d6,d2,d4,d9,h.q.ha,h.b0,h.so,d3,d5,av,hg,hs,hX,O,j,D];linarith only[d6,d2,d4,h.b0,h.so,d3,d5,un,uv,hg,hs,hX,O,j,D]
   ·rcases nu with D|D;linarith only[d6,d2,d4,d9,h.q.ha,h.b0,h.so,d3,d5,av,hg,hs,O,o,a3,D];linarith only[d6,d2,d4,h.b0,h.so,d3,d5,un,uv,hg,hs,O,o,a3,D]
   ·rcases nu with D|D;linarith only[d6,d2,d4,d9,h.q.ha,h.b0,h.so,d3,d5,av,hg,hs,O,o,a3,D];linarith only[d6,d2,d4,h.b0,h.so,d3,d5,un,uv,hg,hs,O,o,a3,D]
   ·rcases h.vCases with D|⟨D,U,s,a0,a5,b5⟩
    ·obtain F|F:=step53 w 0;linarith only[d6,d4,h.bi,d3,d5,un,uk,ue,hk,J,j,o,D,F];rcases h.uCases with N|⟨N,a6,b1,b6,b2⟩;obtain S|S:=step53 i 0;obtain Q|Q:=step53 k 0;exact jLb fun A=>FQ.f5 Jh 0 d9 h.b0 h.so F S Q;linarith only[d6,d2,d4,h.bi,d3,d5,hk,J,j,o,D,F,N,Q];linarith only[d6,d2,h.b0,h.so,d3,d5,re,hs,J,j,o,D,N,S];linarith only[d6,d2,d4,h.bi,d3,uk,ur,hk,J,j,o,D,N,a6]
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;exact jLb fun A=>FQ.f2 YV 0 d2 vr F;linarith only[d6,d2,d4,h.b0,h.so,d3,d5,hs,J,j,o,D,b5,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[d2,d4,d9,h.q.ha,h.b0,h.so,d3,d5,av,ue,cm,hs,xmu,J,y,D];linarith only[d2,d4,h.b0,h.so,d3,d5,ut,ue,cm,hs,rv,xmu,J,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.q.hX
  have d4:=h.q.hi
  have d5:=h.b0
  have d6:=h.q.hc
  have d7:=h.q.hv.1
  have d8:=h.so
  have d9:=h.pay.pos
  have e0:=h.bi
  have e1:=h.pay.pole.1
  have e2:=h.q.hv.2
  have e3:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,a2⟩|⟨J,a2⟩|⟨J,a2⟩
  ·have extra:=mainY J
   simp only[Main,ubq,skipSpec] at extra
   specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,j,o,a3⟩|⟨O,j,o⟩|⟨O,j,o⟩|⟨O,j⟩|⟨O,j,o,a3⟩|⟨O,j,o⟩|⟨O,j,o,_⟩|⟨O,j⟩
   ·exact jLb fun A=>FQ.f8 YS 2 d7 e2 e3 d5 d8 hg hw high.eq O
   ·exact jLb fun A=>FQ.f8 YS 3 d7 e2 e3 d5 d8 hg hw high.eq O
   ·linarith only[d6,d3,d2,d7,d5,d8,d9,ut,av,hg,la,hw,high.eq,O,o]
   ·rcases h.uCases with D|⟨D,U,s,a0,a5⟩;linarith only[d6,d3,d2,d4,d7,e3,d5,d9,e1,hg,la,high.eq,O,j,D];linarith only[d6,d3,d2,d4,d7,d5,d8,d9,um,hg,high.eq,O,j,U,s]
   ·rcases h.uCases with D|⟨D,U,s,a0,a5⟩;obtain F|F:=h.byR74 12;linarith only[d6,d2,d7,e3,d5,d8,d9,e1,hg,high.eq,O,o,a3,D,F];linarith only[d6,d2,d4,d5,d8,d9,e1,un,uv,J,O,o,a3,F];linarith only[d6,d2,d4,d7,d5,d8,d9,um,hg,high.eq,O,o,a3,U,s]
   ·rcases h.uCases with D|⟨D,U,s,a0,a5⟩;obtain F|F:=step53 r 22;obtain N|N:=h.byR74 10;exact jLb fun A=>FQ.f9 YW 0 d2 d7 e2 e3 d5 d8 hg high.eq O N;exact jLb fun A=>FQ.f9 YW 1 d7 e3 d5 d8 hg ie high.eq O F N;rcases h.vCases with N|⟨N,a6,b1,b6,b2,b7⟩;linarith only[d6,d2,d4,d5,d8,d9,e1,J,O,j,o,D,F,N];linarith only[d6,d2,d4,d5,d8,d9,e1,hg,high.eq,O,j,o,D,N,a6];linarith only[d6,d2,d4,d7,d5,d8,d9,um,hg,high.eq,O,j,o,U,s]
   ·clear * - O extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se J O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,U⟩|⟨D,U,s,a0⟩|⟨D,U,s,a0⟩|⟨D,U,s,a0,a5⟩|⟨D,U,s,a0,a5⟩;rcases h.vCases with F|⟨F,l,a1,V,b3,b9⟩;obtain N|N:=h.byT74 6;rcases h.uCases with S|⟨S,a8,a9,b8,b4⟩;linarith only[d6,d3,d2,e2,e0,lm,high.eq,high.w2,J,O,y7,U,F,N,S];obtain Q|Q:=step53 r 22;exact jLb fun A=>FQ.f6 YU 0 d7 e2 hg ie lm a9 Q;linarith only[d6,d3,d2,e2,e0,h.pay.floor,um,high.eq,high.w5,J,O,y7,U,F,Q];linarith only[d6,d3,d2,e2,e0,h.pay.floor,av,lm,high.eq,high.w2,J,O,y7,F,N];exact jLb fun A=>FQ.f1 YY 0 D b3;obtain F|F:=step53 p 213;linarith only[d6,d3,d2,d7,e0,ut,ie,high.eq,J,O,y7,D,U,a0,F];rcases h.vCases with N|⟨N,a6,b1,b6,b2,b7⟩;obtain S|S:=step53 b 0;linarith only[d6,d3,e3,ut,lm,high.eq,J,O,y7,D,s,a0,F,N,S];linarith only[d6,d3,d2,e3,e0,ut,lm,high.eq,J,O,y7,D,F,N,S];linarith only[d6,d3,d2,d4,e0,e1,high.eq,high.w2,J,O,y7,a0,N,a6,b7];rcases h.vCases with F|⟨F,l,a1,V,b3,b9⟩;obtain N|N:=step53 r 21;exact jLb fun A=>FQ.f6 YU 1 d2 e3 hg lm U F N;obtain S|S:=h.byR74 10;exact jLb fun A=>FQ.f2 YV 1 d2 N S;linarith only[d6,d3,d2,d4,e0,ut,lm,high.w5,J,O,y7,D,a0,F,S];exact jLb fun A=>FQ.f6 YU 2 d2 d4 high.w2 s F l;linarith only[d6,d3,d2,e0,ut,ie,lm,high.eq,J,O,y7,D,U,s,a0];linarith only[d6,d3,e2,e0,ut,ie,lm,high.eq,J,O,y7,D,U,s,a0]
    ·rcases h.ubv high with ⟨D,U⟩|⟨D,U,s,a0⟩|⟨D,U,s,a0⟩|⟨D,U,s,a0,a5⟩|⟨D,U,s,a0,a5⟩;linarith only[d6,d3,d2,e0,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,J,j,ge8,U];linarith only[d6,d3,d2,d7,e3,e0,ut,high.eq,high.w2,J,j,ge8,D,s,a0];linarith only[d6,d3,d2,d4,e0,e1,un,uv,high.eq,high.w2,high.w5,J,j,ge8,a0];linarith only[d6,d3,d2,e0,ut,ie,lm,high.eq,J,j,ge8,D,U,s,a0];linarith only[d6,d3,e2,e0,ut,ie,lm,high.eq,J,j,ge8,D,U,s,a0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with D|⟨D,U,s,a0,a5,b5⟩;rcases hb2 J with F|⟨F,l⟩|F;linarith only[d3,d2,d4,d7,d5,d8,d9,ut,av,la,high.eq,J,a2,y,F];linarith only[d3,d2,d4,d7,d5,d8,d9,ut,av,la,high.eq,J,a2,y,F];linarith only[d3,d2,d4,e3,e0,d9,ut,av,lm,high.eq,J,a2,y,D,F];rcases hb2 J with F|⟨F,l⟩|F;linarith only[d3,d2,d4,d5,d8,d9,e1,high.eq,J,a2,y,D,U,b5,F];linarith only[d3,d2,d4,d5,d8,d9,e1,high.eq,J,a2,y,D,U,b5,F];linarith only[d3,d2,d4,e0,e1,h.pay.floor,high.eq,high.w2,J,a2,y,D,U,b5,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 J with D|⟨D,U,s⟩|D;linarith only[d3,d2,d4,d7,d5,d8,d9,ut,av,la,high.eq,J,a2,y,D];rcases h.vCases with F|⟨F,l,a1,V,b3,b9⟩;rcases h.uCases with N|⟨N,a6,b1,b6,b2⟩;obtain S|S:=h.byR74 31;exact jLb fun A=>FQ.f6 YU 3 d2 d7 e2 e3 lm J S;obtain Q|Q:=ubS (ubj a) (by decide) 0;rcases h.ubv high with ⟨W,a7⟩|⟨W,a7,c1,c2⟩|⟨W,a7,c1,c2⟩|⟨W,a7,c1,c2,c7⟩|⟨W,a7,c1,c2,c7⟩;obtain B|B:=h.byT74 0;exact jLb fun A=>FQ.f2 YV 2 N W B;linarith only[d4,d5,d8,d9,ay,high.eq,J,a2,y,D,s,F,N,S,Q,B];obtain B|B:=step53 r 64;linarith only[d4,d7,e0,d9,e1,high.w2,J,a2,y,D,s,N,S,B];linarith only[d2,d4,e0,d9,e1,ay,high.eq,J,a2,y,D,s,F,N,Q,B];obtain B|B:=step53 k 64;exact jLb fun A=>FQ.f10 Ji 0 d7 d5 d8 ay high.eq J D S Q a7 B;linarith only[d2,d4,e0,d9,e1,J,a2,y,D,s,F,N,S,B];exact jLb fun A=>FQ.f8 YS 4 d7 ay ie lm high.eq Q a7;exact jLb fun A=>FQ.f8 YS 4 d7 ay ie lm high.eq Q a7;obtain W|W:=step53 k 64;obtain B|B:=step53 i 0;exact jLb fun A=>FQ.f9 YW 2 d7 d5 d8 ya high.eq J D Q W B;linarith only[d2,d5,d8,d9,e1,J,a2,y,D,s,F,N,S,B];linarith only[d2,d4,e0,d9,e1,ya,high.eq,J,a2,y,D,s,F,N,Q,W];obtain S|S:=h.byR74 32;exact jLb fun A=>FQ.f6 YU 4 d2 d7 e2 lm J b1 S;linarith only[d2,d4,d5,d8,d9,um,J,a2,y,D,s,F,a6,S];obtain N|N:=h.byR74 32;exact jLb fun A=>FQ.f7 YX 0 d2 e2 high.eq high.w2 J F l N;linarith only[d4,e0,e1,h.pay.floor,ie,high.eq,J,a2,y,D,s,F,l,b9,N];linarith only[d3,d2,e0,h.pay.floor,ut,uv,av,ie,lm,high.eq,high.w2,J,a2,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[d3,d2,d4,d5,d8,d9,ut,av,cm,lm,la,high.eq,high.w2,a2,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
