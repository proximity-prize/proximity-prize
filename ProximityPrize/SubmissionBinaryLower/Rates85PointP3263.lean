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
private def Yr:FQ.R:=.eq Qqq Qkb
private def Ys:FQ.R:=.le WQh Q5
private abbrev Jb:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem Jt:FQ.allOk 1 Jb=true:=by decide +kernel
private abbrev Jc:List FQ.C:=[⟨[Zh,Qtw,QGC],[2,1,1]⟩,⟨[QJI,QLo,Qmn],[1,1,1]⟩,⟨[QbV,Vi,Qgx],[1,1,1]⟩]
private theorem Y7:FQ.allOk 2 Jc=true:=by decide +kernel
private abbrev Jk:List FQ.C:=[⟨[ZdU,QyT,ZRa,Qkr,QmO,.le QI QFd],[12,1,6,(-6),2,10]⟩,⟨[Qj,Qk,WaQ,Qdx,Zh,Qb2],[4,1,1,1,3,2]⟩]
private theorem Y9:FQ.allOk 5 Jk=true:=by decide +kernel
private abbrev Jl:List FQ.C:=[⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Qk,QvV,QLb,.le QpY QD1,Xfj],[4,4,4,1,4]⟩,⟨[Qc3,Qw,QwE,QRv,.eq QJW WRr,Ys,.le Qhe W2S],[8,4,8,(-4),1,4,8]⟩,⟨[Xfk,QwE,.eq QJ (.sub Zfc QI),.eq QiB WRr,Ys,XFw,.le QI QCE],[4,8,(-4),1,4,4,8]⟩,⟨[Xo,Qk,Xe,Qw,QlY,ZQy,Xff],[5,3,3,3,1,(-4),6]⟩]
private theorem Y6:FQ.allOk 6 Jl=true:=by decide +kernel
private abbrev Jm:List FQ.C:=[⟨[Xo,Xe,Qhj,Qdm,W0y,Qax,Vd,ZSw],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem Ja:FQ.allOk 7 Jm=true:=by decide +kernel
private abbrev Jo:List FQ.C:=[⟨[Qk,QvV,Xd6,W0j,Wks,XdJ,Qdx,Xo,W1S],[273,153,60,(-10),1,15,218,60,3]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQq],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQr],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qw,Xe,W0j,Wks,Wku,XGN,Qax,QRw,QCl],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,QiQ,Yr,.le QW QnK],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qp,Qk,Qb8,Qud,Qf9,QiQ,Yr,WO2],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[Qd4,QEL,Qtp,QHO,.le WRr QpY,QhH,WP,.le QJ QkI],[14,4,12,8,3,6,6,12]⟩,⟨[Qa,QWQ,Qsj,QHO,Qgt,Qll,WP,Wbn,XFz],[8,6,3,6,1,3,4,6,9]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Wbn,Qk9],[3,1,3,1,2,1,2]⟩]
private theorem Y3:FQ.allOk 8 Jo=true:=by decide +kernel
private abbrev Jp:List FQ.C:=[⟨[Qj,Qk,Qb8,Wbo,XEs,Vat,.eq Qqq Xic,ZdY,Zwb,Zh],[32,8,8,4,(-4),(-8),(-1),4,20,24]⟩]
private theorem Y8:FQ.allOk 9 Jp=true:=by decide +kernel
private abbrev Jq:List FQ.C:=[⟨[Qj,Qk,QcZ,WkM,QZb,Zup,.eq QtR Xic,VbI,.le WlF Qi4,QH0,Zwb],[40,16,16,28,28,56,(-11),72,28,24,76]⟩]
private theorem Ju:FQ.allOk 10 Jq=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uC7W:Rules53 .p 32 ⟨19181473,17303765,-16250221,4554853,8873374,-13427627,-4021337,0,625702,50,244304,2232034,-3624190,701408,44617,101233,523679⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.hc
  have d4:=h.q.hL
  have d5:=h.cz
  have d6:=h.q.hX
  have d7:=h.bi
  have d8:=h.pay.pole.1
  have d9:=h.q.hi
  have e0:=h.q.hv.1
  have e1:=h.pay.pos
  have e2:=h.q.he.2
  have e3:=h.so
  have e4:=h.q.hr
  have e6:=h.q.he.1
  have e7:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨K,J,a1,b5⟩|⟨K,J,a1,b5,c2⟩|⟨K,J⟩|⟨K,J,a1⟩|⟨K,J⟩|⟨K,J,a1⟩|⟨K,J,a1⟩|⟨K,J⟩
  ·linarith only[d3,d9,e0,d7,e3,d5,e1,d8,un,ue,erz,K,J,a1,b5]
  ·linarith only[d3,d9,e0,d7,e3,e1,d8,un,ue,erz,K,J,a1,b5,c2]
  ·rcases h.noGPay with D|⟨D,B⟩|D
   ·rcases h.ucJ with ⟨F,o⟩|⟨F,o⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩;linarith only[d3,d4,d6,e6,e0,e4,d7,d5,e1,av,ezr,erz,K,J,D,o];linarith only[d3,d4,d6,e0,e7,e3,d5,h.limit,e1,ut,ez,K,J,D,F,o];linarith only[d3,d4,d6,e6,e0,e7,d7,d5,h.limit,e1,ut,erz,K,J,F,W];linarith only[d3,d4,d6,d7,d5,h.limit,d8,re,ut,ez,ezr,erz,K,J,D,W];linarith only[d3,d4,d6,e0,e4,d7,d5,d8,ut,ez,ezr,erz,K,J,s,W];linarith only[d3,d4,d6,d7,d5,h.limit,d8,re,ut,ez,ezr,erz,K,J,D,W];linarith only[d3,d4,d6,d7,d5,h.limit,d8,re,ut,ez,ezr,erz,K,J,D,W]
   ·linarith only[d3,d4,d6,e6,e0,e4,d7,d5,e1,h.pay.floor,av,ezr,erz,K,J,B]
   ·rcases h.ucJ with ⟨F,o⟩|⟨F,o⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩
    ·linarith only[d3,d4,d6,e6,e0,e7,e4,d7,d5,av,erz,az,K,J,D,o]
    ·linarith only[d3,d4,d6,d9,d7,d5,h.limit,d8,un,uv,ez,ezr,K,J,D,o]
    ·linarith only[d3,d4,d6,e6,e0,e7,d7,d5,h.limit,e1,ut,erz,K,J,F,W]
    ·linarith only[d3,d4,d6,e2,d9,e0,d7,d5,h.limit,d8,un,ezr,erz,K,J,W]
    ·linarith only[d3,d4,d6,e0,e4,d7,d5,re,ut,ez,erz,K,J,F,s,W]
    ·obtain I|I:=step53 p 62
     ·rcases h.vCases with S|⟨S,a6,a7,b1,c5,c8⟩
      ·obtain U|U:=step53 w 0;linarith only[d3,d4,d6,e4,d7,d5,re,ut,K,J,D,F,W,I,S,U];obtain V|V:=step53 e 0;linarith only[d3,d4,d6,e7,d7,d5,h.limit,ut,K,J,F,W,I,S,U,V];linarith only[d3,d4,d6,e0,d7,d5,ut,ez,erz,K,J,D,F,W,I,V]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv S
       exact jLb fun A=>FQ.f8 Y3 3 e6 e7 K D W I S a6 vr
     ·obtain S|S:=step53 a 2;obtain U|U:=ubS (ubj a) (by decide) 0;linarith only[d3,d4,d6,d9,e4,d7,d5,d8,un,ue,ay,ezr,erz,K,J,W,U];linarith only[d3,d4,d6,d9,d7,d5,d8,h.oddLimit,ut,ez,ezr,erz,K,J,W,S,U];obtain U|U:=step53 e 0;linarith only[d3,d4,d6,d7,d5,h.limit,ut,erz,K,J,D,F,W,I,S,U];obtain V|V:=step53 r 1;obtain j|j:=step53 p 88;exact jLb fun A=>FQ.f8 Y3 0 e0 ez erz K D S U V j;linarith only[d3,d4,d6,d9,e0,d7,d5,re,ut,erz,K,J,F,U,j];linarith only[d3,d4,d6,e0,d7,d5,ut,ez,erz,K,J,D,F,W,U,V]
    ·obtain I|I:=step53 k 8;linarith only[d3,d4,d6,e0,d7,d5,h.limit,re,ut,ez,erz,K,J,F,W,I];obtain S|S:=step53 p 87;obtain U|U:=step53 a 2;linarith only[d3,d4,d6,d7,d5,d8,re,un,ezr,K,J,D,W,I,S,U];obtain V|V:=step53 p 86;linarith only[d3,d4,d6,e2,d7,d5,ut,ez,erz,K,J,D,F,W,I,V];obtain j|j:=step53 r 1;linarith only[d3,d4,d6,d7,d5,d8,un,ez,ezr,K,J,D,I,S,U,j];linarith only[d3,d4,d6,e2,d9,d7,d5,ut,erz,K,J,F,I,V,j];obtain U|U:=step53 a 2;linarith only[d3,d4,d6,d9,d7,d5,d8,un,ue,ezr,K,J,D,W,I,U];obtain V|V:=step53 r 1;obtain j|j:=step53 p 88;linarith only[d3,d4,d6,d7,d5,d8,un,ez,ezr,K,J,D,I,U,V,j];linarith only[d3,d4,d6,e2,d9,d7,d5,d8,un,ezr,K,J,I,V,j];linarith only[d3,d4,d6,e2,d9,d7,d5,ut,erz,K,J,F,I,S,V]
  ·linarith only[d3,d4,d6,e0,e4,h.q.ha,d7,e1,d8,h.pay.floor,ezr,erz,az,K,J,a1]
  ·rcases h.noGPay with D|⟨D,B⟩|D;linarith only[d3,d4,d6,e6,e0,d7,d5,e1,um,ut,ez,erz,az,K,J,D];linarith only[d3,d4,d6,e0,e4,d7,d5,h.pay.floor,ez,ezr,erz,az,hz.hw,K,J,B];linarith only[d3,d4,d6,e0,e4,d7,d5,ut,ez,ezr,erz,az,hz.hw,K,J,D]
  ·linarith only[d3,d4,e2,d9,h.b0,e3,d5,e1,ut,uk,ez,kwz,K,J,a1]
  ·linarith only[d3,d4,d6,e2,d9,h.b0,e3,e1,ut,uk,ez,kwz,K,J,a1]
  ·obtain D|D:=h.byR74 7
   ·exact jLb fun A=>FQ.f6 Y6 1 e0 ez kwz K D
   ·obtain F|F:=ubV hb0 (by decide) (-3)
    ·linarith only[d3,d4,d6,e2,d9,d7,e3,d5,e1,d8,uk,ez,kwz,J,F]
    ·rcases h.uCases with I|⟨I,a5,a9,a8,b4⟩
     ·rcases h.ucJ with ⟨S,a6⟩|⟨S,a6⟩|⟨S,a6,a7,b1⟩|⟨S,a6,a7,b1⟩|⟨S,a6,a7,b1⟩|⟨S,a6,a7,b1⟩|⟨S,a6,a7,b1⟩
      ·obtain U|U:=h.byT74 0;exact jLb fun A=>FQ.f2 Y7 0 I S U;linarith only[d3,d4,d6,e2,d9,h.b0,e3,d5,e1,ez,J,D,F,I,U]
      ·obtain U|U:=ubS (ubj a) (by decide) 0
       ·rcases h.vCases with V|⟨V,b2,b7,b8,c1,c6⟩
        ·obtain j|j:=step53 r 16;linarith only[d3,d4,d6,d9,h.b0,e3,d5,e1,d8,J,D,F,I,V,j];linarith only[d3,d4,d6,e2,d9,d7,d5,e1,d8,ay,J,F,I,a6,U,V,j]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
         linarith only[d3,d4,d6,d9,d7,d5,e1,d8,kz,K,J,D,I,V,ve]
       ·obtain V|V:=step53 w 0
        ·rcases h.vCases with j|⟨j,c7,c9,d0,d1,d2⟩
         ·linarith only[d3,d4,d6,d9,d7,d5,e1,d8,kwz,J,D,F,I,V,j]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
          exact jLb fun A=>FQ.f2 Y7 1 ya U c7
        ·obtain j|j:=step53 k 0;linarith only[d3,d4,d6,e0,h.b0,e3,d5,e1,d8,ez,K,J,I,V,j];linarith only[d3,d4,d6,d9,d7,e3,d5,e1,d8,ez,K,J,I,V,j]
      ·linarith only[d3,d4,d6,e2,d9,h.b0,e3,d5,e1,d8,ez,K,J,I,a6,a7]
      ·linarith only[d3,d4,d6,e2,d9,h.b0,e3,d5,d8,ez,K,J,I,a6,a7,b1]
      ·linarith only[d3,d4,d6,e2,d9,h.b0,e3,d5,e1,d8,ez,K,J,I,a6,a7]
      ·linarith only[d3,d4,d6,e2,d9,h.b0,e3,d5,d8,ez,K,J,I,a6,a7,b1]
      ·linarith only[d3,d4,d6,e2,d9,e0,h.b0,e3,d5,d8,K,J,I,a6,a7,b1]
     ·rcases h.fix with S|⟨S,a6,a7⟩;exact jLb fun A=>FQ.f1 Jt 0 a5 S;linarith only[d3,d4,d6,e2,d9,d7,d5,e1,uk,K,J,D,I,a9,a6,a7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.hX
  have d4:=h.q.he.2
  have d6:=h.q.hi
  have d7:=h.pay.pos
  have d9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨K,J⟩|⟨K,J,a1⟩|⟨K,J,a1⟩|⟨K,J⟩;rcases hf with D|D;linarith only[h.q.hL,d3,d4,d6,h.q.hK,h.b0,h.so,h.cz,d7,d9,un,uv,cm,hg,J,D];linarith only[h.q.hL,d3,d4,d6,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,d7,d9,av,cm,hg,K,J,D];rcases hf with D|D;linarith only[h.q.hL,d3,d4,d6,h.b0,h.so,h.cz,d7,d9,ut,uv,cm,hg,J,a1,D];linarith only[h.q.hL,d3,d4,d6,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,d7,d9,av,cm,hg,J,a1,D];rcases hf with D|D;linarith only[d3,d4,d6,h.b0,h.so,h.cz,d7,d9,ut,uv,cm,hg,K,J,a1,D];rcases h.vCases with F|⟨F,o,s,W,b6,c4⟩;obtain I|I:=step53 k 16;linarith only[d3,d4,h.q.hv.1,h.q.ha,h.b0,h.cz,d7,ut,av,cm,ef,her,K,J,a1,D,I];linarith only[d3,d4,d6,h.q.ha,h.bi,h.cz,d7,ut,av,cm,her,K,J,a1,D,F,I];obtain I|I:=step53 r 33;exact jLb fun A=>FQ.f5 Y9 0 hg K D o W I;linarith only[d3,d4,d6,h.b0,h.so,h.cz,d7,d9,cm,K,J,a1,D,F,o,c4,I];linarith only[h.q.hL,d3,d4,d6,h.q.hv.2,h.bi,h.cz,d9,h.pay.floor,uv,av,cm,gr,her,hw,K,J]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.he.2
  have d4:=h.cz
  have d5:=h.pay.pos
  have d6:=h.q.hi
  have d7:=h.q.hc
  have e0:=h.pay.pole.1
  have e1:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,Q⟩|⟨O,Q,l,a4⟩|⟨O,Q,l,a4⟩|⟨O,Q,l⟩
   ·rcases nu with D|D;linarith only[d7,d3,d6,e1,h.q.ha,h.b0,h.so,d4,d5,e0,av,hg,hs,hL,hX,O,Q,D];linarith only[d7,d3,d6,h.b0,h.so,d4,d5,e0,ut,uv,hg,hs,hL,hX,O,Q,D]
   ·rcases nu with D|D;linarith only[d7,d3,d6,e1,h.q.ha,h.b0,h.so,d4,d5,e0,av,hg,hs,O,Q,l,a4,D];linarith only[d7,d3,d6,h.b0,h.so,d4,d5,e0,ut,uv,hg,hs,O,Q,l,a4,D]
   ·rcases nu with D|D;linarith only[d7,d3,d6,e1,h.q.ha,h.b0,h.so,d4,d5,e0,av,hg,hs,O,Q,l,a4,D];linarith only[d7,d3,d6,h.b0,h.so,d4,d5,e0,ut,uv,hg,hs,O,Q,l,a4,D]
   ·rcases h.vCases with D|⟨D,B,a0,a2,b3,c0⟩
    ·obtain F|F:=step53 w 0;linarith only[d7,d6,h.bi,d4,d5,re,ut,ur,ue,hk,N,O,Q,l,D,F];rcases h.uCases with I|⟨I,a5,a9,a8,b4⟩;obtain S|S:=step53 i 0;obtain U|U:=step53 k 0;exact jLb fun A=>FQ.f5 Y9 1 e1 h.b0 h.so F S U;linarith only[d7,d3,d6,h.bi,d4,d5,e0,hk,N,O,Q,l,D,F,I,U];linarith only[d7,d3,h.b0,h.so,d4,d5,e0,re,hs,N,O,Q,l,D,I,S];linarith only[d7,d3,d6,h.bi,d4,d5,uk,ur,hk,N,O,Q,l,D,I,a5]
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;exact jLb fun A=>FQ.f2 Y7 2 d3 vr F;linarith only[d7,d3,d6,h.b0,h.so,d4,d5,e0,hs,N,O,Q,l,D,c0,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[d3,d6,e1,h.q.ha,h.b0,h.so,d4,d5,e0,av,cm,hs,hX,lmu,xmu,N,y,D];linarith only[d3,d6,h.b0,h.so,d4,d5,e0,ut,ue,cm,hs,rv,lmu,xmu,N,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.cz
  have d4:=h.q.he.2
  have d5:=h.q.hX
  have d6:=h.q.hL
  have d7:=h.bi
  have d8:=h.pay.pos
  have d9:=h.q.hi
  have e0:=h.pay.pole.1
  have e1:=h.q.hv.1
  have e2:=h.b0
  have e3:=h.q.hc
  have e4:=h.so
  have e5:=h.q.hv.2
  have e6:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with N|⟨N,a3⟩|⟨N,a3⟩|⟨N,a3⟩
  ·specialize one N
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,Q,l,a4⟩|⟨O,Q,l⟩|⟨O,Q,l⟩|⟨O,Q⟩|⟨O,Q,l,a4⟩|⟨O,Q,l⟩|⟨O,Q,l,_⟩|⟨O,Q⟩
   ·exact jLb fun A=>FQ.f8 Y3 1 e1 e5 e6 e2 e4 hg hw high.eq O
   ·exact jLb fun A=>FQ.f8 Y3 2 e1 e5 e6 e2 e4 hg hw high.eq O
   ·rcases h.uCases with D|⟨D,B,a0,a2,b3⟩;obtain F|F:=step53 r 31;exact jLb fun A=>FQ.f8 Y3 4 e1 e5 e6 e2 e4 hg high.eq O F;linarith only[e3,d5,d4,e1,e2,e4,d3,d8,e0,hw,N,O,Q,l,D,F];exact jLb fun A=>FQ.f8 Y3 5 e1 e5 e2 e4 hg hw high.eq O a0
   ·linarith only[e3,d6,d5,d4,d9,e1,e2,d3,d8,e0,ut,av,hg,la,high.eq,O,Q]
   ·obtain D|D:=h.byR74 12;linarith only[e3,d4,e1,e2,e4,d3,d8,e0,un,av,hg,high.eq,O,Q,l,a4,D];linarith only[e3,d4,d9,e2,e4,d3,d8,e0,un,av,hg,high.eq,O,Q,l,a4,D]
   ·obtain D|D:=step53 r 22;linarith only[e3,d6,d4,e1,e2,d3,d8,e0,ut,av,hg,la,high.eq,O,Q,l,D];rcases h.uCases with F|⟨F,o,s,W,b6⟩;linarith only[e3,d6,d4,d9,e2,e4,d3,d8,e0,hg,la,high.eq,O,Q,l,D,F];linarith only[e3,d6,d4,d9,e1,e2,e4,d3,d8,um,hg,high.eq,O,Q,l,o,s]
   ·linarith only[e3,d5,d4,d7,d3,d8,e0,h.pay.floor,ut,av,lm,high.eq,high.w2,N,O,Q,l]
   ·rcases se N O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,B⟩|⟨D,B,a0,a2⟩|⟨D,B,a0,a2⟩|⟨D,B,a0,a2,b3⟩|⟨D,B,a0,a2,b3⟩;linarith only[e3,d6,d5,d4,e5,d7,d3,h.pay.floor,uv,av,lm,high.eq,high.w2,N,O,Q,B];obtain F|F:=step53 p 213;linarith only[e3,d6,d5,e1,e5,d7,d3,ut,high.eq,N,O,Q,D,B,a0,a2,F];rcases h.vCases with I|⟨I,a5,a9,a8,b4,b9⟩;obtain S|S:=step53 b 0;linarith only[e3,d6,d5,e6,d3,ut,lm,high.eq,N,O,Q,D,a0,a2,F,I,S];linarith only[e3,d6,d5,d4,e6,d7,d3,ut,lm,high.eq,N,O,Q,D,F,I,S];linarith only[e3,d6,d5,d4,d9,d7,d3,e0,high.eq,high.w2,N,O,Q,a2,I,a5,b9];rcases h.vCases with F|⟨F,o,s,W,b6,c4⟩;obtain I|I:=step53 k 34;exact jLb fun A=>FQ.f8 Y3 6 d4 lm high.eq N O B F I;obtain S|S:=step53 p 209;obtain U|U:=step53 a 3;linarith only[e3,d6,d5,d4,d7,d3,ut,high.eq,N,Q,eq7,D,a2,F,I,S,U];linarith only[e3,d6,d5,d4,d7,d3,ut,high.eq,high.w5,N,O,Q,D,a2,F,I,U];obtain U|U:=step53 a 2;obtain V|V:=ubS (ubj a) (by decide) 0;obtain j|j:=h.byR74 10;exact jLb fun A=>FQ.f6 Y6 2 d4 e6 hg high.eq eq7 I j;exact jLb fun A=>FQ.f8 Y3 7 d9 ay high.eq N B a0 F V j;obtain j|j:=step53 r 22;exact jLb fun A=>FQ.f6 Y6 3 ya hg high.eq eq7 I V j;linarith only[e3,d6,d5,d4,d9,d7,d3,ut,high.eq,N,O,Q,D,a2,F,U,j];linarith only[e3,d6,d5,d4,d9,d7,d3,ut,lm,N,Q,eq7,D,F,I,S,U];exact jLb fun A=>FQ.f6 Y6 0 d4 d9 high.w2 a0 F o;linarith only[e3,d6,d5,d4,d7,d3,ut,ie,lm,high.eq,N,O,Q,D,B,a0,a2];linarith only[e3,d6,d5,e5,d7,d3,ut,ie,lm,high.eq,N,O,Q,D,B,a0,a2]
    ·linarith only[e3,d6,d5,d4,e5,d7,d3,e0,h.pay.floor,ut,av,lm,high.eq,high.w2,N,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with D|⟨D,B,a0,a2,b3,c0⟩;rcases hb2 N with F|⟨F,o⟩|F;linarith only[d6,d5,d4,d9,e1,e2,d3,d8,e0,ut,av,la,high.eq,N,a3,y,F];linarith only[d5,d4,d9,e1,e2,d3,d8,e0,ut,av,la,high.eq,N,a3,y,F,o];rcases h.ubv high with ⟨I,a5⟩|⟨I,a5,a9,a8⟩|⟨I,a5,a9,a8⟩|⟨I,a5,a9,a8,b4⟩|⟨I,a5,a9,a8,b4⟩;linarith only[d6,d5,d4,d9,e6,d7,d3,d8,av,lm,high.eq,N,a3,y,D,F,a5];linarith only[d6,d5,d4,e1,e5,d7,d3,ut,high.eq,high.w2,N,a3,y,F,I,a9,a8];linarith only[d6,d5,d4,d7,d3,d8,ut,lm,high.eq,N,a3,y,D,F,I,a5,a8];linarith only[d6,d5,e5,d7,d3,ut,ie,lm,high.eq,N,a3,y,D,F,I,a5,a8];linarith only[d6,d5,e5,d7,d3,ut,ie,lm,high.eq,N,a3,y,D,F,I,a5,a8];rcases hb2 N with F|⟨F,o⟩|F;linarith only[d6,d5,d4,d9,e2,e4,d3,d8,e0,high.eq,N,a3,y,D,B,c0,F];linarith only[d5,d4,d9,e2,e4,d3,d8,e0,high.eq,N,a3,y,D,B,c0,F,o];linarith only[d6,d5,d4,d9,d7,d3,e0,h.pay.floor,high.eq,high.w2,N,a3,y,D,B,c0,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 N with D|⟨D,B,a0⟩|D;linarith only[d6,d5,d4,d9,e1,e2,d3,d8,e0,ut,av,la,high.eq,N,a3,y,D];obtain F|F:=h.byR74 31;exact jLb fun A=>FQ.f6 Y6 4 d4 e1 e5 e6 lm N F;rcases h.vCases with I|⟨I,a5,a9,a8,b4,b9⟩;rcases h.uCases with S|⟨S,a6,a7,b1,c5⟩;obtain U|U:=ubS (ubj a) (by decide) 0;rcases h.ubv high with ⟨V,b2⟩|⟨V,b2,b7,b8⟩|⟨V,b2,b7,b8⟩|⟨V,b2,b7,b8,c1⟩|⟨V,b2,b7,b8,c1⟩;linarith only[d9,d7,e4,d3,d8,ay,high.eq,N,a3,y,D,B,a0,F,I,S,U,V];obtain j|j:=step53 r 64;linarith only[d9,e1,d7,d3,d8,e0,high.w2,N,a3,y,D,B,a0,F,S,j];linarith only[d4,d9,d7,d3,d8,e0,ay,high.eq,N,a3,y,D,B,a0,I,S,U,j];obtain j|j:=step53 k 64;exact jLb fun A=>FQ.f10 Ju 0 e1 e2 e4 ay high.eq N D F U b2 j;linarith only[d4,d9,d7,d3,d8,e0,N,a3,y,D,B,a0,F,I,S,j];exact jLb fun A=>FQ.f8 Y3 8 e1 ay ie lm high.eq U b2;exact jLb fun A=>FQ.f8 Y3 8 e1 ay ie lm high.eq U b2;obtain V|V:=step53 k 64;obtain j|j:=step53 i 0;exact jLb fun A=>FQ.f9 Y8 0 e1 e2 e4 ya high.eq N D U V j;linarith only[d4,e2,e4,d3,d8,e0,N,a3,y,D,B,a0,F,I,S,j];linarith only[d4,d9,d7,d3,d8,e0,ya,high.eq,N,a3,y,D,B,a0,I,S,U,V];linarith only[d4,d9,e1,e2,e4,d3,d8,um,high.eq,N,a3,y,D,B,a0,a6,a7];obtain S|S:=h.byR74 32;exact jLb fun A=>FQ.f7 Ja 0 d4 e5 high.eq high.w2 N I a5 S;linarith only[d9,d7,d3,e0,h.pay.floor,ie,high.eq,N,a3,y,D,B,a0,I,a5,b9,S];linarith only[d6,d5,d4,d7,d3,d8,e0,h.pay.floor,ut,av,lm,high.eq,high.w2,N,a3,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[d6,d5,d4,d9,e2,d3,d8,e0,ut,av,cm,lm,la,high.eq,high.w2,a3,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
