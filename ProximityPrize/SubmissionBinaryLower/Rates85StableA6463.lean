import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem ab {a b:ℤ} (u:a<b->False):b<=a:=Int.not_lt.mp u
section ProofsH16PassF267
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem K3S:Rules53 .f 16 ⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)<= -16\/0<=4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)<= -16:=by omega
   obtain D|D:=h.byR74 1
   ·linarith only[h.q.hv.1,ez,kwz,tf,D]
   ·obtain F|F:=ubV hb0 (by decide) (-2)
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uk,ez,kz,kwz,y0,F]
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·rcases h.ucJ with ⟨U,a3⟩|⟨U,a3⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,uk,y0,D,F,J,U];obtain B|B:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,y0,D,F,J,a3,B];obtain a6|a6:=step53 w 0;linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,kwz,y0,D,F,J,a6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,a6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,kwz,y0,D,J,a8,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,ai,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,Q⟩|⟨K,Q⟩;rcases more (by omega) with D|D;linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,cm,hg,K,Q,D];linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,K,Q,D];linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,gr,ai,K,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V,o⟩|⟨I,N,V⟩
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,hL,I,N,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,hL,I,N,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,I,N,o,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,I,N,o,D]
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩
    ·rcases nu with F|F;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,I,N,o,F];obtain J|J:=h.byR74 3;linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,un,ut,hg,hk,I,N,o,D,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,O,N,o,D,J]
    ·have vr:=hv D
     rcases nu with F|F;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,hs,I,N,o,D,j,a7,F];obtain J|J:=h.byR74 3;linarith only[h.q.he.2,h.q.hv.2,hg,I,D,F,J];obtain U|U:=step53 w 4;linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,hk,O,N,o,D,a7,J,U];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,O,N,o,D,a7,U]
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩
    ·obtain F|F:=step53 w 0;linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hk,O,I,V,D,F];obtain J|J:=step53 k 0;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,O,I,V,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hk,O,I,V,D,F,J]
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;linarith only[h.q.he.2,vr,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,O,I,V,D,a7,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,ue,cm,hs,lmu,O,y,D]
   ·rcases h.bucket hg with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩
    ·linarith only[O,F]
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·rcases uca nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,lmu,O,y,D,S,J,U];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ue,hk,O,y,S,J,U,a3]
     ·have vr:=hv J
      rcases uca nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu,O,y,D,S,J,a8,U];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,O,y,S,J,a8,vr,U,a3]
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·rcases uca nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,lmu,y,D,F,S,J,U];obtain B|B:=step53 w 0;linarith only[h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hk,y,F,S,J,U,a3,B];obtain a6|a6:=step53 k 0;linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,y,F,S,U,a3,B,a6];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hk,y,F,S,J,U,a3,B,a6]
     ·have vr:=hv J
      rcases uca nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu,y,D,F,S,J,a8,U];obtain B|B:=h.byR74 0;linarith only[h.q.he.2,vr,B];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,y,F,S,J,a8,U,a3,B]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu,y,D,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V⟩|⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V,_⟩|⟨I,N⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,I]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,I]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,la,hw,high.eq,I,N,V]
   ·obtain D|D:=step53 r 14;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,hg,la,high.eq,I,N,D];rcases h.vCases with F|⟨F,S,l,a1,b4,b7⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,O,I,N,D,F];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,high.eq,I,N,F,S,b7]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,I,N,o]
   ·obtain D|D:=step53 r 11;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,un,ut,av,hg,la,high.eq,I,V,D];rcases h.vCases with F|⟨F,S,l,a1,b4,b7⟩;obtain J|J:=h.byR74 5;linarith only[h.q.he.2,D,J];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,O,I,V,F,J];obtain J|J:=step53 r 12;linarith only[hg,high.eq,I,S,a1,J];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,O,I,V,F,S,b7,J]
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩;rcases h.ubv high with ⟨F,S⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1,b4⟩|⟨F,S,l,a1,b4⟩;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,O,I,N,V,D,F];obtain J|J:=step53 k 13;linarith only[h.q.hc,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,O,I,N,V,D,l,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,I,N,V,D,J];obtain J|J:=step53 k 13;linarith only[h.q.he.2,lm,high.eq,O,I,D,S,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,I,N,V,D,J];linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,O,I,N,V,D,S];linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,O,I,N,V,D,S];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,O,I,N,V,D,j,a7]
   ·rcases se O I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,O,I,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,O,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,a4,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof
end ProofsH16PassF267
section ProofsStableA6463
namespace ProximityPrize.SubmissionBinaryLower
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 775119238 WN) (.mul 287542544 QI)) (.mul (-459250669) QJ)) (.mul 218250967 QH)) (.mul 159723995 WD)) (.mul (-377974362) QF)) (.mul (-69291427) WO)) (.mul 14229108 QcG)) (.mul 36960874 QS)) Zf6) (.mul 21716055 QP)) (.mul 11130582 QK)) (.mul 14631780 QT)) (.mul 3542137 Q0)) Qn
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 775119238 WN) (.mul 287542544 QI)) (.mul (-459250669) QJ)) (.mul 218250967 QH)) (.mul 159723995 WD)) (.mul (-377974362) QF)) (.mul (-69291427) WO)) (.mul 14229108 QcG)) (.mul 36960874 QS)) QgU) Zf6) (.mul (-141549677) Wk)) (.mul 21716055 QP)) (.mul 11130582 QK)) (.mul 14631780 QT)) (.mul 3542137 Q0)) Qn
private def YF:FQ.R:=.le (.add Qao QQ) QIp
private def Yv:FQ.R:=.le (.mul 4 (.sub (.sub XJd Q9) QW)) WI
private def Yo:FQ.R:=.le Qao QCF
private def Yh:FQ.R:=.eq Q9 (.sub (.add Qao QQ) QW)
private def Yl:FQ.R:=.ge (.mul 2 ZVZ) ZwV
private abbrev YW:List FQ.C:=[_c [QNf,QJl] [1,1]]
private theorem YU:FQ.YKv 1 YW=true:=by decide +kernel
private abbrev YX:List FQ.C:=[_c [QJI,QLo,Qmn] [1,1,1],_c [QbV,Vi,Qgx] [1,1,1]]
private theorem YT:FQ.YKv 2 YX=true:=by decide +kernel
private abbrev Y2:List FQ.C:=[_c [Xo,Qb,Qr,QZw,Qa3] [3,2,1,1,2]]
private theorem Ja:FQ.YKv 4 Y2=true:=by decide +kernel
private abbrev Y3:List FQ.C:=[_c [Qj,Qk,WaQ,Qdx,Qb2,Zh] [4,1,1,1,2,3]]
private theorem YV:FQ.YKv 5 Y3=true:=by decide +kernel
private abbrev Y4:List FQ.C:=[_c [Qk,QvV,QLb,.eq QpY QNB,Xfj] [4,4,4,1,4],_c [Xo,Qk,Xe,Qw,Qtx,QlY,Wbk] [5,3,3,3,4,1,6]]
private theorem YQ:FQ.YKv 6 Y4=true:=by decide +kernel
private abbrev Y6:List FQ.C:=[_c [Qj,Qp,Qo,Qk,Qb8,Qsn,Qf9,QiQ,Zc3] [14,6,1,2,2,2,5,(-1),1],_c [Qj,Qp,Qo,Qk,Qb8,Qsn,Qf9,QiQ,Zc4] [14,6,1,2,2,2,5,(-1),1],_c [Qd4,QEL,Qtp,QJn,WwC,WP,QhH,QJL] [14,4,12,8,(-3),6,6,12]]
private theorem YS:FQ.YKv 8 Y6=true:=by decide +kernel
private abbrev YZ:List FQ.C:=[_c [Yb,Qd,Qj,Qk,Qb,Qf,Ql,Qi,Qm,QE,Qz,Qu,Wr,Qv,QB,QR] [1,WLF,296699255,450,487576844,300,Xsa,418892384,XqC,XoD,90432868,287541494,(-218250367),Xmk,XoN,3542137],_c [Yb,Qd,Qj,Qk,Qb,Qf,Qi,Qm,QE,Qz,Qu,Wr,Qv,QB,XE,W4] [1,WLF,296699255,450,487576844,300,418892384,XqC,XoD,90432868,287541494,(-218250367),Xmk,XoN,Xsa,3542137],_c [Yb,Qd,Q7,Wv,Qj,Qw,Qb,Ql,Q6,Qi,Qm,Wm,QE,Qu,QZ,Xh] [4,Q32,Q41,Q5l,463336476,2400,WUs,Q5D,361727272,952107192,ZNM,600,Wd8,Wl8,(-218250967),Q3Z],_c [Yb,Qd,Q7,Wv,Qj,Qw,Qb,Q6,Qi,Qm,Wm,QE,Qu,QZ,XE,W4] [4,Q32,Q41,Q5l,463336476,2400,WUs,361727272,952107192,ZNM,600,Wd8,Wl8,(-218250967),Q5D,Q3Z],_c [Yb,Qd,Q7,Wv,Qa,Qj,Qw,Qb,Ql,Q6,Qi,Qm,QE,Qu,QeP,W4] [4,Q32,Q41,Q5l,600,463336476,2400,WUs,Q5D,361727872,952106592,ZNM,Wd8,Wl8,218250967,Q3Z],_c [Yb,Qd,Q7,Qa,Qb,Qf,Ql,Zk,WK,QX,QC,QcE,QbX,Qba,Xh,QdV,W8] [96,3548243904,1068535872,26311406616,41121700076,5685662548,2084741280,719684364,9254462172,1365994368,20625729668,646310004,(-81576391),1404650880,340045152,15659809084,17132036736],_c [Yb,Qd,Q7,Qa,Z1,Qb,Ql,Qe,Qm,QE,QbX,Qba,Xh,QdV,Qr,WfJ] [4,Q32,Q41,600,Wl8,WUs,Q5D,Zap,W7t,Wd8,69291427,Q5l,Q3Z,Zko,1837002676,1150167176],_c [Yb,Qd,Q7,Qa,Qb,Ql,Qe,Qm,QX,QC,QbX,Qba,Xh,Qfh,QdY,Qr,We1] [4,Q32,Q41,2662067624,WUs,Q5D,Zap,W7t,Wl8,Zko,(-505793361),Q5l,Q3Z,Wl8,1093253144,325105228,2662069424],_c [Yb,Qd,Q7,Qa,Qb,Ql,Qe,QE,WY,QbX,Qba,Xh,QdV,QY,QD,VU] [4,Q32,Q41,600,WUs,Q5D,ZNM,Wd8,Wl8,69291427,Q5l,Q3Z,361730272,(-463336476),475563136,1150167176],_c [Yb,Qd,Q7,Qa,Qb,Ql,Qe,Qm,WQ,QbX,Qba,Xh,QdV,Qby,XN,Qr] [4,Q32,Q41,1150167776,WUs,Q5D,Zap,W7t,2400,(-218250367),Q5l,Q3Z,Zko,Wd8,Wl8,1837002676],_c [Yb,Qd,Q7,Qj,Qb,Qf,Ql,Qe,Qm,QC,QbX,Qba,Xh,Qby,Qad,Qb2] [4,Q32,Q41,4999030020,619272964,1331033812,Q5D,Zap,W7t,Zko,Z0R,Q5l,Q3Z,Wd8,1692764084,1150167776],_c [Yb,Qd,Q7,Qk,Qb,Qf,Ql,Qe,Qm,QC,QbX,Qba,Xh,Qby,Qad,Qe0] [4,Q32,Q41,2499515010,4368545479,81276307,Q5D,Zap,W7t,Zko,Z0R,Q5l,Q3Z,Wd8,443006579,1349347234],_c [Yb,Qd,Q7,Qh,Qa,Qb,Qf,Ql,Qe,Qm,QX,QC,QbX,Qba,Xh,Qix,QjH] [12,Z8g,ZZo,3397696892,2401999692,4757667184,1093253144,Z4G,1428159888,713344704,Z1q,1137995452,1109157623,Z1L,Z7Y,4869135808,2519942552],_c [Yb,Qd,Q7,Wv,Qa,Qb,Qf,Zk,WK,QX,QC,QcE,QbX,XE,W4,QdV,W8] [96,3548243904,1068535872,1404650880,26311406616,41121700076,5685662548,719684364,9254462172,1365994368,20625729668,646310004,(-81576391),2084741280,340045152,15659809084,17132036736],_c [Yb,Qd,Q7,Wv,Qa,Z1,Qb,Qe,Qm,QE,QbX,XE,W4,QdV,Qr,WfJ] [4,Q32,Q41,Q5l,600,Wl8,WUs,Zap,W7t,Wd8,69291427,Q5D,Q3Z,Zko,1837002676,1150167176],_c [Yb,Qd,Q7,Wv,Qa,Qb,Qe,Qm,QX,QC,QbX,XE,W4,Qfh,QdY,Qr,We1] [4,Q32,Q41,Q5l,2662067624,WUs,Zap,W7t,Wl8,Zko,(-505793361),Q5D,Q3Z,Wl8,1093253144,325105228,2662069424],_c [Yb,Qd,Q7,Wv,Qa,Qb,Qe,QE,WY,QbX,XE,W4,QdV,QY,QD,VU] [4,Q32,Q41,Q5l,600,WUs,ZNM,Wd8,Wl8,69291427,Q5D,Q3Z,361730272,(-463336476),475563136,1150167176],_c [Yb,Qd,Q7,Wv,Qa,Qb,Qe,Qm,WQ,QbX,XE,W4,QdV,Qby,XN,Qr] [4,Q32,Q41,Q5l,1150167776,WUs,Zap,W7t,2400,(-218250367),Q5D,Q3Z,Zko,Wd8,Wl8,1837002676],_c [Yb,Qd,Q7,Wv,Qj,Qb,Qf,Qe,Qm,QC,QbX,XE,W4,Qby,Qad,Qb2] [4,Q32,Q41,Q5l,4999030020,619272964,1331033812,Zap,W7t,Zko,Z0R,Q5D,Q3Z,Wd8,1692764084,1150167776],_c [Yb,Qd,Q7,Wv,Qk,Qb,Qf,Qe,Qm,QC,QbX,XE,W4,Qby,Qad,Qe0] [4,Q32,Q41,Q5l,2499515010,4368545479,81276307,Zap,W7t,Zko,Z0R,Q5D,Q3Z,Wd8,443006579,1349347234],_c [Yb,Qd,Q7,Wv,Qh,Qa,Qb,Qf,Qe,Qm,QX,QC,QbX,XE,W4,Qix,QjH] [12,Z8g,ZZo,Z1L,3397696892,2401999692,4757667184,1093253144,1428159888,713344704,Z1q,1137995452,1109157623,Z4G,Z7Y,4869135808,2519942552],_c [Yb,Qd,Q7,Wv,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,QC,WQ,Qh2,Q56] [12,Z8g,ZZo,Z1L,3450503328,174859292,4700750752,Wl8,Z4G,2856319776,2141504592,Z1q,1085189016,Z3y,479171985,Z7Y]]
private theorem YK:FQ.YKv 16 YZ=true:=by decide +kernel
private abbrev Y0:List FQ.C:=[_c [Ya,Q7,Wv,Qh,Qp,Z1,Qb,Qf,Ql,Qi,Qm,Qt,QE,WFL,QdU,Q56,Qox] [1,Xmk,XoN,377974312,90432418,79668113,418285267,69291427,Xsa,329679191,XqC,91652543,XoD,WLF,214859187,3542137,Z0R],_c [Ya,Q7,Wv,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,WFL,QdU,V9,Q56,YF] [20,222611640,292635600,7559486240,1463264316,Z3y,426712032,7516176488,2662069424,434321100,4760532960,3569174320,284582160,739217480,2378944724,239779877,70842740,Z3y],_c [Ya,Q7,Wv,Qh,Qj,Qp,Qb,Qf,Ql,Qi,Qm,QE,WFL,QdU,Qfe,W4,Qox] [12,ZZo,Z1L,4535691744,174859292,1085189016,4700750752,Wl8,Z4G,2856319776,2141504592,Z1q,Z8g,3215655148,79668113,Z7Y,Z3y],_c [Ya,Q7,Wv,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,WFL,QdU,QBh,W4,YF] [20,222611640,292635600,7559486240,1463264316,Z3y,426712032,7516176488,2662069424,434321100,4760532960,3569174320,284582160,739217480,2378944724,239779877,70842740,Z3y],_c [Ya,Wv,Qh,Qa,Qb,Qf,Ql,Qi,Qm,Qt,QE,WFL,QoA,Qbs,Vh,Qv,W4] [12,Z1L,3555396988,1150171376,4700750752,Wl8,Z4G,3766649500,2141504592,910329724,Z1q,Z8g,1255065636,980294756,(ZzV),ZZo,Z7Y],_c [Ya,Q7,Wv,Qh,Qa,Qb,Ql,Qi,Qm,Qt,QE,WFL,XY,QoA,ZJ,QeD,W4] [4,Q41,Q5l,1455272308,980295356,1893681836,Q5D,2562609508,ZNM,1610502916,Wd8,Q32,56624940,418355212,923669816,189938497,Q3Z],_c [Ya,Qd,Qa,Qw,Qb,Ql,Q6,Qi,Qm,QE,Qy,Qh9,QnJ,Qm8,Wa0,Qr,XN] [1,WLF,287542544,650,487576694,Xsa,377974312,238026648,XqC,XoD,(-218250967),141549677,Xmk,XoN,3542137,459250669,Znv],_c [Ya,Qd,Qh,Qf,Ql,Q6,Qi,Qm,QE,Qy,Qh9,QnJ,Qm8,Wa0,Qr,WP,XM] [3,XPM,575082838,Znv,WYS,558840098,Zsq,WYg,WXm,(ZzV),424649031,WWp,WXq,WSu,XWU,ZYk,1462730532],_c [Ya,Qd,Qh,Qa,Ql,Qi,Qm,QE,Qy,Qh9,QnJ,Qm8,Wa0,Qr,Qad,WP,Qe0] [1,WLF,377974312,775119238,Xsa,238026648,XqC,XoD,Z0R,141549677,Xmk,XoN,3542137,459250669,90432568,487576694,377974962],_c [Ya,Qd,Qb,Ql,Q6,Qi,Qm,QE,Qq,Qy,Qh9,QnJ,Qm8,Wa0,Qr,Qa3,QnY] [1,WLF,775119888,Xsa,377974962,238026648,XqC,XoD,650,(-218250967),141549677,Xmk,XoN,3542137,459250019,287543194,Znv],_c [Ya,Qd,Qh,Qj,Qp,Qb,Qf,Ql,Qi,Qm,QE,Qy,Qh9,QnJ,Qm8,Wa0,Qyf] [1,WLF,377974312,387131673,90432418,298589213,188987481,Xsa,238026648,XqC,XoD,Z0R,141549677,Xmk,XoN,3542137,WtY],_c [Ya,Qd,Qh,Qa,Qb,Qf,Ql,Qe,QE,Qy,Qh9,QnJ,Qm8,Wa0,QY,QD,VZ] [3,XPM,575082838,287542844,ZYk,Znv,WYS,WYg,WXm,(ZzV),424649031,WWp,WXq,WSu,XWU,356672352,558840098],_c [Ya,Qd,Wv,Qh,Qj,Qf,Ql,Qi,Qm,QE,QdU,Qq,W5,XS,Yh,Vh,Qv,W4] [4,Q32,Q5l,1950303576,4090593708,408948744,Q5D,952106592,ZNM,Wd8,975159324,1209085344,770679016,1618034688,(-770679016),371562913,Q41,Q3Z],_c [Ya,Qd,Q7,Wv,Qh,Qj,Qk,Qb,Qf,Ql,Qi,Qm,QE,QdU,W5,Yh,Qeb,Qdr] [20,739217480,222611640,292635600,5324125848,1463264316,426712032,5280816096,426709032,434321100,4760532960,3569174320,284582160,1639727244,Z3y,(-2235360392),239779877,70842740],_c [Ya,Qd,Qh,Qj,Qk,Qb,Qf,Ql,Qi,Qm,QE,QdU,W5,Yh,Qf6,Qv,Qba,Wkj] [20,739217480,5324125848,1463264316,426712032,5280816096,426709032,434321100,4760532960,3569174320,284582160,1639727244,Z3y,(-2235360392),239779877,222611640,292635600,70842740],_c [Ya,Qd,Q7,Qh,Qj,Qk,Qb,Ql,Qi,Qm,QE,QdU,W5,Yh,Qcv,QB,Vz,ZSV] [4,Q32,Q41,1007930632,178863788,142236944,1084610488,Q5D,952106592,ZNM,Wd8,441734524,503966616,(-503966616),33732341,Q5l,Q3Z,142236344],_c [Ya,Qd,Q7,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,Qq,Qh9,Qcv,QB,Vz,XET] [4,Q32,Q41,1873626920,1548526692,1194356852,755949924,Q5D,952106592,ZNM,Wd8,361729672,566198708,Z0R,Q5l,Q3Z,1117680196],_c [Ya,Qd,Wv,Qh,Qp,Qb,Ql,Zk,QE,Yl,Yh,QA,Qh9,Ze,Qv,W4,Qr,W8] [12,Z8g,Z1L,3271689304,475561336,5850920328,Z4G,475563136,Z1q,1264002440,3316444184,134064544,3275474732,(-654752901),ZZo,Z7Y,4023625380,2141504592],_c [Ya,Qd,Wv,Qc,Qb,Ql,Qe,Qm,QE,Yl,Yh,Qh9,Ze,Qv,W4,Qr,QaD,QiA] [28,1034904472,409689840,4200,13652147432,608049540,3332373072,1664470976,398415024,1150174176,5750852680,10864399612,(-1527756769),311656296,99179836,10558684380,2300334352,4832437856],_c [Ya,Qd,Wv,Qh,Qa,Qc,Ql,Qe,Qm,QE,Yh,Qh9,Ze,Qv,W4,Qr,WP,QaA] [4,Q32,Q5l,1511897248,3100476952,180865136,Q5D,Zap,W7t,Wd8,(-180865136),204468436,114507711,Q41,Q3Z,1837002676,WUs,1331034712],_c [Ya,Qd,Wv,Qh,Qp,Qb,Ql,Qe,Qm,QX,Yl,Yh,Qh9,Ze,Qv,W4,Qr,Qh4] [12,Z8g,Z1L,1064622920,2682627720,5850920328,Z4G,1428159888,713344704,Z1q,2044379416,4877198136,3275474732,(-654752901),ZZo,Z7Y,2828380308,1426689408],_c [Ya,Qd,Wv,Qh,Qa,Qb,Ql,Qe,QE,Yh,QA,Qh9,Ze,Qv,W4,QY,Vn,QD] [12,Z8g,Z1L,4535691744,788441104,5850920328,Z4G,2141504592,Z1q,788439304,2662069424,3275474732,(-654752901),ZZo,Z7Y,(-5137269668),788439304,1426689408],_c [Ya,Qd,Q7,Wv,Qh,Qa,Qb,Ql,Qi,Qm,QE,QX,Yl,Yh,QA,Qh9,XU,W4] [24,887060976,267133968,351162720,7787066071,292564791,11701840656,521185320,5712639552,4283009184,48937401,292561191,1284317417,4145513442,2755504014,6550949464,1309505802,85011288],_c [Ya,Qd,Q7,Wv,Qh,Qa,Qb,Ql,Qi,Qm,QE,QX,Yl,Yh,QA,Qh9,W4,Qcw] [24,887060976,267133968,351162720,7787066071,292564791,11701840656,521185320,5712639552,4283009184,48937401,292561191,1284317417,4145513442,2755504014,6550949464,85011288,1309505802],_c [Ya,Q7,Wv,Qh,Qk,Qb,Qf,Ql,Qi,Qm,QE,Yl,W5,Yh,QA,WeN,Qkq,Xh] [24,267133968,351162720,6333619526,292564791,7048943430,292561191,521185320,5712639552,4283009184,341498592,411313549,2326450413,(-1092509766),136492410,(-1320142456),(-887060976),85011288],_c [Ya,Q7,Wv,Qh,Qk,Qb,Qf,Ql,Qi,Qm,QE,Yl,W5,Yh,QA,QPd,Yo,Xh] [24,267133968,351162720,6333619526,292564791,7048943430,292561191,521185320,5712639552,4283009184,341498592,411313549,2326450413,(-1092509766),136492410,(-1024455464),295686992,85011288],_c [Ya,Q7,Wv,Qh,Qk,Qb,Qf,Ql,Qi,Qm,QE,Yl,W5,Yh,QA,W1l,Qey,Xh] [24,267133968,351162720,6333619526,292564791,7048943430,292561191,521185320,5712639552,4283009184,341498592,411313549,2326450413,(-1092509766),136492410,433081480,887060976,85011288]]
private theorem YO:FQ.YKv 17 Y0=true:=by decide +kernel
private abbrev Y1:List FQ.C:=[_c [Ya,Qd,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qy,Qv,Qba,Qvi,Vz,Yv] [10,369608740,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,819863622,479559754,111305820,146317800,WtY,35421370,WtY],_c [Ya,Qd,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qq,Qy,Qv,Qba,Qvi,Vz,Qjc] [3,XPM,1405220190,43714823,ZYk,Znv,WYS,Zsq,WYg,WXm,693031165,271297254,(ZzV),WWp,WXq,WtY,WSu,WtY],_c [Ya,Qd,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qy,Qvj,Qbf,QB,Qdr,Yv] [10,369608740,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,819863622,479559754,WtY,111305820,146317800,35421370,WtY],_c [Ya,Qd,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qq,Qy,Qvj,Qbf,QB,Qdr,Qjc] [3,XPM,1405220190,43714823,ZYk,Znv,WYS,Zsq,WYg,WXm,693031165,271297254,(ZzV),WtY,WWp,WXq,WSu,WtY],_c [Ya,Qd,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qy,Qsu,Qbf,XH,Wxo,Yv] [10,369608740,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,819863622,479559754,WtY,111305820,146317800,35421370,WtY],_c [Ya,Qd,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qq,Qy,Qsu,Qbf,XH,Wxo,Qjc] [3,XPM,1405220190,43714823,ZYk,Znv,WYS,Zsq,WYg,WXm,693031165,271297254,(ZzV),WtY,WWp,WXq,WSu,WtY],_c [Ya,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,WFL,Qy,Qv,Qkj,Qyu,QUk,WpV,Yv] [10,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,369608740,479559754,49046311,62259509,146317800,1189472362,35421370,WtY],_c [Ya,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,WFL,Qq,Qy,Qkj,Qyu,QUk,WpV,Qjc,Vcv] [3,1405220190,43714823,ZYk,Znv,WYS,Zsq,WYg,WXm,XPM,271297254,(ZzV),WWp,WXq,80393223,WSu,WtY,180880141],_c [Ya,Qh,Qa,Qb,Qf,Ql,Q6,Qi,Qm,QE,Qy,Ww,Qyu,QUk,WpV,QCt,Quh,Qkq] [6,1377748107,575085688,2350375376,575084788,130296330,890097765,1428159888,1070752296,85374648,(-159336226),XWU,87790680,160786446,21252822,66783492,130296324,(-221765244)],_c [Ya,Qa,Qw,Qb,Ql,Q6,Qi,Qm,QE,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,Qr,XN] [3,862627632,1950,1462730082,WYS,1133922936,Zsq,WYg,WXm,(-654752901),WXq,WSu,WWp,65148162,(XN5),WLF,1377752007,862627182],_c [Ya,Qh,Qf,Ql,Q6,Qi,Qm,QE,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,Qr,WP,XM] [3,575082838,Znv,WYS,558840098,Zsq,WYg,WXm,(ZzV),WXq,WSu,WWp,65148162,(XN5),WLF,XWU,ZYk,1462730532],_c [Ya,Qh,Qa,Ql,Qi,Qm,QE,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,Qr,Qad,WP,Qe0] [3,1133922936,2325357714,WYS,Zsq,WYg,WXm,479171985,WXq,WSu,WWp,65148162,(XN5),WLF,1377752007,271297704,1462730082,1133924886],_c [Ya,Qb,Ql,Q6,Qi,Qm,QE,Qq,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,Qr,Qa3,QnY] [3,2325359664,WYS,1133924886,Zsq,WYg,WXm,1950,(-654752901),WXq,WSu,WWp,65148162,(XN5),WLF,1377750057,862629582,862627182],_c [Ya,Qh,Qj,Qp,Qb,Qf,Ql,Qi,Qm,QE,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,Qyf] [3,1133922936,1161395019,271297254,895767639,566962443,WYS,Zsq,WYg,WXm,479171985,WXq,WSu,WWp,65148162,(XN5),WLF,838260147],_c [Ya,Qh,Qa,Qb,Qf,Ql,Qe,QE,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,QY,QD,VZ] [3,575082838,287542844,ZYk,Znv,WYS,WYg,WXm,(ZzV),WXq,WSu,WWp,65148162,(XN5),WLF,XWU,356672352,558840098],_c [Ya,Qh,Qk,Qb,Qf,Ql,Q6,Qi,Qm,QE,WFL,Qy,Ww,Qyu,WpV,QCt,Quh,Qey] [6,1377748107,575085688,2925461064,575084788,130296330,890097765,1428159888,1070752296,85374648,60978798,(-159336226),XWU,87790680,21252822,66783492,130296324,160786446]]
private theorem YP:FQ.YKv 18 Y1=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem K3R:Rules53 .a 64 ⟨775119238,287542544,-459250669,218250967,159723995,-377974362,-69291427,14229108,36960874,50,0,150000500,-141549677,21716055,11130582,14631780,3542137⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.q.hc
  have c9:=h.bi
  have d0:=h.q.hL
  have d1:=h.pay.pole.1
  have d2:=h.q.hi
  have d3:=h.so
  have d4:=h.cz
  have d5:=h.q.hX
  have d6:=h.q.he.2
  have d7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨K,Q,W,a2⟩|⟨K,Q,W,a2,b1⟩|⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q,W⟩|⟨K,Q⟩
  ·exact x5s YK 0 c8 d7 h.b0 c9 d3 d4 un ut yn ezr erz K Q W a2
  ·exact x5s YK 1 c8 d7 h.b0 c9 d3 un ut yn ezr erz K Q W a2 b1
  ·exact x5s YK 2 c8 d0 d5 d7 h.q.hr c9 d4 re un ut ue yn erz K Q
  ·exact x5s YK 3 c8 d0 d5 d7 h.q.hr c9 re un ut ue yn erz K Q W
  ·exact x5s YK 4 c8 d0 d5 d2 d7 h.q.hr c9 d4 re un ut yn erz K Q
  ·obtain D|D:=h.byR74 7
   ·exact ab fun A=>FQ.f6 YQ 0 d7 ez kwz K D
   ·rcases h.ucJ with ⟨F,S⟩|⟨F,S⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩
    ·exact x5s YK 5 c8 d0 d2 c9 d3 d4 av uk ay ez az K Q W D F
    ·obtain J|J:=ubS (ubj a) (by decide) 0
     ·rcases h.vCases with U|⟨U,a3,a9,b2,c1,b5⟩
      ·obtain B|B:=step53 r 16;exact x5s YK 6 c8 d0 d2 h.q.hK c9 d4 d1 ut yn K Q W D U B;exact x5s YK 7 c8 d0 d2 c9 d4 d1 ut ay ez K Q W S J U B
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
       exact x5s YK 8 c8 d0 d2 c9 d4 d1 yn kz K Q W D U b5 ve
     ·obtain U|U:=step53 w 0
      ·rcases h.vCases with B|⟨B,c2,c5,c6,c7,c3⟩
       ·exact x5s YK 9 c8 d0 d2 c9 d4 d1 ut kwz K Q W D J U B
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv B
        exact ab fun A=>FQ.f2 YT 0 ya J c2
      ·obtain B|B:=step53 k 0;exact x5s YK 10 c8 d0 d7 c9 d3 d4 d1 ut ez K Q W J U B;exact x5s YK 11 c8 d0 h.b0 c9 d3 d4 d1 ut ez K Q W J U B
    ·exact x5s YK 12 c8 d0 d6 d2 c9 d3 d4 d1 ut ay ez K Q W S l
    ·exact x5s YK 12 c8 d0 d6 d2 c9 d3 d4 d1 ut ay ez K Q W S l
    ·exact x5s YK 12 c8 d0 d6 d2 c9 d3 d4 d1 ut ay ez K Q W S l
    ·exact x5s YK 12 c8 d0 d6 d2 c9 d3 d4 d1 ut ay ez K Q W S l
    ·exact x5s YK 12 c8 d0 d6 d2 c9 d3 d4 d1 ut ay ez K Q W S l
  ·obtain D|D:=h.byR74 7
   ·exact ab fun A=>FQ.f6 YQ 0 d7 ez kwz K D
   ·rcases h.ucJ with ⟨F,S⟩|⟨F,S⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩
    ·exact x5s YK 13 c8 d0 d5 d2 c9 d3 av uk ay ez az K Q W D F
    ·obtain J|J:=ubS (ubj a) (by decide) 0
     ·rcases h.vCases with U|⟨U,a3,a9,b2,c1,b5⟩
      ·obtain B|B:=step53 r 16;exact x5s YK 14 c8 d0 d5 d2 h.q.hK c9 d1 ut yn K Q W D U B;exact x5s YK 15 c8 d0 d5 d2 c9 d1 ut ay ez K Q W S J U B
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
       exact x5s YK 16 c8 d0 d5 d2 c9 d1 yn kz K Q W D U b5 ve
     ·obtain U|U:=step53 w 0
      ·rcases h.vCases with B|⟨B,c2,c5,c6,c7,c3⟩
       ·exact x5s YK 17 c8 d0 d5 d2 c9 d1 ut kwz K Q W D J U B
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv B
        exact ab fun A=>FQ.f2 YT 0 ya J c2
      ·obtain B|B:=step53 k 0;exact x5s YK 18 c8 d0 d5 d7 c9 d3 d1 ut ez K Q W J U B;exact x5s YK 19 c8 d0 d5 h.b0 c9 d3 d1 ut ez K Q W J U B
    ·exact x5s YK 20 c8 d0 d5 d6 d2 c9 d3 d1 ut ay ez K Q W S l
    ·exact x5s YK 20 c8 d0 d5 d6 d2 c9 d3 d1 ut ay ez K Q W S l
    ·exact x5s YK 20 c8 d0 d5 d6 d2 c9 d3 d1 ut ay ez K Q W S l
    ·exact x5s YK 20 c8 d0 d5 d6 d2 c9 d3 d1 ut ay ez K Q W S l
    ·exact x5s YK 20 c8 d0 d5 d6 d2 c9 d3 d1 ut ay ez K Q W S l
  ·exact x5s YK 21 c8 d0 d5 d6 d7 c9 d3 d4 un ut yn ez kwz K Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c9:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,ai,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q,W⟩|⟨K,Q⟩;rcases hf with D|D;exact x5r YO 0 h.q.hL h.q.hX c9 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv yn cm hg Q D;exact x5r YO 1 h.q.hL h.q.hX c9 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg K Q D;rcases hf with D|D;exact x5r YO 2 h.q.hL h.q.hX c9 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn cm hg K W D;exact x5r YO 3 h.q.hL h.q.hX c9 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg Q W D;exact x5r YO 4 h.q.hX c9 h.q.hi h.bi h.so h.cz un ut uv yn cm gr ai K Q W;exact x5r YO 5 h.q.hL h.q.hX c9 h.q.hi h.bi h.cz un ut uv yn cm ef gr hw K Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.cz
  have c9:=h.q.he.2
  have d0:=h.bi
  have d1:=h.so
  have d2:=h.q.hc
  have d3:=h.q.hv.1
  have d5:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V,o⟩|⟨I,N,V⟩
   ·rcases nu with D|D;exact x5t YP 0 d2 c9 d3 h.q.ha h.b0 d0 d1 c8 un ut yn hg hk hL hX I N D;exact x5t YP 1 d2 c9 d3 d0 d1 c8 un ut yn hg ie hk hL hX I N D
   ·rcases nu with D|D;exact x5t YP 2 d2 c9 d3 h.q.ha h.b0 d0 d1 c8 un ut yn hg hk I N V o D;exact x5t YP 3 d2 c9 d3 d0 d1 c8 un ut yn hg ie hk I N V o D
   ·rcases nu with D|D;exact x5t YP 4 d2 c9 d3 h.q.ha h.b0 d0 d1 c8 un ut yn hg hk I N V o D;exact x5t YP 5 d2 c9 d3 d0 d1 c8 un ut yn hg ie hk I N V o D
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩
    ·obtain F|F:=step53 w 0;exact x5r YO 6 d2 d5 h.q.hr d0 c8 re un ut yn hk O I N V D F;obtain J|J:=step53 b 0;obtain U|U:=step53 k 0;obtain B|B:=step53 i 0;exact ab fun A=>FQ.f5 YV 0 d3 h.b0 d1 F U B;exact x5r YO 7 d2 c9 d1 c8 re un ut yn hk O I N V D J B;exact x5r YO 8 d2 c9 d5 c8 un ut yn hk O I N V D F J U;obtain U|U:=step53 w 1;exact x5r YO 9 d2 d0 c8 re un ut yn ie hk O I N V D J U;exact x5r YO 10 d2 c9 d3 h.q.hv.2 d0 d1 c8 un ut yn hk O I N V U
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;exact ab fun A=>FQ.f2 YT 1 c9 vr F;exact x5r YO 11 d2 c9 d5 d0 d1 c8 h.pay.pole.1 yn hk O I N V D a7 F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·exact x5t YP 6 c9 d3 h.q.ha h.b0 d0 d1 c8 un ut yn cm hk hL lmu xmu O y D
   ·rcases uca nuq with F|⟨F,S⟩
    ·exact x5t YP 7 c9 d3 d0 d1 c8 un ut yn cm ie hk lmu xmu O y D F
    ·rcases h.bucket hg with J|⟨J,s⟩|⟨J,s⟩|⟨J,s⟩
     ·exact ab fun A=>FQ.f1 YU 0 O J
     ·exact x5t YP 8 c9 d5 d0 d1 c8 re un ut yn hk rv xmu O y F S s
     ·rcases h.vCases with U|⟨U,a3,a9,b2,c1,b5⟩
      ·obtain B|B:=step53 w 0;exact x5t YP 9 d5 h.q.hr d0 c8 re un ut yn hk xmu y F S J s U B;obtain a6|a6:=step53 b 0;obtain b8|b8:=step53 k 0;obtain c4|c4:=step53 i 0;exact ab fun A=>FQ.f5 YV 0 d3 h.b0 d1 B b8 c4;exact x5t YP 10 c9 d1 c8 re un ut yn hk xmu y F S J s U a6 c4;exact x5t YP 11 c9 d5 c8 un ut yn hk xmu y F S J s U B a6 b8;obtain b8|b8:=step53 w 1;exact x5t YP 12 d0 c8 re un ut yn ie hk xmu y F S J s U a6 b8;exact x5t YP 13 c9 d3 h.q.hv.2 d0 d1 c8 un ut yn hk xmu y F S J s b8
      ·have vr:=hv U
       obtain B|B:=h.byR74 0;exact ab fun A=>FQ.f2 YT 1 c9 vr B;exact x5t YP 14 c9 d5 d0 d1 c8 h.pay.pole.1 yn hk xmu y F S J s U b5 B
     ·exact x5t YP 15 c9 h.b0 d0 d1 c8 re un ut yn cm hk rv xmu y F S s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.q.he.2
  have c9:=h.cz
  have d0:=h.bi
  have d1:=h.q.hc
  have d2:=h.q.hX
  have d4:=h.q.hv.1
  have d6:=h.q.hL
  have d7:=h.q.hv.2
  have d9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V⟩|⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V,_⟩|⟨I,N⟩
   ·exact ab fun A=>FQ.f8 YS 0 d4 d7 h.q.ha h.b0 h.so hg hw high.eq I
   ·exact ab fun A=>FQ.f8 YS 1 d4 d7 h.q.ha h.b0 h.so hg hw high.eq I
   ·exact x5r YO 12 d1 d2 c8 d4 h.so c9 un ut yn hg ie la hw high.eq I N V
   ·exact x5r YO 13 d1 d6 d2 c8 d4 h.b0 d0 h.so c9 un ut yn hg la high.eq I N
   ·exact x5r YO 14 d1 c8 d4 h.b0 d0 h.so c9 un ut yn hg la high.eq I N V o
   ·obtain D|D:=step53 w 83;exact x5r YO 15 d1 d6 c8 d4 h.b0 d0 c9 un ut yn hg la high.eq I N V D;exact x5r YO 16 d1 d6 c8 d4 d0 h.so c9 un ut yn ie O I N V D
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩;rcases h.ubv high with ⟨F,S⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1,b4⟩|⟨F,S,l,a1,b4⟩;exact x5r YO 17 d1 d2 c8 d7 d0 c9 av yn lm high.eq high.w2 O I N V D F;obtain J|J:=h.byR74 20;exact ab fun A=>FQ.f6 YQ 1 c8 d4 d7 h.q.ha hg lm J;exact x5r YO 18 d1 d2 h.q.ha d0 c9 d9 ut yn lm high.eq O I N V D l J;obtain J|J:=step53 b 0;obtain U|U:=step53 k 53;exact ab fun A=>FQ.f8 YS 2 c8 lm high.eq O I D S U;exact x5r YO 19 d1 d2 c8 h.q.hi h.q.ha c9 d9 ut yn high.eq O I N V D J U;exact ab fun A=>FQ.f4 Ja 0 c8 d0 D S J;exact x5r YO 20 d1 d2 c8 d7 d0 c9 d9 ut ay lm high.eq O I N V D S;exact x5r YO 20 d1 d2 c8 d7 d0 c9 d9 ut ay lm high.eq O I N V D S;exact x5r YO 21 d1 d2 c8 h.q.hi d0 c9 d9 yn high.eq high.w2 O I N V D j a7
   ·rcases se O I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact x5r YO 22 d1 d6 d2 c8 h.q.hi d0 c9 un ut yn ay lm high.eq high.w2 O I N
    ·exact x5r YO 23 d1 d6 d2 c8 h.q.hi d0 c9 un ut yn ay lm high.eq high.w2 O N ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact x5r YO 24 d6 d2 c8 h.b0 d0 h.so c9 un ut yn lm la high.eq high.w2 O a4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact x5r YO 25 d6 d2 c8 h.b0 d0 h.so c9 un ut yn lm la high.eq high.w2 O a4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact x5r YO 26 d6 d2 c8 h.b0 d0 h.so c9 un ut yn lm la high.eq high.w2 O a4 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsStableA6463
