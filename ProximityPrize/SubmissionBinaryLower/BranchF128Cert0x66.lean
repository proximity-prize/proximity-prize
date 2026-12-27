import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
open ProximityPrize.SubmissionBinaryLower.JCells73
set_option linter.all false
set_option Elab.async false
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
section ProofsPrice73fix73F128r4x0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem fix73F128r4x0:Rules53 .f 128 ⟨60000003000,39260529316,-59999997000,13823468743,16176531657,-30000000000,-5116928808,0,5294391556,52317880915,0,60000000200,-12058671158,10,808671358,0,294132864⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,re,un,ut,ezr,erz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.oddLimit,un,ut,yn,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases splitGap53 h.q.hp (by decide) (15) with I|I
   ·linarith only[h.q.hv.1,ez,kwz,tf,I]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with F|F
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uk,ez,kz,kwz,y0,F]
    ·rcases h.neg hz with O|⟨O,s⟩
     ·rcases h.vCases with Q|⟨Q,a2,b2,b9,f0,c5⟩
      ·rcases h.zeros60 with ⟨W,a4⟩|⟨W,a4⟩|⟨W,a4,b6,c3⟩|⟨W,a4,b6,c3⟩|⟨W,a4,b6,c3⟩|⟨W,a4,b6,c3⟩|⟨W,a4,b6,c3⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,uk,y0,I,F,Q,W];rcases splitGap53 (remAeps73 a) (by decide) (0) with U|U;rcases step53 w (0) with V|V;linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,y0,I,F,Q,V];linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,ez,y0,I,a4,U,V];rcases step53 w (0) with V|V;linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,y0,I,F,Q,V];rcases step53 k (0) with l|l;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,tf,y0,V,l];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,tf,y0,Q,V,l];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,Q,a4,b6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,Q,a4,b6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,Q,a4,b6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,Q,a4,b6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,Q,a4,b6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,tf,y0,O,Q,b9,c5,ve]
     ·rcases h.vCases with Q|⟨Q,a2,b2,b9,f0,c5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,y0,I,F,O,s,Q]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       rcases splitGap53 h.q.hp (by decide) (16) with W|W;linarith only[tf,s,Q,ve,W];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,y0,F,O,Q,c5,W]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨a7,a1⟩|⟨a7,a1⟩;rcases hf with I|I;rcases more (by omega) with F|F;linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,a1,I,F];linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,a7,a1,F];rcases more (by omega) with F|F;linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,a7,a1,F];linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,a7,a1,F];linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,a7,a1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with J|J
  ·specialize eqn J
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨D,K⟩|⟨D,K,N,B⟩|⟨D,K,N,B⟩|⟨D,K,N⟩;rcases nu with I|I;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,hL,D,K,I];linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,hL,D,K,I];rcases nu with I|I;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,D,K,B,I];linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,D,K,B,I];rcases nu with I|I;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,D,K,B,I];rcases splitGap53 h.q.hp (by decide) (31) with F|F;linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,un,ut,hg,ie,hk,D,K,B,I,F];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,ie,hk,J,K,B,F];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,hk,rv,J,D,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with I|I;linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,ie,hs,rv,lmu,J,y,I];rcases nearDiv53 nuq with F|⟨F,j⟩;linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,hk,lmu,J,y,I,F];rcases h.bucket hg with O|⟨O,s⟩|⟨O,s⟩|⟨O,s⟩;linarith only[J,O];linarith only[h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,hk,rv,J,y,F,j,s];linarith only[h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,hk,rv,y,F,j,O,s];linarith only[h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,cm,ie,hk,rv,y,I,F,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩
  ·specialize one J
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨D,K,N,B⟩|⟨D,K,N⟩|⟨D,K,N⟩|⟨D,K⟩|⟨D,K,N,B⟩|⟨D,K,N⟩|⟨D,K,N,_⟩|⟨D,K⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,D]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,D]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,ie,hw,high.eq,D,K,N]
   ·rcases splitGap53 h.q.hp (by decide) (57) with I|I;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,la,high.eq,D,K,I];rcases h.highCash64 high with ⟨F,j⟩|F|⟨F,j,b3,b5⟩|⟨F,j,b3,b5⟩;linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,av,ie,high.eq,J,D,K,I,F];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,J,D,K,I,F];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,hg,ie,high.eq,D,K,j];linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,D,b3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,high.eq,D,K,B]
   ·rcases step53 r (89) with I|I;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,ie,high.eq,D,N,I];rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;rcases step53 a (0) with O|O;linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,J,D,N,I,F,O];rcases step53 k (83) with Q|Q;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,J,D,N,I,Q];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,J,D,N,F,O,Q];linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,ie,high.eq,D,N,F,j,b4]
   ·rcases h.mains60 high with ⟨I,S⟩|⟨I,S,o,a8⟩|⟨I,S,o,a8⟩|⟨I,S,o,a8,c0⟩|⟨I,S,o,a8,c0⟩;linarith only[h.q.hc,h.q.hi,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,J,D,K,N,I];rcases splitGap53 h.q.hp (by decide) (42) with F|F;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,lm,high.w2,D,K,N,F];rcases h.vCases with O|⟨O,s,f3,d2,g0,c6⟩;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,J,D,K,N,S,F,O];linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,J,D,K,N,F,O,s,c6];rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,J,D,K,N,S,F];linarith only[h.q.he.2,h.q.hi,high.w2,o,F,j];rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with O|O;linarith only[h.q.hv.1,ay,ie,lm,high.eq,S,O];rcases step53 k (106) with Q|Q;linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,J,D,K,N,F,O,Q];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,D,K,N,S,F,Q];linarith only[ie,high.w2,S,F,j];rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with O|O;linarith only[h.q.hv.1,ay,ie,lm,high.eq,S,O];rcases step53 k (106) with Q|Q;linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,J,D,K,N,F,O,Q];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,D,K,N,S,F,Q];linarith only[ie,high.w2,S,F,j]
   ·rcases se J D with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,J,D,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,J,K,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,lm,high.eq,J,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,lm,high.eq,J,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,lm,high.eq,J,a5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPrice73fix73F128r4x0

section ProofsBranchF128Cert0x66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private def Yd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add WqN (.mul 5618007 QH)) (.mul 6667555 WD)) QWZ) (.mul (-2095471) WO)) (.mul 2143674 QQ)) QdB) QiO) (.mul 332640 QS)) (.mul 119090 QP)) Qn
private def J0:FQ.R:=.le Q5 (.add QI QH)
private def J1:FQ.R:=.eq QJ Qn
private def J2:FQ.R:=.le (.sub (.add QI QH) QJ) Qi4
private def Yc:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add WqN (.mul 5618007 QH)) (.mul 6667555 WD)) QWZ) (.mul (-2095471) WO)) (.mul 2143674 QQ)) (.mul 16400447 QF)) QdB) (.mul (-4903215) Q0)) QiO) (.mul 332640 QS)) (.mul 119090 QP)) Qn
private def Yl:FQ.R:=.le (.sub QNx WGy) QP
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add WqN (.mul 5618007 QH)) (.mul 6667555 WD)) QWZ) (.mul (-2095471) WO)) (.mul 2143674 QQ)) (.mul 16400447 QF)) QdB) (.mul (-4903215) QT)) QiO) (.mul 332640 QS)) (.mul 119090 QP)) Qn
private def Yj:FQ.R:=.le (.mul (-15) QK) QP
private def Ym:FQ.R:=.le (.mul (-10) QK) QP
private def J3:FQ.R:=.le QK W2K
private def YI:FQ.R:=.le (.mul 2 Ze7) Qaq
private def YJ:FQ.R:=.le QK Zf8
private def YK:FQ.R:=.le W2H QK
private def Yt:FQ.R:=.le QK Xh9
private def YL:FQ.R:=.le ZUB QK
private def Yi:FQ.R:=.le (.mul 30 QK) QP
private def YM:FQ.R:=.le (.add ZxE QNz) QP
private def Yk:FQ.R:=.le (.add ZxE Q0i) QP
private def Yu:FQ.R:=.le (.mul (-13) QK) QP
private def Yv:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 67103848 WN) XiB) (.mul (-37845610) QJ)) (.mul 5713127 QH)) (.mul 24868432 WD)) (.mul (-10310571) QF)) (.mul (-11425853) WO)) (.mul (-6233022) XLX)) (.mul 1256697 QQ)) QdB) QiO) (.mul 791655 QS)) (.mul 69814 QP)) Qn
private def Yo:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 67103848 WN) XiB) (.mul (-37845610) QJ)) (.mul 5713127 QH)) (.mul 24868432 WD)) (.mul (-10310571) QF)) (.mul (-11425853) WO)) (.mul (-6233022) QXc)) (.mul 1256697 QQ)) QdB) QiO) (.mul 791655 QS)) (.mul 69814 QP)) Qn
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 67103848 WN) XiB) (.mul (-37845610) QJ)) (.mul 5713127 QH)) (.mul 24868432 WD)) (.mul (-10310571) QF)) (.mul (-11425853) WO)) (.mul (-6233022) QXc)) (.mul 1256697 QQ)) QgU) QdB) (.mul (-5260980) Wk)) QiO) (.mul 791655 QS)) (.mul 69814 QP)) Qn
private def Yp:FQ.R:=.le WyG QsX
private def Yq:FQ.R:=.le QAh WyG
private def Ye:FQ.R:=.le (.add ZxE Zgw) QP
private def Yw:FQ.R:=.le ZwA Zgr
private def YN:FQ.R:=.le ZV3 Zx8
private def YO:FQ.R:=.le Xik ZV3
private def Yx:FQ.R:=.le Wyl ZwA
private def YP:FQ.R:=.le ZV3 Zgc
private def Yy:FQ.R:=.le ZUM ZV3
private def YQ:FQ.R:=.le ZwA W25
private def YR:FQ.R:=.le Xg0 (.mul 4 QCE)
private def YS:FQ.R:=.eq QF QW
private def YT:FQ.R:=.le ZUM (.sub ZVY QJ)
private def Yz:FQ.R:=.le Ze4 W25
private def YU:FQ.R:=.le (.mul 4 WQe) XgY
private def YV:FQ.R:=.le WGD Q9
private def YW:FQ.R:=.le (.add WkZ XT) W25
private def Yr:FQ.R:=.le Xg0 Zgr
private def YX:FQ.R:=.eq QH QJ
private def YY:FQ.R:=.le ZUM XMu
private def YZ:FQ.R:=.le WyF ZUT
private def Y0:FQ.R:=.le QJ WQY
private def YA:FQ.R:=.le ZV3 ZUR
private def Y1:FQ.R:=.le Xg0 (.mul 4 QBt)
private def Y2:FQ.R:=.le (.mul 4 ZTk) Xg0
private def YB:FQ.R:=.le ZUN ZV3
private def YC:FQ.R:=.le ZV9 ZUT
private def Y3:FQ.R:=.le (.sub XMV Q3) ZUT
private def Y4:FQ.R:=.le XME ZUT
private def YD:FQ.R:=.le Xg0 (.mul 4 QFc)
private def Y5:FQ.R:=.le ZUN XMv
private def Y6:FQ.R:=.le (.mul 4 WQf) (.add (.sub QUU QW) Vp)
private def YE:FQ.R:=.le WRe ZwA
private def YF:FQ.R:=.le (.mul 2 (.add (.neg QBt) Q1)) ZV9
private def Y7:FQ.R:=.le Wyl Xg0
private def Y8:FQ.R:=.le ZwA (.mul 4 QIq)
private def Y9:FQ.R:=.le ZwA (.mul 4 Q6W)
private def Ja:FQ.R:=.le (.mul 4 Xgu) ZwA
private def Jb:FQ.R:=.le Q3 Q9
private def Jc:FQ.R:=.le XgZ Zgr
private def Jd:FQ.R:=.le Wyl (.add (.sub QUU QW) Vp)
private def Je:FQ.R:=.ge (.mul 2 XMe) (.add VdH QH)
private def Jf:FQ.R:=.le Xj3 XKA
private def Yf:FQ.R:=.ge (.mul 2 (.sub Qhn Vc)) (.add XiD QW)
private def Yg:FQ.R:=.eq QQ QF
private def Yh:FQ.R:=.eq QpY QPU
private def Jg:FQ.R:=.le WQW QF
private def Jh:FQ.R:=.le QJ (.k 133)
private def Ji:FQ.R:=.le Xg0 (.mul 4 (.k 29))
private def YG:FQ.R:=.le (.add (.sub Zzi QW) Qje) QsX
private def Jj:FQ.R:=.le (.mul 4 (.add (.k 29) Q1)) (.add (.sub QUU QW) Vp)
private def Ys:FQ.R:=.le (.add (.sub XMW Q9) Qe6) QsX
private def Jk:FQ.R:=.le Xj5 XKB
private def Jl:FQ.R:=.le (.add WGm Z9) (.mul 4 QPO)
private def Jm:FQ.R:=.le XME XKB
private def Jo:FQ.R:=.le (.mul 4 ZwI) Ze4
private def Jp:FQ.R:=.le QW Zf8
private def Jq:FQ.R:=.le W2H QF
private def Jr:FQ.R:=.le QJ W2k
private def Js:FQ.R:=.le ZwE QH
private def Jt:FQ.R:=.le ZUB QF
private def Ju:FQ.R:=.le (.add WGm Z9) (.mul 4 (.k 47))
private def Jv:FQ.R:=.le (.mul 4 Ze7) ZwA
private def Jw:FQ.R:=.le QK Xia
private def Jx:FQ.R:=.le Xj5 (.mul 2 (.neg QPO))
private def Jy:FQ.R:=.le (.add WGm Z9) (.mul 4 (.k 51))
private def Jz:FQ.R:=.le XME (.mul 2 (.neg QPO))
private def JA:FQ.R:=.le (.mul 4 XgA) Ze4
private def JB:FQ.R:=.le QW (.mul 16 Qsv)
private def JC:FQ.R:=.le XJ4 QK
private def JD:FQ.R:=.le Xgw Q9
private def JE:FQ.R:=.le (.sub Xka QI) (.mul 2 (.neg Q6X))
private def JF:FQ.R:=.le QH Wye
private def JG:FQ.R:=.le Xj5 (.mul 2 Wyx)
private def JH:FQ.R:=.le (.add WGm Z9) (.mul 4 (.k 61))
private def JI:FQ.R:=.le XME (.mul 2 Wyx)
private def JJ:FQ.R:=.le (.mul 4 XHW) Ze4
private def JK:FQ.R:=.le WGB QF
private def YH:FQ.R:=.le (.add (.sub Zhj QT) Qil) QsX
private def JL:FQ.R:=.le WGC QF
private def JM:FQ.R:=.le (.add WGm Z9) (.mul 4 (.k 67))
private def JN:FQ.R:=.le (.mul 4 (.add (.k 67) Q1)) ZwA
private def JO:FQ.R:=.le QK WQX
private def JP:FQ.R:=.le W2I QK
private def JQ:FQ.R:=.le (.mul 2 XgR) ZV9
private def JR:FQ.R:=.le (.mul 2 (.add (.neg Q6X) Q1)) ZV9
private def JS:FQ.R:=.le Xh8 QK
private def JT:FQ.R:=.le (.mul 2 (.add (.neg QPO) Q1)) ZV9
private def JU:FQ.R:=.le (.mul 2 (.add (.neg QFd) Q1)) ZV9
private def JV:FQ.R:=.le ZV3 QsX
private def JW:FQ.R:=.le QAh ZV3
private def JX:FQ.R:=.le XKv ZV9
private def JY:FQ.R:=.le (.add (.sub Zhj QT) Qil) (.mul 2 Z3)
private def JZ:FQ.R:=.le XKu (.add (.sub Zhj QT) Qil)
private abbrev Bj:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem Be:FQ.allOk 1 Bj=true:=by decide +kernel
private abbrev Bk:List FQ.C:=[⟨[QqH,Wxc,W0s],[1,1,1]⟩]
private theorem Bf:FQ.allOk 2 Bk=true:=by decide +kernel
private abbrev Bt:List FQ.C:=[⟨[J0,Qmn,J1,J2],[1,(-1),1,1]⟩,⟨[QbV,YX,YY,YZ,Y0],[2,1,1,3,1]⟩]
private theorem Bg:FQ.allOk 4 Bt=true:=by decide +kernel
private abbrev Bu:List FQ.C:=[⟨[Qk,Vmq,Vnk,VtG],[1,1,1,1]⟩]
private theorem BB:FQ.allOk 5 Bu=true:=by decide +kernel
private abbrev Bv:List FQ.C:=[⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[QbV,XEn,ZQB,Y5,Y6,VcH],[4,3,2,2,3,2]⟩,⟨[Qc3,WOn,VnJ,Vtq,Vo9],[16,1,4,4,6]⟩,⟨[QbV,XEn,ZQB,WEZ,VcI,Jd],[2,1,2,2,2,1]⟩,⟨[XEn,ZQB,YG,Jj,VcH],[1,2,2,3,2]⟩,⟨[XEn,ZQB,YG,JE,JF],[(-1),1,1,3,1]⟩,⟨[Qew,Qdm,Qk9,Qax,Vd],[1,1,1,(-5),1]⟩]
private theorem Bb:FQ.allOk 6 Bv=true:=by decide +kernel
private abbrev Bw:List FQ.C:=[⟨[Qj,WeQ,YS,WpB,YT,Yz,YU],[12,15,10,(-2),10,8,7]⟩,⟨[Qc3,QGF,WeQ,WpB,Yz,Vd,QnH,VnJ],[2,10,(-5),2,12,(-30),10,13]⟩,⟨[Qc3,QGF,WeQ,WpB,Y4,VuF,Vd,QnH],[10,2,(-6),1,10,3,(-6),2]⟩,⟨[Xo,Qi,Wfd,QGF,QkY,Qgt,WP,WFY],[7,6,8,8,2,3,3,12]⟩,⟨[Qc3,WeQ,WOn,Jm,Jo,Jp],[16,(-4),1,8,4,6]⟩,⟨[Qc3,WeQ,WOn,Jz,JA,JB],[16,(-4),1,8,4,6]⟩,⟨[Qc3,WeQ,WOn,JI,JJ,VuG],[16,(-4),1,8,4,6]⟩,⟨[Xo,Qi,QkY,Qhj,Qdm,Qgt,Vs0],[80,24,7,14,3,12,17]⟩]
private theorem Bc:FQ.allOk 7 Bw=true:=by decide +kernel
private abbrev Bx:List FQ.C:=[⟨[Qa,QPj,Jb,Van,Qgt,Vn7,WP,Jc,Qh],[16,6,6,(-3),2,6,8,9,12]⟩,⟨[Xo,Qo,Je,Van,Qdm,Vmg,Qgt,Jf,XGK],[80,24,7,(-3),3,17,12,51,17]⟩]
private theorem Bh:FQ.allOk 8 Bx=true:=by decide +kernel
private abbrev By:List FQ.C:=[⟨[Qj,Qp,QM,Qk,Qb8,Qmq,Zwe,Qf9,ZQA,X99],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,QM,Qk,Qb8,Qmq,Zwe,Qf9,ZQA,Xdl],[14,6,1,2,2,1,2,5,(-1),1]⟩,⟨[Qd4,Yf,WeT,Yg,Yh,QhH,WP,Jg,Jh],[14,4,12,8,(-3),6,6,10,12]⟩,⟨[QM,Yf,WeT,ZeL,Yg,Yh,QhH,Ys,Jk,Jl],[24,7,4,3,30,(-5),12,13,50,20]⟩,⟨[Qd4,Yf,WeT,Yg,Yh,QhH,WP,Jq,Jr],[14,4,12,8,(-3),6,6,10,12]⟩,⟨[Qa,QM,Yf,WeT,Yg,Yh,QhH,WP,Jt,Ju],[20,36,12,36,24,(-9),28,28,30,36]⟩,⟨[QM,Yf,WeT,ZeL,Yg,Yh,QhH,Ys,Jx,Jy],[24,7,4,3,30,(-5),12,13,50,20]⟩,⟨[QM,Yf,WeT,ZeL,Yg,Yh,QhH,Ys,JG,JH],[24,7,4,3,30,(-5),12,13,50,20]⟩,⟨[Qd4,Yf,WeT,Yg,Yh,QhH,WP,JK,Vum],[14,4,12,8,(-3),6,6,10,12]⟩,⟨[Qa,QM,Yf,WeT,Yg,Yh,QhH,WP,JL,JM],[20,36,12,36,24,(-9),28,28,30,36]⟩]
private theorem J9:FQ.allOk 9 By=true:=by decide +kernel
private abbrev Bz:List FQ.C:=[⟨[We,Qj,Qk,QcZ,WfM,WeU,W0k,YV,YW,XF0],[40,40,16,16,40,(-20),7,5,4,24]⟩,⟨[We,Qj,Qk,QcZ,WfM,WeU,W0k,Y3,XF0],[7,5,2,2,5,(-3),1,1,3]⟩]
private theorem Bi:FQ.allOk 10 Bz=true:=by decide +kernel
private abbrev BA:List FQ.C:=[⟨[Yd,Qc,Qa,Qj,Qb,Qe,Qi,Qs,Qz,Qu,WY,Wr,Qd,Ql],[1,2143674,7962548,1199,Qs2,20,10004572084,Xt,4572084,7712878,600,(-5617407),332640,119090]⟩]
private theorem BC:FQ.allOk 13 BA=true:=by decide +kernel
private abbrev Bl:List FQ.C:=[⟨[Yd,Qc,W2,Qo,Qa,Qw,Qb,Qe,Qi,Qs,Zi,Qz,Qu,Xfv,Qma],[4,Ztn,Zjr,2,31850192,2398,Qmy,80,40018283540,ZP,207,18285938,30853912,1330767,476360]⟩,⟨[Yd,Qc,W2,Qh,Qa,Qb,Qf,Qe,WK,Zi,QJC,Qoc,QGs,Qr,X7],[12,ZGX,ZJM,79988960,108116152,175543724,12565576,240,54865008,291105,4282785,ZCp,67430584,244576796,Vk]⟩,⟨[Yd,Qc,W2,Qa,Qb,Qf,Qe,Qg,Qs,Zi,QJC,Qoc,QGs,Qr,XN],[4,Ztn,Zjr,62701704,62701900,1200,80,19990855832,9144168,97035,1427595,476360,49139848,98274900,30850312]⟩,⟨[Yd,Qc,W2,Qh,Qa,Qj,Qb,Qf,Qe,Qg,Qs,Zi,QJC,Qoc,Qad],[4,Ztn,Zjr,49139848,13561856,4796,38131976,24571124,80,19990855832,9144168,97035,1427595,476360,42859460]⟩,⟨[Yd,Qc,W2,Qa,Qb,Qe,Qg,Zi,QJC,Qoc,QM,QY,QcA,QD,VU],[4,Ztn,Zjr,Zbr,Qmy,80,ZP,97035,1427595,476360,42859460,WjF,24571124,18288336,49139848]⟩,⟨[Yd,Qc,W2,Qa,Qb,Qe,Qi,Qs,Zi,QJC,WQ,Qoc,QGs,V6,Qr],[4,Ztn,Zjr,62701704,Qmy,80,39981711664,ZP,97035,1427595,2400,476360,49139848,30853912,WjF]⟩,⟨[Yd,Qc,W2,Qo,Qa,Qb,Qe,Qg,Zi,QJC,Qoc,V6,QY,QD,Ww8],[4,Ztn,Zjr,2400,Zbr,Qmy,80,ZP,97035,1427595,476360,30853912,WjF,18288336,49142248]⟩]
private theorem Bd:FQ.allOk 14 Bl=true:=by decide +kernel
private abbrev Bm:List FQ.C:=[⟨[Yd,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qg,Qs,Zi,QJC,Qoc,Qr,QnF,Qf7],[12,ZGX,ZJM,147419544,126404488,157255388,30853912,240,ZMy,27432504,21720835,25712515,ZCp,171423452,171437840,85718920]⟩,⟨[Yb,Qc,W2,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zi,QcW,Qq,QJC,Yl,Voe],[12,ZGX,ZJM,90071388,157255388,30853912,240,120067172624,Vk,122037632,112883895,112599260,49385820,25712515,ZCp,85718920]⟩,⟨[Yb,W2,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qc9,Zi,Qq,Qmc,QgR,Qfe,Yj],[12,ZJM,228394736,157255388,30853912,240,120014568196,Vk,69433204,ZGX,1452460,101990248,33114492,52604428,1427065,ZCp]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Qy,VH,Qyo,QDQ,Qlu,Q2V],[3,ZbB,65377307,WLS,WNz,60,XZJ,VD,9079678,33776185,(WHq),14709645,997920,357270,21429730,10570185]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Qy,VH,Qyo,QDQ,VnB,Wxy],[3,ZbB,65377307,WLS,WNz,60,XZJ,VD,9079678,33776185,(WHq),14709645,997920,357270,21429730,10570185]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Qy,VH,Qyo,QDQ,VnD,WPL],[3,ZbB,65377307,WLS,WNz,60,XZJ,VD,9079678,33776185,(WHq),14709645,997920,357270,21429730,10570185]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Qy,VH,Qyo,QDQ,QH4,J3],[3,ZbB,65377307,WLS,WNz,60,XZJ,VD,9079678,33776185,(WHq),14709645,997920,357270,21429730,10570185]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Qy,VH,Qyo,QDQ,YI,YJ],[3,ZbB,65377307,WLS,WNz,60,XZJ,VD,9079678,33776185,(WHq),14709645,997920,357270,21429730,10570185]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qq,Qy,VH,Qyo,QDQ,Wfp,Yt],[3,ZbB,65377307,WLS,WNz,60,XZJ,VD,9079678,33776185,(WHq),14709645,997920,357270,21429730,10570185]⟩,⟨[Yb,Qc,Qo,Qa,XQ,Qb,Qf,Qe,Qi,Qs,Zi,Qy,Ww,VH,QiI,Yi],[30,64310220,123464550,316004026,3597,393145664,77127586,600,299862837480,Z0e,1350,(-14270650),214293703,147096450,9979200,3572700]⟩,⟨[Yv,Qc,XQ,Qb,Qf,Qe,WFI,Q6,Qi,Qs,Qu,Wr,Qd,Ql,Qr],[1,1256697,1138466,37498824,1056307,20,6233022,3171308,9974091377,4987533956,7139263,953351,791655,69814,19341856]⟩,⟨[Yv,Qc,Qa,Qb,Qe,Qg,WPC,WY,Qd,Ql,QY,Qjf,QD,VU,QaB,XN],[1,1256697,22835590,38555131,20,4987533956,6233022,5713127,791655,69814,26419356,6233022,976535,10310571,24868432,11425853]⟩]
private theorem J7:FQ.allOk 15 Bm=true:=by decide +kernel
private abbrev Bo:List FQ.C:=[⟨[Yd,Qc,W2,Qa,Qb,Qf,Qe,Qg,Qs,Qj1,Zi,QJC,Qoc,QGs,Qr,Qlc,QqM],[20,42873480,6652800,251807896,282659188,30856312,400,99954279160,45720840,61700624,485175,7137975,2381800,245699240,367973252,61700624,61700624]⟩,⟨[Yc,Qc,W2,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Wy,Zi,Qfm,Qq,Yl,Qgd,Xd3],[1,2143674,332640,10935338,11961486,3714289,20,10007883978,Xt,2167895,3429389,2691763,4810753,4115485,119090,1427595,3429389]⟩,⟨[Yc,Qc,W2,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Wy,Zi,Qfm,Qq,QJC,Yl,Xd3],[4,Ztn,Zjr,47167580,46703868,15999232,80,40033820064,ZP,677048,17143784,7626343,14674708,16461940,1427595,476360,17143784]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zi,QcW,Qq,Qy,Qd,QZY,Ym,Qeh],[3,ZbB,22517847,WLS,WNz,60,30016793156,VD,30509408,13862250,28149815,12346455,(WHq),997920,10714865,357270,10714865]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Zi,QcW,Qq,Qy,WPN,Qyo,Qk0,Qeh],[3,ZbB,22517847,WLS,WNz,60,30016793156,VD,30509408,8001385,28149815,12346455,(WHq),10714865,997920,357270,10714865]⟩,⟨[Yb,Qc,Qh,Qb,Qf,Qe,Qi,Qs,Zi,QcW,Qq,Qy,QCy,Q2X,QDQ,Qeh,WfB],[6,ZBC,XUb,78627694,15426956,120,ZMy,QaY,53316615,XYD,85711726,(-2854130),ZlF,72461145,714540,74456985,XPp]⟩,⟨[Yb,Qc,Qh,Qb,Qf,Qe,Qi,Qs,QcW,Qq,Qy,QCy,Q2X,QDQ,Qeh,QtD,Vt5],[6,ZBC,XUb,78627694,15426956,120,ZMy,QaY,XYD,85711726,(-2854130),ZlF,72461145,714540,74456985,53316615,XPp]⟩,⟨[Yb,Qc,Qh,Qb,Qf,Qe,Qi,Qs,QcW,Qq,Qy,QCy,Q2X,QDQ,Qeh,QH3,VoC],[6,ZBC,XUb,78627694,15426956,120,ZMy,QaY,XYD,85711726,(-2854130),ZlF,72461145,714540,74456985,53316615,XPp]⟩,⟨[Yb,Qc,Qh,Qb,Qf,Qe,Qi,Qs,QcW,Qq,Qy,QCy,Q2X,QDQ,Qeh,Wfl,QIk],[6,ZBC,XUb,78627694,15426956,120,ZMy,QaY,XYD,85711726,(-2854130),ZlF,72461145,714540,74456985,53316615,XPp]⟩,⟨[Yb,Qc,Qh,Qb,Qf,Qe,Qi,Qs,QcW,Qq,Qy,QCy,Q2X,QDQ,Qeh,QZB,Vt6],[6,ZBC,XUb,78627694,15426956,120,ZMy,QaY,XYD,85711726,(-2854130),ZlF,72461145,714540,74456985,53316615,XPp]⟩,⟨[Yb,Qc,Qh,Qb,Qf,Qe,Qi,Qs,QcW,Qq,Qy,QCy,Q2X,QDQ,Qeh,YK,ZSB],[6,ZBC,XUb,78627694,15426956,120,ZMy,QaY,XYD,85711726,(-2854130),ZlF,72461145,714540,74456985,53316615,XPp]⟩,⟨[Yb,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QcW,Qq,Qy,QCy,Q2X,QDQ,Qeh,YL],[3,ZbB,22517847,WLS,WNz,60,30016793156,VD,30509408,28149815,12346455,(WHq),997920,9716945,357270,10714865,144680]⟩,⟨[Yb,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qc9,Zi,Qq,Qy,QCy,QH6,Yk,Qeh,XGq],[3,22517847,WLS,WNz,60,30016793156,VD,30509408,ZbB,4074947,12346455,(WHq),997920,2858457,357270,10714865,7930595]⟩,⟨[Yb,Qo,Qa,Qb,Qf,Qe,Qi,Qs,Zi,Qq,Qy,Ww,QH6,Yk,Qeh,Qis,Qgf],[3,5204652,35170225,WLS,WNz,60,29986283748,VD,3573294,7141803,(WHq),17857030,2858457,357270,1786350,997920,(-6431022)]⟩,⟨[Yb,Qo,Qa,Qb,Qf,Qe,Qi,Qs,Qc9,Zi,Qq,Qy,Ww,Yk,Qeh,Qis,QhZ],[3,5204652,35170225,WLS,WNz,60,29986283748,VD,ZbB,729,7141803,(WHq),17857030,357270,1786350,997920,(-2858457)]⟩,⟨[Yb,Qo,Qa,Qb,Qf,Qe,Qi,Qs,Qc9,Zi,Qq,Qy,Ww,Yk,Qeh,Qis,QIc],[3,5204652,35170225,WLS,WNz,60,29986283748,VD,3572565,5717643,7141803,(WHq),17857030,357270,1786350,997920,2858457]⟩,⟨[Yc,Qc,Qj,Qf,Qe,Qi,Qs,Wy,Zi,Qfm,Qq,XV,XS,Zm,Qxd,Qd,Qmr],[12,ZGX,420390372,95628988,240,120101515752,Vk,52126920,29734470,137895572,95625976,46240156,234678620,(-98367076),54080551,ZJM,ZCp]⟩,⟨[Yc,Qc,W2,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Wy,Zi,Qfm,Qq,Zm,QvQ,Yu],[4,Ztn,Zjr,47167580,46703868,15999232,80,40033820064,ZP,677048,17143784,6641,14674708,16461940,(-17143784),2381609,476360]⟩,⟨[Yc,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Wy,Zi,Qfm,Qq,Zm,Waz,Qd,Qk0],[4,Ztn,47167580,46703868,15999232,80,40033820064,ZP,677048,17143784,4195552,14674708,16461940,(-17143784),2381609,Zjr,476360]⟩,⟨[Yc,Qc,W2,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Wy,Zi,Qfm,Qq,Zm,Qif,Qai],[4,Ztn,Zjr,47167580,46703868,15999232,80,40033820064,ZP,677048,17143784,7023,14674708,16461940,(-17143784),2381609,476360]⟩,⟨[Yc,Qc,Qa,Qb,Qe,Qt,Wy,Zi,Qq,VG,Zm,QA,QgH,Qbp,Qd,Qca,X7],[108,231516792,1417517748,1692983700,2160,369473064,41437336,48906,598999900,154527520,422145224,410910400,755727588,(-151686189),35925120,12861720,540000000000]⟩,⟨[Yc,Qc,Qo,Qa,Qb,Qe,Qg,Qs,Zi,Qq,Zm,QA,QgH,Qbp,Qd,Qca,Qm0],[12,ZGX,11703480,145798492,Qs6,240,ZMy,27432504,5434,25116764,12565576,67430584,83969732,(-16854021),ZJM,ZCp,12565576]⟩,⟨[Yc,Qc,Qa,QB,Qb,Qe,Qg,Qs,Zi,VG,Zm,QgH,Qbp,Qd,Qca,Zt,Qr],[36,77172264,383122016,82297512,564327900,720,179917702488,82297512,16302,119994240,277685208,251909196,(-50562063),11975040,4287240,89383900,973901200]⟩,⟨[Yc,Qc,Qa,Qb,Qe,Qg,Qs,Zi,Qq,VG,Zm,QgH,Qbp,Qd,Qca,Qmt,Qbm],[12,ZGX,188291394,Qs6,240,ZMy,27432504,5434,264049678,67430584,147426744,83969732,(-16854021),ZJM,ZCp,54865008,30789422]⟩,⟨[Yc,Qc,W2,Qa,Qb,Qe,Qi,Qs,Zi,Qq,VG,Zm,QA,QcI,QgH,Quj,QWw],[12,ZGX,ZJM,157501972,Qs6,240,119945134992,Vk,17155015,61951396,5851740,17555220,58221926,3356918,83969732,16854021,ZCp]⟩,⟨[Yc,Qc,W2,Qa,Qb,Qe,Qi,Qs,Zi,Qq,VG,Zm,QA,QcI,QgH,Yj,Wko],[12,ZGX,ZJM,157501972,Qs6,240,119945134992,Vk,25434556,61951396,5851740,17555220,58221926,3356918,83969732,ZCp,16854021]⟩,⟨[Yc,W2,Qo,Qa,Qb,Qf,Qe,Qi,Qs,Wy,Zi,Qq,Zm,QA,Qn8,Qa6,QbY],[6,ZlF,8510864,64622115,77200629,16854021,120,60021135216,QaY,16189240,25359388,16182046,(-16189240),11908045,(-15821234),(-12862044),714540]⟩,⟨[Yc,W2,Qo,Qa,Qb,Qf,Qe,Qi,Qs,Wy,Qfg,Zi,Qq,Zm,QA,QHL,QbY],[6,ZlF,8510864,64622115,77200629,16854021,120,60021135216,QaY,16189240,ZBC,28318578,16182046,(-16189240),11908045,(-15821234),714540]⟩,⟨[Yc,W2,Qo,Qa,Qb,Qf,Qe,Qi,Qs,Wy,Zi,Qq,Zm,QA,Wxk,QIc,QbY],[6,ZlF,8510864,64622115,77200629,16854021,120,60021135216,QaY,16189240,57001856,16182046,(-16189240),11908045,2959190,ZBC,714540]⟩,⟨[Yo,Qc,W2,Qo,Qw,Qb,Qe,Qdb,Qi,Qs,Zi,QC,Qu,Xfv,Qma,Qr],[4,WCV,WBz,31538864,WLQ,WTG,80,WtJ,Xw4,Z2K,33203,4225228,XBh,3199823,279256,10045372]⟩,⟨[Yo,Qc,W2,Qa,Qb,Qe,Qg,Qa4,Zi,Xfv,Qma,QY,QbL,QD,VU,QaB,XN],[4,WCV,WBz,114194868,WTG,80,Z2K,WtJ,33203,3199823,279256,Xpe,WtJ,WLQ,41242284,122326236,XBh]⟩,⟨[Yo,Qc,W2,Qa,Qb,Qf,Qe,Qdb,Qi,Qs,Zi,QC,WY,WQ,QJC,Qoc],[2,ZmM,Zkv,16555458,70367341,6742921,40,ZYO,WUy,Xdf,3081976,20621142,14049197,8695991,4665286,139628]⟩]
private theorem J4:FQ.allOk 16 Bo=true:=by decide +kernel
private abbrev Bp:List FQ.C:=[⟨[Yc,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Wy,Zi,Qfm,Qq,Qy,Qd,Wbq,Ym,QjB],[2,4287348,23583790,23351934,7999616,40,20016910032,VO,338524,8571892,2812581,7337354,8230970,4763218,665280,2142973,238180,2142973]⟩,⟨[Yc,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Wy,Zi,Qfm,Qq,Qy,Wqy,Qyo,Qk0,QjB],[2,4287348,23583790,23351934,7999616,40,20016910032,VO,338524,8571892,3905608,7337354,8230970,4763218,2142973,665280,238180,2142973]⟩,⟨[Yc,Qc,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Wy,Zi,Qfm,Qq,Qy,QNp,Zez,QDQ,QjB],[2,4287348,23583790,23351934,7999616,40,20016910032,VO,338524,8571892,3668075,7337354,8230970,4763218,665280,1477693,238180,2142973]⟩,⟨[Yc,Qa,QB,Qb,Qf,Qe,Qi,Qs,Wy,Qfg,Zi,Qq,QU,Ww,QNp,XeB,YM,QjB],[6,67048059,2425944,77200629,16854021,120,60032112144,QaY,19848216,ZBC,36837024,24692910,5997655,5735860,ZlF,27991074,714540,5568540]⟩,⟨[Ya,W2,Qh,Qa,Qb,Qf,Qe,Qdb,Qi,Qs,Qt,QfI,Zi,QoA,QgR,QJC,Yl],[12,WeF,91503308,55880236,394105652,XBh,240,Weq,119869020164,X6c,179923640,WcA,2999331,48051396,32222944,7923131,837768]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qb,Qe,Qdb,Qi,Qs,Qt,Zi,QhY,XY,ZJ,Yj,Qox],[2,ZmM,Zkv,14907915,7359768,71397135,40,ZYO,20001021466,Xdf,52838712,1132704,4810434,5713127,11425452,139628,7666197]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Qa4,Zi,QhY,XY,QgR,ZJ,Yj,QZh],[2,ZmM,Zkv,7241718,39958053,71397135,40,20001021466,Xdf,52838712,ZYO,18398595,14410128,5713127,7666197,23891496,139628,ZYO]⟩,⟨[Ya,Qc,Qh,Qb,Qf,Qe,ZR,Qdb,Qi,Qs,Qa4,Qy,Qgv,Qyo,QDQ,Qr,Q51,Q2V],[2,ZmM,20621042,58994747,18115515,40,4065684,8400360,WUy,Xdf,4065684,24804776,10521960,Zkv,139628,3229160,W6N,6517572]⟩,⟨[Ya,Qc,Qa,Qw,Qb,Qe,Qdb,Q6,Qi,Qs,Zi,Qy,Qgv,QiI,Yi,Qr,XN],[1,1256697,16082673,7804994,38555131,20,6233022,10310521,9974091377,4987533956,60,(WSa),5260980,791655,69814,37845610,17138980]⟩,⟨[Ya,Qc,Qh,Qa,Qj,Qf,Qe,Qi,Qs,Zi,Qy,Qgv,QiI,Yi,Qad,WP,Yp],[2,ZmM,20621042,42463019,46635016,30581559,40,WUy,Xdf,120,49736864,10521960,Zkv,139628,WML,46528703,ZYO]⟩,⟨[Ya,Qc,Qh,Qa,Qf,Qe,Qdb,Qi,Qs,Zi,QU,Qgv,QiI,Yi,Qr,WP,Yq],[6,7540182,Xas,184855774,ZDY,120,WML,Wvs,WV3,360,Z1s,31565880,WXL,418884,89961820,Xr7,W6N]⟩,⟨[Ya,Qc,Qh,Qb,Qf,Qe,Qdb,Q6,Qi,Qs,Zi,Qy,Qgv,QiI,Yi,Qr,Qa3],[3,3770091,10862978,112496472,17138980,60,18699066,W6N,29922274131,14962601868,180,Z1s,15782940,2374965,209442,44980910,13970059]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Qf,Qe,Qg,Qa4,Zi,Qy,Qgv,QiI,Yi,QY,QbL,QD,QaB],[3,3770091,30931563,51368191,98526413,17138980,60,14962601868,18699066,180,Z1s,15782940,2374965,209442,44980910,18699066,2929605,WML]⟩,⟨[Ya,Qc,Qj,Qp,Qf,Qe,Qi,Qs,Qa4,Zi,QhY,Qq,XV,XS,QdN,Qxd,Qd,Qmr],[4,WCV,343492508,77361600,48802748,80,Xw4,Z2K,WtJ,44152650,134238032,11466804,52708888,158338012,(-77640976),45042691,WBz,279256]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qj,Qb,Qf,Qe,Qi,Qs,Qa4,Zi,QhY,XV,QdN,QvQ,Yu],[20,Z4r,Z0P,101003992,189210028,6616424,475014036,85675728,400,Xrn,XD2,Xno,119903067,Z6P,XlH,(XND),66875443,1396280]⟩,⟨[Ya,Qc,Qh,Qa,Qj,Qb,Qf,Qe,Qi,Qs,Qa4,Zi,QhY,XV,QdN,Waz,Qd,Qk0],[20,Z4r,101003992,189210028,6616424,475014036,85675728,400,Xrn,XD2,Xno,84219804,Z6P,XlH,(XND),66875443,Z0P,1396280]⟩,⟨[Ya,Qc,W2,Qj,QB,Qb,Qe,Qi,Qs,Qa4,Zi,QhY,XV,QdN,Qif,Qai,Yw,YN],[32,40214304,25332960,616058368,165654880,320205248,640,319170924064,159601086592,199456704,52851369,939511368,456779472,(-774852092),170924979,2234048,47038964,220920728]⟩,⟨[Ya,Qc,W2,Qo,Qk,Qb,Qf,Qe,Qi,Qs,Qa4,Zi,QhY,Qq,Qif,Qai,Yw,YO],[36,45241092,28499580,91811920,707411628,1814932320,280464024,720,359067289572,179551222416,Xsr,120579785,320202632,240585864,32716671,2513304,Xsr,254798956]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,QdN,Qgv,Qif,Qai,Yx,Q2V,QqM],[24,30160728,18999720,707186240,410945528,788211304,137111840,480,239738040328,119700814944,359847280,(XND),(-333470216),91743875,1675536,229866868,149275487,149592528]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qa4,QdN,Qgv,Qif,Qai,Yx,Q2V,Qvd],[16,20107152,12666480,171584760,154014592,465499656,Xpe,320,159585462032,79800543296,179923640,(-183231852),(-282288024),53665765,1117024,3308212,2058353,80195288]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qj,Qb,Qe,Qi,Qs,Qa4,QhY,XV,QdN,Qif,Qai,QtD,YP],[4,WCV,WBz,8777368,20706860,35593576,60732516,80,Xw4,Z2K,WtJ,93749688,46744004,(-71676092),17658875,279256,1450925,14279288]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qb,Qf,Qe,Wy,Qa4,QhY,QdN,Qif,Qai,Yy,YQ,Qr,X7],[63,79171911,49874265,399543253,803273597,1931325466,497647787,1260,20507235,392680386,821044876,(-384199660),151595153,4398282,192043648,28987961,373175047,314214639228]⟩,⟨[Ya,Qc,W2,Qa,Qb,Qf,Qe,Qi,Qs,Qa4,QhY,QdN,Qif,Qai,Yy,Qr,Qe4,YR],[16,20107152,12666480,316520328,546752524,70129572,320,159585462032,79800543296,99728352,77078942,43328903,12212278,1117024,123956214,325011472,163563316,20506061]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qj,Qb,Qf,Qe,Qg,Qs,Qa4,QhY,QdN,Qif,Qai,QtD,QwD],[20,Z4r,Z0P,206210420,189210028,6616424,580220464,W6w,400,99740913770,9765350,Xno,Z6P,(XND),66875443,1396280,114981,XlH]⟩,⟨[Ya,Qc,W2,Qa,Qb,Qe,Qg,Qa4,QhY,Qq,QdN,Qif,Qai,QtD,QY,QbL,QD,Yr],[4,WCV,WBz,263834940,WTG,80,Z2K,WtJ,32726396,149640072,(-26885158),(WSa),279256,57287643,1742368,ZcN,WLQ,95441078]⟩,⟨[Ya,Qc,W2,Qa,Qb,Qf,Qe,Qi,Qs,Wy,Qa4,QhY,QdN,Qif,Qai,QH3,YA,Y1],[28,35187516,22166340,309623180,834673220,244870448,560,279515144420,139650950768,80195288,174524616,562391088,(-443285132),82443335,1954792,122143697,88435868,188565228]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qj,Qb,Qe,Qi,Qs,Qa4,QhY,XV,QdN,Qif,Qai,YA,Y2],[8,10053576,6333240,23358436,41413720,71187152,121465032,160,79792731016,39900271648,49864176,184597526,ZcN,(-138999409),35317750,558512,25656726,4352775]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qb,Qf,Qe,Wy,Qa4,QdN,Qgv,Qif,Qai,YB,WPL,Qr,X7],[108,135723276,85498740,817447684,1377040452,3310843656,853110492,2160,35155260,673166376,(-708321636),(-1440634600),272300817,7539912,296088584,28987961,639728652,538653667248]⟩,⟨[Ya,Qc,W2,Qa,Qb,Qe,Qi,Qs,Qa4,QdN,Qgv,Qif,Qai,YC,YB,WPL,Qr,Qe4],[4,WCV,WBz,114194868,WTG,80,Xw4,Z2K,WtJ,XBh,42093640,(WSa),279256,33577952,74820036,17532393,Xpe,ZcN]⟩,⟨[Ya,Qc,W2,Qh,Qj,Qb,Qf,Qe,Qg,Qs,Qa4,QdN,Qgv,Qif,Qai,YC,WPL,QwD],[2,ZmM,Zkv,67923549,38503648,48561545,28548717,40,9974091377,976535,ZYO,(-51368191),(-44911915),11417795,139628,47302507,14179254,38902147]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qa4,QhY,QdN,Qif,Qai,Wfl,YD,Qr],[12,WcA,WeF,18519824,155608588,369173564,ZcN,240,119689096524,X6c,Weq,191667196,(-127399478),29604623,837768,31630917,52603214,80195288]⟩,⟨[Ya,Qc,W2,Qa,Qb,Qe,Qg,Qa4,QhY,Qq,QdN,Qif,Qai,Wfl,YD,QY,QbL,QD],[4,WCV,WBz,263834940,WTG,80,Z2K,WtJ,32726396,149640072,(-26885158),(WSa),279256,57287643,95441078,1742368,ZcN,WLQ]⟩]
private theorem J5:FQ.allOk 17 Bp=true:=by decide +kernel
private abbrev Bq:List FQ.C:=[⟨[Ya,Qc,W2,Qh,Qa,Qj,QB,Qb,Qe,Qi,Qs,QhY,XV,QdN,Qif,Qai,QZB,QqM],[20,Z4r,Z0P,15328264,189210028,6616424,38984712,389338308,400,Xrn,XD2,Z6P,W6w,(XND),66875443,1396280,114981,Xno]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qj,Qb,Qf,Qe,Qi,Qs,Qa4,QhY,QdN,Qif,Qai,QZB,Qvd],[20,Z4r,Z0P,206210420,189210028,6616424,580220464,W6w,400,Xrn,XD2,229866868,Z6P,(XND),66875443,1396280,114981,XlH]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qa4,QhY,QdN,Qif,Qai,YE,YF,Qr],[15,18850455,11874825,149673448,194510735,461466955,116860010,300,149611370655,74813009340,93495330,239583995,(-125126247),44913508,1047210,31630917,68246201,100244110]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qb,Qe,Qg,Qa4,QdN,Qgv,Qif,Qai,YE,QY,QbL,QD,Wxy],[8,10053576,6333240,464248480,228389736,308441048,160,39900271648,49864176,(-53770316),(-65452792),36294285,558512,W6w,302764880,186976016,7812280,124027409]⟩,⟨[Ya,Qc,W2,Qa,Qb,Qe,Qg,Qa4,QhY,Qq,QdN,Qif,Qai,YF,QY,QbL,QD,QH3],[4,WCV,WBz,263834940,WTG,80,Z2K,WtJ,32726396,149640072,XBh,(WSa),279256,W6w,1742368,ZcN,WLQ,57287643]⟩,⟨[Ya,Qc,Qh,Qa,Qp,Qb,Qe,Qt,Qa4,Zi,QdN,QA,QfH,Qgv,Qbp,Qd,Qca,X7],[12,WcA,34144384,278512064,216391484,Wow,240,11718420,Weq,80102,(-74796264),56509354,44790934,ZcK,(WR2),WeF,837768,X6c]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,Zi,QdN,Qgv,Qbp,Qd,Qca,Qm0,Qmu,Qr,Yr],[12,WcA,267912716,Wow,240,Wvs,WMQ,Weq,50730246,(-10539468),42052824,(WR2),WeF,837768,102896068,37335944,416811376,75975216]⟩,⟨[Ya,Qc,Qj,QB,Qb,Qe,Qg,Qs,Qa4,QdN,QA,Qgv,Qbp,Qd,Qca,Qmu,Y7,Y8],[2,ZmM,65444846,10353430,77110262,40,9974091377,976535,ZYO,8873733,32167814,28269426,(-4990827),Zkv,139628,12464810,10691343,8537054]⟩,⟨[Ya,Qc,Qo,Qa,Qj,Qb,Qe,Qg,Qs,Qa4,QdN,QA,Qgv,Qbp,Qd,Qca,QtD,Y9],[8,10053576,96679568,41413720,445139184,308441048,160,Xw4,WLQ,49864176,39717692,186976016,121523224,(-33821721),6333240,558512,74704958,89581868]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,QdN,Qgv,Qbp,Qd,Qca,Qm0,Qmu,Qr,Ja,Wxy],[12,WcA,65312140,Wow,240,Wvs,WMQ,Weq,(-10539468),42052824,1854423,WeF,837768,1595780,138636232,315511088,75975216,63232578]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,QdN,QA,Qgv,Qbp,Qd,Qca,Qm0,Qr,QH3,Zv],[12,WcA,241284316,Wow,240,Wvs,WMQ,Weq,14785604,101300288,ZcK,(WR2),WeF,837768,89581868,48946168,80102,213308120]⟩,⟨[Ya,Qc,QB,Qb,Qe,Qg,Qs,Qa4,QdN,QA,Qgv,Qbp,Qd,Qca,Qmu,Qr,QH3,Z4],[12,WcA,ZrM,Wow,240,Wvs,WMQ,Weq,14785604,39179708,ZcK,(WR2),WeF,837768,151702448,145726040,80102,179678644]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Qe,Qg,Qa4,Zi,QdN,QA,Qgv,Qbp,Qd,Qca,QY,QbL,QD],[12,WcA,123726252,151702448,Wow,240,X6c,Weq,80102,14785604,W6w,ZcK,(WR2),WeF,837768,(-309381304),89581868,11718420]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,Zi,QdN,Qgv,Qbp,Qd,Qca,Zt,Qr,QwD,Qmu],[36,45241092,398536996,1387984716,720,Vhf,17577630,Xsr,240306,44356812,278108904,(-51418143),28499580,2513304,258038060,1047833552,303900864,572646468]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Zi,Qjx,QdN,Qgv,Qbp,Qd,Qca,Zt,Qr,Yr,Yp],[36,45241092,623031764,1387984716,720,Vhf,17577630,161551254,205667760,375036858,116797956,(-51418143),28499580,2513304,106140616,1468582576,241966422,Xsr]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,Zi,QdN,QfH,Qgv,Qbp,Qd,Qca,Zt,Qr,Yq],[108,135723276,241200208,4163954148,2160,538600934358,52732890,1012222500,720918,(-1012222500),572646468,834326712,(-154254429),85498740,7539912,10585556,4097911436,339056124]⟩,⟨[Ya,Qc,Qh,Qa,QB,Qb,Qe,Qg,Qs,Qa4,QdN,Qgv,Qbp,Qd,Qca,Qr,VrZ,WPL],[8,10053576,82484168,228389736,WLQ,308441048,160,Xw4,WLQ,49864176,(-53770316),(-65452792),36294285,6333240,558512,302764880,W6w,159015062]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,Qjx,QdN,QfH,Qgv,Qbp,Qd,Qca,Qr,Wfl,Ji],[4,WCV,20706860,WTG,80,WUy,1953070,WtJ,23446076,41138092,4629956,28055624,(WSa),WBz,279256,Xpe,2872066,4268048]⟩,⟨[Ya,Qc,Qh,Qa,QB,Qb,Qe,Qg,Qs,Qa4,QdN,Qgv,Qbp,Qd,Qca,Qr,Js,Yt],[8,10053576,82484168,228389736,WLQ,308441048,160,Xw4,WLQ,49864176,(-53770316),(-65452792),36294285,6333240,558512,302764880,W6w,159015062]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Qe,Qg,Qs,Qa4,Qjx,QfH,Qgv,Qbp,Qd,Qca,Qr,Jv,Jw],[66,82942002,363967352,341663190,2544638646,1320,329145015441,32225655,411379452,181169794,199808550,421779704,(-61234113),52249230,4607724,2497810260,132129930,109667714]⟩,⟨[Ya,Qc,Qh,Qa,QB,Qb,Qe,Qg,Qs,Qa4,QhY,QdN,Qbp,Qd,Qca,Qr,JC,VcY],[4,WCV,41242084,114194868,97394148,WTG,80,WUy,1953070,WtJ,223608552,(-122326236),(WSa),WBz,279256,Xpe,254536242,W6w]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Qe,Qg,Qs,Qa4,Qjx,QdN,Qgv,Qbp,Qd,Qca,Qr,JD,XGp],[4,WCV,8777368,16800720,WTG,80,WUy,1953070,WtJ,32464716,72462060,36109176,(WSa),WBz,279256,Xpe,WLQ,5181486]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Qe,Qg,Qs,Qa4,QdN,Qgv,Qbp,Qd,Qca,Qr,YH,Vr7,Vuf],[12,WcA,112007832,342584604,Wow,240,Wvs,WMQ,Weq,(-78702404),(-94273048),52976625,WeF,837768,Z8A,WLQ,280464024,233639918]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Qe,Qg,Qs,Qa4,Qjx,QfH,Qgv,Qbp,Qd,Qca,Qr,JN,JO],[66,82942002,363967352,341663190,2544638646,1320,329145015441,32225655,411379452,181169794,199808550,421779704,(-61234113),52249230,4607724,2497810260,132129930,109667714]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Qe,Qg,Qs,Qa4,Qjx,QdN,Qgv,Qbp,Qd,Qca,Qr,YH,JP],[12,WcA,18519824,ZrM,Wow,240,Wvs,WMQ,Weq,ZcN,201761620,ZcK,(WR2),WeF,837768,Z8A,WLQ,80102]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Qe,Qg,Qs,Qa4,Qjx,QdN,Qgv,Qbp,Qd,Qca,Qr,Xep,JQ],[12,WcA,18519824,ZrM,Wow,240,Wvs,WMQ,Weq,ZcN,205667760,88796828,(WR2),WeF,837768,Z8A,3986242,11718420]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,Qjx,QdN,QfH,Qgv,Qbp,Qd,Qca,Qr,WO8,JR],[4,WCV,20706860,WTG,80,WUy,1953070,WtJ,23446076,45406140,4629956,28055624,(WSa),WBz,279256,Xpe,2872066,8536096]⟩,⟨[Ya,Qc,Qh,Qa,Qb,Qe,Qg,Qs,Qa4,Qjx,QdN,Qgv,Qbp,Qd,Qca,Qr,JS,JT],[12,WcA,18519824,ZrM,Wow,240,Wvs,WMQ,Weq,ZcN,205667760,88796828,(WR2),WeF,837768,Z8A,3986242,11718420]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,QhY,QdN,Qbp,Qd,Qca,Zt,Qr,QZB,JU,Qe4],[4,WCV,213954916,WTG,80,WUy,1953070,WtJ,32726396,XBh,(WSa),WBz,279256,49880024,201262464,63654086,W6w,ZcN]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,QdN,Qgv,Qbp,Qd,Qca,Zt,Qr,QZB,QwD,Qmu],[36,45241092,398536996,1387984716,720,Vhf,17577630,Xsr,44356812,278108904,(-51418143),28499580,2513304,258038060,1047833552,240306,303900864,572646468]⟩,⟨[Ya,Qc,Qh,Qb,Qe,Qg,Qs,Qa4,Qjx,QdN,Qgv,Qbp,Qd,Qca,Qr,QZB,QwD,JV],[12,WcA,47038964,Wow,240,Wvs,WMQ,Weq,114194868,205667760,ZcK,(WR2),WeF,837768,Z8A,80102,ZrM,37507580]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,Qjx,QdN,QfH,Qgv,Qbp,Qd,Qca,Qr,QZB,JW],[12,WcA,ZrM,Wow,240,Wvs,WMQ,Weq,27657748,8176980,39498156,ZcK,(WR2),WeF,837768,Z8A,80102,17072192]⟩]
private theorem J6:FQ.allOk 17 Bq=true:=by decide +kernel
private abbrev Br:List FQ.C:=[⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,QhY,QdN,Qbp,Qd,Qca,Zt,Qr,QtD,JX,Qe4],[4,WCV,213954916,WTG,80,WUy,1953070,WtJ,32726396,XBh,(WSa),WBz,279256,49880024,201262464,63654086,W6w,ZcN]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,QdN,Qgv,Qbp,Qd,Qca,Zt,Qr,QtD,QwD,Qmu],[36,45241092,398536996,1387984716,720,Vhf,17577630,Xsr,44356812,278108904,(-51418143),28499580,2513304,258038060,1047833552,240306,303900864,572646468]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,Qjx,QdN,QfH,Qgv,Qbp,Qd,Qca,Qr,QtD,JY],[12,WcA,ZrM,Wow,240,Wvs,WMQ,Weq,70338228,127682324,13889868,ZcK,(WR2),WeF,837768,Z8A,80102,8536096]⟩,⟨[Ya,Qc,Qh,Qb,Qe,Qg,Qs,Qa4,Qjx,QdN,Qgv,Qbp,Qd,Qca,Qr,QtD,QwD,JZ],[12,WcA,122054124,Wow,240,Wvs,WMQ,Weq,114194868,243175340,ZcK,(WR2),WeF,837768,Z8A,80102,ZrM,37507580]⟩,⟨[Ya,Qc,Qa,Qb,Qe,Qg,Qs,Qa4,Zi,Qjx,QdN,Qgv,Qbp,Qd,Qca,Qmt,Qbm,Qr],[36,45241092,94636132,1387984716,720,Vhf,17577630,Xsr,240306,303900864,652158540,278108904,(-51418143),28499580,2513304,35155260,10707544,1351734416]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Qa4,Zi,QdN,QA,QfH,Qgv,Quj,QWw],[12,WcA,WeF,34144384,ZrM,Wow,240,119917206428,X6c,228109904,Weq,10232927,(-74796264),56509354,44790934,ZcK,ZDY,837768]⟩,⟨[Ya,Qc,W2,Qh,Qa,Qb,Qe,Qi,Qs,Qt,Qa4,Zi,QdN,QA,QfH,Qgv,Yj,Wko],[12,WcA,WeF,34144384,ZrM,Wow,240,119917206428,X6c,228109904,Weq,22345700,(-74796264),56509354,44790934,ZcK,837768,ZDY]⟩,⟨[Ya,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qa4,Zi,QdN,QA,QfH,WpL,Qem,QbY],[6,WXL,39924700,48199671,Xr7,ZDY,120,59867193182,WV3,22644920,W9x,6524194,(-37398132),33967804,10969213,(-6893714),(-7540182),418884]⟩,⟨[Ya,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qa4,QfI,Zi,QdN,QA,QfH,WaC,QbY],[6,WXL,39924700,48199671,Xr7,ZDY,120,59867193182,WV3,22644920,W9x,7540182,5877726,(-37398132),33967804,10969213,(-6893714),418884]⟩,⟨[Ya,W2,Qh,Qa,Qb,Qf,Qe,Qi,Qs,Qt,Qa4,QfI,Zi,QdN,QA,QfH,QIc,QbY],[6,WXL,39924700,48199671,Xr7,ZDY,120,59867193182,WV3,22644920,W9x,646468,19665154,(-37398132),33967804,10969213,6893714,418884]⟩]
private theorem Ba:FQ.allOk 17 Br=true:=by decide +kernel
private abbrev Bs:List FQ.C:=[⟨[Ya,Qc,Qh,Qa,Qj,QB,Qb,Qf,Qe,Qi,Qs,Qa4,Zi,QhY,QU,Qd,WFV,Ym,Q2K],[20,Z4r,206210420,55459142,6616424,XlH,713971350,57131270,400,Xrn,XD2,Xno,283084619,Z6P,133750886,Z0P,WML,1396280,WML]⟩,⟨[Ya,Qc,Qh,Qp,Qb,Qf,Qe,Qdb,Qi,Qs,Qt,Zi,QhY,Qy,Qd,WFV,Ym,Qjc],[6,7540182,Xas,12197052,197052826,34277960,120,W9x,59922313030,WV3,77764768,24451035,48708460,34277158,WXL,W6N,418884,W6N]⟩,⟨[Ya,Qc,Qh,Qa,Qj,QB,Qb,Qf,Qe,Qi,Qs,Qa4,Zi,QhY,QU,ZeB,Qyo,Qk0,Q2K],[20,Z4r,206210420,55459142,6616424,XlH,713971350,57131270,400,Xrn,XD2,Xno,268454342,Z6P,133750886,WML,Z0P,1396280,WML]⟩,⟨[Ya,Qc,Qh,Qp,Qb,Qf,Qe,Qdb,Qi,Qs,Qt,Zi,QhY,Qy,ZeB,Qyo,Qk0,Qjc],[6,7540182,Xas,12197052,197052826,34277960,120,W9x,59922313030,WV3,77764768,17233382,48708460,34277158,W6N,WXL,418884,W6N]⟩,⟨[Ya,Qc,Qh,Qa,Qj,QB,Qb,Qf,Qe,Qi,Qs,Qa4,Zi,QhY,QU,QGE,WPU,QDQ,Q2K],[20,Z4r,206210420,55459142,6616424,XlH,713971350,57131270,400,Xrn,XD2,Xno,222157865,Z6P,133750886,Z0P,41633617,1396280,WML]⟩,⟨[Ya,Qc,Qh,Qb,Qe,ZR,Qdb,Qi,Qs,Qa4,Zi,QhY,Qy,QGE,WPU,QDQ,Qjc,Qr,WqG],[2,ZmM,20621042,77110262,40,4065684,8400360,WUy,Xdf,4065684,11597943,61940100,(-11426254),Zkv,16532205,139628,18115515,75691220,34277960]⟩,⟨[Ya,Qc,Qh,Qp,Qb,Qf,Qe,Qdb,Qi,Qs,QhY,Qy,QGE,WPU,QDQ,Qjc,Qr,QtD],[6,7540182,Xas,12197052,197052826,34277960,120,W9x,Wvs,WV3,48708460,34277158,WXL,15318655,418884,W6N,77764768,515869]⟩,⟨[Ya,Qc,Qh,Qp,Qb,Qf,Qe,Qg,Qa4,Zi,QhY,Qy,WPU,Qyo,QDQ,Qjc,QY,QbL,QD],[6,7540182,Xas,12197052,197052826,34277960,120,WV3,W9x,37914001,198300988,34277158,WML,WXL,418884,WML,77764768,W9x,WMQ]⟩,⟨[Ya,Qh,Qa,Qb,Qf,Qe,Qdb,Q6,Qi,Qs,Qa4,QfI,Zi,QU,Ww,QGE,Wxe,Ye,Q2K],[2,13109822,12726313,71397135,5713127,40,3340244,7511220,WUy,Xdf,9125800,ZmM,15551596,8754793,8909770,Zkv,10243034,139628,2281450]⟩,⟨[Ya,Qh,Qb,Qf,Qe,Qdb,Qi,Qs,Qt,QfI,Zi,Qq,Qy,QGE,Wxe,Ye,Qjc,Vui],[6,74060178,197052826,34277960,120,W9x,59922313030,WV3,77764768,7540182,5124223,12197052,34277158,WXL,3351702,418884,W6N,13224235]⟩,⟨[Ya,Qh,Qa,Qb,Qf,Qe,Qdb,Qi,Qs,Qt,Zi,QU,Ww,Wxe,Ye,QRW,Quh,Qem],[6,Xas,10801539,Xr7,ZDY,120,W9x,59854235742,WV3,9687480,4190100,Z1s,40137170,3351702,418884,WXL,2094420,(-7540182)]⟩,⟨[Ya,Qa,Qw,Qb,Qe,Qdb,Q6,Qi,Qs,QfI,Zi,Qy,Ye,Qjc,QRW,WaC,Qr,XN],[1,15384533,7106854,38555131,20,6233022,10310521,9974091377,4987533956,1256697,270,(WSa),69814,349070,791655,(-558617),37845610,17138980]⟩,⟨[Ya,Qh,Qa,Qj,Qf,Qe,Qi,Qs,QfI,Zi,QU,Ye,QRW,Quh,WaC,Qad,WP,Yp],[2,20621042,42463019,46635016,5713127,40,WUy,Xdf,ZmM,540,24868432,139628,Zkv,698140,(-1117234),WML,71397135,ZYO]⟩,⟨[Ya,Qh,Qa,Qf,Qe,Qdb,Qi,Qs,QfI,Zi,QU,Ye,QRW,Quh,WaC,Qr,WP,Yq],[6,Xas,184855774,ZDY,120,WML,Wvs,WV3,7540182,1620,Z1s,418884,WXL,2094420,(-3351702),89961820,Xr7,W6N]⟩,⟨[Ya,Qh,Qb,Qf,Qe,Qdb,Q6,Qi,Qs,QfI,Zi,Qy,Ye,QRW,Quh,WaC,Qr,Qa3],[3,10862978,112496472,17138980,60,18699066,W6N,29922274131,14962601868,3770091,810,Z1s,209442,2374965,1047210,(-1675851),44980910,13970059]⟩,⟨[Ya,Qh,Qa,Qb,Qf,Qe,Qg,Qa4,QfI,Zi,Qy,Ye,QRW,Quh,WaC,QY,QbL,QD,QaB],[3,30931563,51368191,98526413,17138980,60,14962601868,18699066,3770091,810,Z1s,209442,2374965,1047210,(-1675851),44980910,18699066,2929605,WML]⟩,⟨[Ya,Qh,Qa,Qb,Qf,Qe,Qdb,Qi,Qs,Qt,QfI,Zi,QU,Ww,Ye,QRW,Quh,QIc],[6,Xas,10801539,Xr7,ZDY,120,W9x,59854235742,WV3,9687480,4188480,6705024,Z1s,40137170,418884,WXL,2094420,3351702]⟩]
private theorem J8:FQ.allOk 18 Bs=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperF1280x66 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨31351801,15676026,-24569925,5618007,6667555,-12284962,-2095471,0,2143674,16400447,0,5000000000,-4903215,20,332640,0,119090⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have h7:=h.q.hc
  have h8:=h.q.hi
  have h9:=h.bi
  have i0:=h.cz
  have i1:=h.q.hL
  have i2:=h.pay.pole.1
  have i4:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact jnp13 BC 0 h7 h8 h.q.hv.1 h9 i0 un ut ezr erz kz t0 l0 y0
  ·exact jnp14 Bd 0 h7 i1 h.q.he.1 h8 h.q.hr h9 i0 un ut hmin ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases splitMultiple53 hwke (by decide) (-1) with I|I
   ·exact jLb fun A=>FQ.f5 BB 0 h.q.hv.1 ez kwz I
   ·rcases h.neg hz with F|⟨F,j⟩
    ·rcases h.vCases with O|⟨O,s,f3,d2,g0,c6⟩
     ·rcases h.zeros60 with ⟨Q,a2⟩|⟨Q,a2⟩|⟨Q,a2,b2,b9⟩|⟨Q,a2,b2,b9⟩|⟨Q,a2,b2,b9⟩|⟨Q,a2,b2,b9⟩|⟨Q,a2,b2,b9⟩;exact jnp14 Bd 1 h7 i1 i4 h8 h9 h.so i0 uk hmin tf y0 I O Q;rcases splitGap53 (remAeps73 a) (by decide) (0) with W|W;exact jnp16 J4 0 h7 i1 h8 h9 h.so i0 i2 ut ay hmin tf y0 I O a2 W;rcases step53 w (0) with U|U;exact jnp14 Bd 2 h7 i1 h8 h9 h.so i0 i2 ut hmin tf y0 I O U;exact jnp14 Bd 3 h7 i1 i4 h8 h.q.hv.1 h9 h.so i0 i2 ut hmin tf y0 U;exact jnp15 J7 0 h7 i1 i4 h8 h9 h.so i0 i2 ut hmin tf y0 O a2 b2;exact jnp15 J7 0 h7 i1 i4 h8 h9 h.so i0 i2 ut hmin tf y0 O a2 b2;exact jnp15 J7 0 h7 i1 i4 h8 h9 h.so i0 i2 ut hmin tf y0 O a2 b2;exact jnp15 J7 0 h7 i1 i4 h8 h9 h.so i0 i2 ut hmin tf y0 O a2 b2;exact jnp15 J7 0 h7 i1 i4 h8 h9 h.so i0 i2 ut hmin tf y0 O a2 b2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
      exact jnp14 Bd 4 h7 i1 h8 h9 i0 i2 hmin tf y0 F O d2 c6 ve
    ·rcases h.vCases with O|⟨O,s,f3,d2,g0,c6⟩
     ·exact jnp14 Bd 5 h7 i1 h8 h9 i0 un ut hmin tf kwz y0 I F O
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
      rcases splitMultiple53 hwke (by decide) (0) with Q|Q;exact jLb fun A=>FQ.f4 Bg 0 j O ve Q;exact jnp14 Bd 6 h7 i1 h.q.he.1 h8 h9 i0 i2 hmin tf y0 F O c6 Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨a7,a1⟩|⟨a7,a1⟩;rcases hf with I|I;rcases more (by omega) with F|F;exact jnp16 J4 1 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie a1 I F;exact jnp15 J7 1 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv hmin hg ie a7 a1 F;rcases more (by omega) with F|F;exact jnp16 J4 2 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie a7 a1 F;exact jnp15 J7 1 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv hmin hg ie a7 a1 F;exact jnp15 J7 2 h.q.hL h.q.hi h.bi h.so h.cz un ut uv cm hmin ie gr her a7 a1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have h7:=h.bi
  have h8:=h.so
  have h9:=h.cz
  have i0:=h.q.hc
  have i1:=h.q.hi
  have i2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with J|J
  ·specialize eqn J
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨D,K⟩|⟨D,K,N,B⟩|⟨D,K,N,B⟩|⟨D,K,N⟩;rcases nu with I|I;exact jnp17 J5 0 i0 i1 h7 h8 h9 un ut uv av hmin hg ie hk hL D K I;exact jnp16 J4 3 i0 i1 h7 h8 h9 un ut uv hmin hg ie hk hL D K I;rcases nu with I|I;exact jnp17 J5 1 i0 i1 h7 h8 h9 un ut uv av hmin hg ie hk D K B I;exact jnp16 J4 4 i0 i1 h7 h8 h9 un ut uv hmin hg ie hk D K B I;rcases nu with I|I;exact jnp17 J5 2 i0 i1 h7 h8 h9 un ut uv av hmin hg ie hk lmu D B I;rcases splitGap53 h.q.hp (by decide) (31) with F|F;exact jnp16 J4 5 i0 i2 h7 h8 h9 un ut hmin hg ie hk lmu D B I F;rcases splitMultiple53 h.hd (by decide) (8) with O|O;exact jnp15 J7 3 i0 i1 h7 h8 h9 un ut uv ie hk J K B F O;rcases splitGap53 h.q.hp (by decide) (35) with Q|Q;exact jnp16 J4 6 i0 i2 h7 h8 h9 un ut hg ie hk lmu D B I O Q;rcases splitMultiple53 h.hd (by decide) (9) with W|W;exact jnp15 J7 4 i0 i1 h7 h8 h9 un ut uv ie hk J K B Q W;rcases splitGap53 h.q.hp (by decide) (39) with U|U;exact jnp16 J4 7 i0 i2 h7 h8 h9 un ut hg ie hk lmu D B I W U;rcases splitMultiple53 h.hd (by decide) (10) with V|V;exact jnp15 J7 5 i0 i1 h7 h8 h9 un ut uv ie hk J K B U V;rcases splitGap53 h.q.hp (by decide) (43) with l|l;exact jnp16 J4 8 i0 i2 h7 h8 h9 un ut hg ie hk lmu D B I V l;rcases splitMultiple53 h.hd (by decide) (11) with a3|a3;exact jnp15 J7 6 i0 i1 h7 h8 h9 un ut uv ie hk J K B l a3;rcases splitGap53 h.q.hp (by decide) (47) with a0|a0;exact jnp16 J4 9 i0 i2 h7 h8 h9 un ut hg ie hk lmu D B I a3 a0;rcases splitMultiple53 h.hd (by decide) (12) with a9|a9;exact jnp15 J7 7 i0 i1 h7 h8 h9 un ut uv ie hk J K B a0 a9;rcases splitGap53 h.q.hp (by decide) (51) with c1|c1;exact jnp16 J4 10 i0 i2 h7 h8 h9 un ut hg ie hk lmu D B I a9 c1;rcases splitMultiple53 h.hd (by decide) (13) with b1|b1;exact jnp15 J7 8 i0 i1 h7 h8 h9 un ut uv ie hk J K B c1 b1;exact jnp16 J4 11 i0 i1 h7 h8 h9 un ut uv hg ie hk lmu D B I b1;exact jnp15 J7 9 i0 h.q.he.1 i1 h.q.hs h7 h8 h9 un ut hmin hk rv J D N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with I|I;exact jnp17 J5 3 i1 h.q.ha h7 h8 h9 un ut av cm hmin ie hs rv lmu J y I;rcases nearDiv53 nuq with F|⟨F,j⟩;exact jnp16 J4 12 i1 h7 h8 h9 un ut uv cm hmin ie hk lmu J y I F;rcases h.bucket hg with O|⟨O,s⟩|⟨O,s⟩|⟨O,s⟩;exact jLb fun A=>FQ.f2 Bf 0 hmin J O;exact jnp16 J4 13 h.q.he.1 i1 h7 h8 h9 un ut hmin ie hk rv J y I F s;exact jnp16 J4 14 h.q.he.1 i1 h7 h8 h9 un ut cm hmin ie hk rv y I F O;exact jnp16 J4 15 h.q.he.1 i1 h7 h8 h9 un ut cm hmin ie hk rv y I F s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have h7:=h.cz
  have h8:=h.q.hi
  have h9:=h.bi
  have i0:=h.q.hc
  have i2:=h.q.hL
  have i4:=h.pay.pole.1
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
  rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩
  ·specialize one J
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨D,K,N,B⟩|⟨D,K,N⟩|⟨D,K,N⟩|⟨D,K⟩|⟨D,K,N,B⟩|⟨D,K,N⟩|⟨D,K,N,_⟩|⟨D,K⟩
   ·exact jLb fun A=>FQ.f9 J9 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq D
   ·exact jLb fun A=>FQ.f9 J9 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq D
   ·exact jnp16 J4 16 i0 h.q.hv.1 h.so h7 un ut av hmin hg ie la hw high.eq D K N
   ·exact jnp16 J4 17 i0 i2 h8 h9 h.so h7 un ut uv av hmin hg ie high.eq D K
   ·exact jnp16 J4 18 i0 h8 h9 h.so h7 un ut uv av hmin hg ie high.eq D K B
   ·exact jnp16 J4 19 i0 i2 h8 h9 h.so h7 un ut uv av hmin hg ie high.eq D N
   ·rcases h.mains60 high with ⟨I,S⟩|⟨I,S,o,a8⟩|⟨I,S,o,a8⟩|⟨I,S,o,a8,c0⟩|⟨I,S,o,a8,c0⟩;exact jnp16 J4 20 i0 h8 h9 h7 uv av hmin ie lm high.eq high.w2 J D K N I;exact jnp16 J4 21 i0 h.q.he.1 h8 h9 h7 i4 ut hmin ie high.eq high.w2 J D K N S;rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;exact jnp16 J4 22 i0 h8 h.q.ha h9 h7 i4 ut hmin lm high.eq J D K N S F;exact jLb fun A=>FQ.f6 Bb 0 h.q.he.2 h8 high.w2 o F j;exact jnp16 J4 23 i0 h8 h9 h7 i4 ut hmin ie lm high.eq J D K N S o;exact jnp16 J4 23 i0 h8 h9 h7 i4 ut hmin ie lm high.eq J D K N S o
   ·rcases se J D with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact jnp16 J4 24 i0 i2 h8 h9 h7 un ut hmin ie lm high.eq high.w2 high.w5 J D y7
    ·exact jnp16 J4 25 i0 i2 h8 h9 h7 un ut hmin ie lm high.eq high.w2 high.w5 J K ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp16 J4 26 i2 h.q.he.1 h8 h9 h.so h7 un ut av hmin ie high.eq high.w2 J a5 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp16 J4 27 i2 h.q.he.1 h8 h9 h.so h7 un ut av cm hmin ie high.eq high.w2 J y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp16 J4 28 i2 h.q.he.1 h8 h9 h.so h7 un ut av hmin ie high.eq high.w2 J a5 y
theorem planF128gapx66 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨67103848,28548717,-37845610,5713127,24868432,-10310571,-11425853,-6233022,1256697,50,0,5000000000,-5260980,20,791655,0,69814⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.vCases with I|⟨I,S,o,a8,c0,c7⟩
   ·exact jnp15 J7 10 h.q.hc h.q.hs h.bi h.so h.cz h.oddLimit re un ut erz t0 l0 y0 I
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
    exact jnp15 J7 11 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ya kz l0 y0 I S c7 ve vr vw
  ·rcases h.vCases with I|⟨I,S,o,a8,c0,c7⟩
   ·exact jnp16 J4 29 h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.oddLimit un ut hmin ez erz t0 y0 I
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
    exact jnp16 J4 30 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ya hmin t0 y0 I S c7 ve vr vw
  ·have tf:4*(k-r+w)≤ -H:=by omega
   exact jnp16 J4 31 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.oddLimit un ut hmin ez kz kwz tf y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨a7,a1⟩|⟨a7,a1⟩;exact jnp17 J5 4 h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut uv cm hmin gr her a7 a1;rcases hf with I|I;exact jnp17 J5 5 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.oddLimit un ut uv hmin hg ef hw a1 I;exact jnp17 J5 6 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya hmin hg ef her hw a1 I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have h7:=h.cz
  have h8:=h.q.he.2
  have h9:=h.so
  have i0:=h.bi
  have i1:=h.q.hc
  have i2:=h.q.hi
  have i3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with J|J
  ·specialize eqn J
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨D,K⟩|⟨D,K,N,B⟩|⟨D,K,N,B⟩|⟨D,K,N⟩
   ·rcases nu with I|I;exact jnp18 J8 0 i1 h8 i2 i3 h.q.ha i0 h9 h7 un ut ya hmin hg hs hL D K I;exact jnp18 J8 1 i1 h8 h.q.hv.2 i0 h9 h7 h.oddLimit un ut uv hmin hg hk hL D K I
   ·rcases nu with I|I;exact jnp18 J8 2 i1 h8 i2 i3 h.q.ha i0 h9 h7 un ut ya hmin hg hs D K B I;exact jnp18 J8 3 i1 h8 h.q.hv.2 i0 h9 h7 h.oddLimit un ut uv hmin hg hk D K B I
   ·rcases nu with I|I
    ·exact jnp18 J8 4 i1 h8 i2 i3 h.q.ha i0 h9 h7 un ut ya hmin hg hs lmu D B I
    ·rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩
     ·rcases step53 w (42) with O|O;exact jnp18 J8 5 i1 h8 i0 h7 h.limit h.oddLimit un ut ya hmin hg hk lmu D B I F O;rcases splitMultiple53 h.hd (by decide) (8) with Q|Q;exact jnp17 J5 7 i1 h8 i0 h9 h7 h.limit h.oddLimit un ut ya hk J K B F O Q;exact jnp18 J8 6 i1 h8 h.q.hv.2 i0 h9 h7 h.oddLimit un ut hg hk lmu D B I F Q
     ·have vr:=hv F
      exact jnp18 J8 7 i1 h8 h.q.hv.2 i0 h9 h7 h.pay.pole.1 ya hmin hg hk D K B I F j b4
   ·rcases h.vCases with I|⟨I,S,o,a8,c0,c7⟩
    ·rcases step53 w (0) with F|F;exact jnp17 J5 8 i1 i2 h.q.hr i0 h7 h.oddLimit re un ut hmin hk J D N I F;rcases step53 b (0) with O|O;rcases splitGap53 (remAeps73 a) (by decide) (1) with Q|Q;exact jnp17 J5 9 i1 h8 i2 i3 h9 h7 un ut hmin hk J D N F O Q;exact jnp17 J5 10 i1 h8 i2 h9 h7 h.oddLimit un ut hmin hs J D N I O Q;exact jnp17 J5 11 i1 h8 i0 h9 h7 h.oddLimit re un ut hmin hk J D N I O
    ·have vr:=hv I
     exact jnp17 J5 12 i1 h8 i2 i0 h9 h7 h.pay.pole.1 ya hmin hk J D N I S c7 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with I|I
   ·exact jnp18 J8 8 h8 i2 i0 h9 h7 h.oddLimit re un ut ya cm hmin hs rv lmu J y I
   ·rcases nearDiv53 nuq with F|⟨F,j⟩
    ·exact jnp18 J8 9 h8 i0 h9 h7 h.oddLimit un ut uv cm hmin ie hk lmu J y I F
    ·rcases h.bucket hg with O|⟨O,s⟩|⟨O,s⟩|⟨O,s⟩
     ·exact jLb fun A=>FQ.f2 Bf 0 hmin J O
     ·exact jnp18 J8 10 h8 i2 i0 h9 h7 h.oddLimit un ut uv hmin hs rv J y F j s
     ·rcases h.vCases with Q|⟨Q,a2,b2,b9,f0,c5⟩
      ·rcases step53 w (0) with W|W;exact jnp18 J8 11 i2 h.q.hr i0 h7 h.oddLimit re un ut cm hmin hk y I F O Q W;rcases step53 b (0) with U|U;rcases splitGap53 (remAeps73 a) (by decide) (1) with V|V;exact jnp18 J8 12 h8 i2 i3 h9 h7 un ut cm hmin hs y F j O W U V;exact jnp18 J8 13 h8 i2 h9 h7 h.oddLimit un ut cm hmin hs y F j O Q U V;exact jnp18 J8 14 h8 i0 h9 h7 h.oddLimit re un ut cm hmin hk y F j O Q U
      ·have vr:=hv Q
       exact jnp18 J8 15 h8 i2 i0 h9 h7 h.pay.pole.1 ya cm hmin hk y F j O Q a2 c5 vr
     ·exact jnp18 J8 16 h8 i2 i0 h9 h7 h.oddLimit un ut uv cm hmin hs rv y F j s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have h7:=h.cz
  have h8:=h.bi
  have h9:=h.q.hc
  have i0:=h.q.hi
  have i1:=h.q.he.2
  have i2:=h.pay.pole.1
  have i3:=h.q.hL
  have i4:=h.so
  have i5:=h.q.ha
  have i6:=h.q.hv.1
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
  rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩
  ·specialize one J
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨D,K,N,B⟩|⟨D,K,N⟩|⟨D,K,N⟩|⟨D,K⟩|⟨D,K,N,B⟩|⟨D,K,N⟩|⟨D,K,N,_⟩|⟨D,K⟩
   ·exact jLb fun A=>FQ.f9 J9 0 i6 h.q.hv.2 i5 h.b0 i4 hmin hg hw high.eq D
   ·exact jLb fun A=>FQ.f9 J9 1 i6 h.q.hv.2 i5 h.b0 i4 hmin hg hw high.eq D
   ·exact jnp17 J5 13 h9 i6 h.q.hv.2 i4 h7 un ut ya hmin hg ie la hw high.eq D K N
   ·exact jnp17 J5 14 h9 i3 i1 i0 i6 h8 i4 h7 un ut ya hmin hg la high.eq D K
   ·exact jnp17 J5 15 h9 i1 i0 i6 h8 i4 h7 un ut ya hmin hg la high.eq D K B
   ·rcases splitMultiple53 hkpe (by decide) (21) with I|I;rcases splitMultiple53 htri (by decide) (6) with F|F;exact jnp17 J5 16 h9 i3 i6 i5 h8 h7 un ut ya hmin hg la high.eq D N I F;exact jnp17 J5 17 h9 i3 h.q.he.1 h.b0 h8 i4 h7 un ut ya hmin hg ie D N I F;rcases splitMultiple53 h.hd (by decide) (8) with F|F;rcases splitGap53 (remAeps73 a) (by decide) (0) with O|O;exact jnp17 J5 18 h9 i3 i1 i0 h8 i4 h7 un ut uv high.eq J D N I F O;exact jnp17 J5 19 h9 i3 i1 i0 h8 i4 h7 un ut ya high.eq J D N I F O;rcases splitMultiple53 htri (by decide) (7) with O|O;exact jnp17 J5 20 h9 i3 i1 i0 i6 h8 h7 un ut ya hg la high.eq D N F O;rcases splitMultiple53 hkpe (by decide) (25) with Q|Q;rcases h.vCases with W|⟨W,a4,b6,c3,h0,g5⟩;rcases h.highCash64 high with ⟨U,a6⟩|U|⟨U,a6,b8,c4⟩|⟨U,a6,b8,c4⟩;exact jnp17 J5 21 h9 i3 i1 i0 h8 i4 h7 av ya hg high.eq D N O Q W U;rcases splitMultiple53 hgap (by decide) (22) with V|V;exact jnp17 J5 22 h9 i3 i0 h8 i4 h7 un ut ya hg high.eq D N O W U V;exact jLb fun A=>FQ.f7 Bc 0 h.q.he.1 high.eq J D O Q V;exact jnp17 J5 23 h9 i3 i1 i0 i6 h8 i4 h7 i2 ut ya hg high.eq D N F a6;exact jLb fun A=>FQ.f10 Bi 0 i1 i6 h.b0 i4 hg high.eq D F Q b8;rcases splitMultiple53 hgap (by decide) (21) with U|U;exact jnp17 J5 24 h9 i3 i0 h8 h7 i2 ya hg ie high.eq D N F W a4 g5 U;exact jLb fun A=>FQ.f7 Bc 1 i1 hg high.eq D Q a4 c3 U;rcases splitMultiple53 hrp (by decide) (-24) with W|W;rcases splitMultiple53 h.hd (by decide) (9) with U|U;exact jLb fun A=>FQ.f4 Bg 1 i1 J O W U;rcases splitMultiple53 htri (by decide) (8) with V|V;rcases splitMultiple53 hgap (by decide) (24) with l|l;exact jnp17 J5 25 h9 i3 i0 h8 i4 h7 un ut av ya hg high.eq D N U V l;exact jnp17 J5 26 h9 i3 i1 i0 i6 h8 h7 un ut ya hg la high.eq D N V l;rcases splitMultiple53 h.hd (by decide) (10) with l|l;rcases h.vCases with a3|⟨a3,g6,h1,g7,h2,h3⟩;rcases h.highCash64 high with ⟨a0,c8⟩|a0|⟨a0,c8,d3,g1⟩|⟨a0,c8,d3,g1⟩;exact jnp17 J5 27 h9 i3 i1 i0 h8 i4 h7 av ya high.eq J D N V l a3 a0;exact jnp17 J5 28 h9 i3 i0 h8 h7 un ut ya high.eq J D N W V l a3 a0;exact jnp17 J5 29 h9 i3 i1 i6 h8 i4 h7 i2 ut ya high.eq J D N W l c8;exact jLb fun A=>FQ.f10 Bi 1 i1 i6 h.b0 i4 hg high.eq D W d3;exact jLb fun A=>FQ.f7 Bc 2 i1 hg high.eq D W l g6 g7;rcases splitMultiple53 hgap (by decide) (26) with a3|a3;rcases h.vCases with a0|⟨a0,c8,d3,g1,h5,g8⟩;exact jnp17 J5 30 h9 i3 i1 i0 h8 i4 h7 un ut ya hg high.eq D N l a3 a0;exact jnp17 J5 31 h9 i3 i0 h8 h7 i2 ya hg ie high.eq D N l a3 a0 c8 g8;rcases splitMultiple53 h.hd (by decide) (11) with a0|a0;exact jLb fun A=>FQ.f6 Bb 1 i1 high.eq J V a3 a0;rcases splitGap53 (remAeps73 a) (by decide) (0) with a9|a9;exact jnp17 J6 0 h9 i3 i1 i0 i6 i5 h8 h7 un ut hg la high.eq D N a0 a9;exact jnp17 J6 1 h9 i3 i1 i0 i6 h8 i4 h7 un ut ya hg high.eq D N a0 a9;rcases h.vCases with U|⟨U,a6,b8,c4,h6,g2⟩;exact jnp17 J6 2 h9 i3 i1 i0 h8 i4 h7 un ut ya hg high.eq D N Q W U;rcases splitMultiple53 h.hd (by decide) (9) with V|V;exact jnp17 J6 3 h9 i3 i1 i0 h8 h7 i2 ya high.eq J D N Q U a6 g2 V;exact jnp17 J6 4 h9 i3 i0 h8 h7 i2 ya hg ie high.eq D N W U a6 g2 V
   ·rcases h.mains60 high with ⟨I,S⟩|⟨I,S,o,a8⟩|⟨I,S,o,a8⟩|⟨I,S,o,a8,c0⟩|⟨I,S,o,a8,c0⟩
    ·exact jnp17 J6 5 h9 i1 i0 h.q.hv.2 h8 h7 uv ya hmin high.eq high.w2 high.w5 J D K N I
    ·rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;rcases splitMultiple53 hgap (by decide) (21) with O|O;exact jnp17 J6 6 h9 i0 h8 h7 i2 ut ya hmin high.eq J D K N S o F O;rcases splitMultiple53 hkpe (by decide) (27) with Q|Q;exact jnp17 J6 7 h9 i6 i5 h8 h7 i2 ut ya high.eq high.w2 J D K N o O Q;rcases splitMultiple53 h.hd (by decide) (8) with W|W;exact jLb fun A=>FQ.f6 Bb 2 i1 D O Q W;rcases splitMultiple53 hkpe (by decide) (30) with U|U;exact jnp17 J6 8 h9 h.q.he.1 i0 i6 h8 h7 i2 ut ya high.eq high.w2 J D K N W U;rcases splitMultiple53 h.hd (by decide) (9) with V|V;exact jnp17 J6 9 h9 i0 h8 h7 i2 ut ya high.eq J D K N S o F U V;rcases step53 e (0) with l|l;exact jnp17 J6 10 h9 i0 h8 h7 i2 ut ya high.eq high.w2 J D K N S F V l;exact jnp17 J6 11 h9 i5 h8 h7 i2 ut ya high.eq high.w2 J D K N o F V l;exact jnp17 J6 12 h9 i1 i0 h8 h7 i2 ya hmin high.eq high.w2 J D K N F j b4
    ·rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩
     ·rcases step53 r (85) with O|O
      ·exact jLb fun A=>FQ.f7 Bc 3 i1 i5 hmin hg lm S F O
      ·rcases splitMultiple53 h.hd (by decide) (8) with Q|Q
       ·rcases splitMultiple53 hgap (by decide) (21) with W|W;rcases h.highCash64 high with ⟨U,a6⟩|U|⟨U,a6,b8,c4⟩|⟨U,a6,b8,c4⟩;exact jLb fun A=>FQ.f1 Be 0 I U;exact jLb fun A=>FQ.f8 Bh 0 i0 hmin hg high.eq S o F W U;exact jnp17 J6 13 h9 i0 h8 h7 i2 ut ya hmin high.eq J D K N S F a6 b8;rcases splitGap53 (remAeps73 a) (by decide) (1) with V|V;exact jnp17 J6 14 h9 i0 h8 h7 i2 ut hmin lm high.eq J D K N S F W V;exact jnp17 J6 15 h9 i0 h8 h7 i2 ut ya hmin high.eq high.w5 J D K N S F V;exact jLb fun A=>FQ.f6 Bb 3 i1 high.eq J O Q W
       ·rcases splitMultiple53 hrp (by decide) (-25) with W|W;rcases splitMultiple53 h.hd (by decide) (9) with U|U;exact jLb fun A=>FQ.f8 Bh 1 i1 i5 lm high.eq high.w2 J S W U;rcases splitMultiple53 hgre (by decide) (1) with V|V;rcases step53 k (133) with l|l;exact jLb fun A=>FQ.f9 J9 2 i1 lm high.eq J D S F U l;rcases splitMultiple53 h.hd (by decide) (10) with a3|a3;exact jnp17 J6 16 h9 i1 i0 i5 h8 h7 i2 ut ya high.eq J D K N F l a3;rcases splitMultiple53 hgap (by decide) (29) with a0|a0;exact jnp17 J6 17 h9 i0 h8 h7 i2 ut ya lm high.eq high.w5 J D K N F a3 a0;rcases splitMultiple53 h.hd (by decide) (11) with a9|a9;exact jLb fun A=>FQ.f6 Bb 4 high.eq J V a0 a9;rcases splitMultiple53 hrp (by decide) (-33) with c1|c1;rcases splitMultiple53 hkpe (by decide) (41) with b1|b1;exact jLb fun A=>FQ.f9 J9 3 i5 lm high.eq high.w2 J D S V c1 b1;rcases splitMultiple53 h.hd (by decide) (12) with c2|c2;exact jLb fun A=>FQ.f7 Bc 4 i1 high.eq D c1 b1 c2;rcases step53 k (173) with d4|d4;exact jLb fun A=>FQ.f9 J9 4 i1 lm high.eq J D S F c2 d4;rcases splitMultiple53 h.hd (by decide) (13) with d5|d5;exact jnp17 J6 18 h9 i1 i0 i5 h8 h7 i2 ut ya high.eq J D K N F d4 d5;rcases splitMultiple53 hkpe (by decide) (47) with d6|d6;exact jLb fun A=>FQ.f9 J9 5 i0 i5 lm high.eq J D S F d5 d6;rcases splitMultiple53 h.hd (by decide) (14) with d7|d7;exact jnp17 J6 19 h9 i1 i0 h8 h7 i2 ut ya lm high.w5 J D K N F d6 d7;rcases splitMultiple53 hrp (by decide) (-41) with c9|c9;rcases splitMultiple53 hkpe (by decide) (51) with d8|d8;exact jLb fun A=>FQ.f9 J9 6 i5 lm high.eq high.w2 J D S V c9 d8;rcases splitMultiple53 h.hd (by decide) (15) with d9|d9;exact jLb fun A=>FQ.f7 Bc 5 i1 high.eq D c9 d8 d9;rcases step53 w (341) with e0|e0;exact jnp17 J6 20 h9 i1 i0 i5 h8 h7 i2 ut ya hg high.eq D K N F d9 e0;rcases splitMultiple53 h.hd (by decide) (16) with e1|e1;exact jnp17 J6 21 h9 i1 i0 h8 h7 i2 ut ya lm high.eq J D K N F e0 e1;rcases splitMultiple53 hrp (by decide) (-46) with e2|e2;rcases splitMultiple53 h.hd (by decide) (17) with e3|e3;exact jLb fun A=>FQ.f6 Bb 5 high.eq J V e2 e3;rcases splitMultiple53 hrp (by decide) (-49) with d0|d0;rcases splitMultiple53 hkpe (by decide) (61) with e4|e4;exact jLb fun A=>FQ.f9 J9 7 i5 lm high.eq high.w2 J D S V d0 e4;rcases splitMultiple53 h.hd (by decide) (18) with e5|e5;exact jLb fun A=>FQ.f7 Bc 6 i1 high.eq D d0 e4 e5;rcases step53 k (253) with e6|e6;exact jLb fun A=>FQ.f9 J9 8 i1 lm high.eq J D S F e5 e6;rcases splitMultiple53 h.hd (by decide) (19) with e7|e7;exact jnp17 J6 22 h9 i1 i0 h8 h7 i2 ut ya high.eq J D K N F V e6 e7;rcases splitMultiple53 hkpe (by decide) (67) with e8|e8;exact jLb fun A=>FQ.f9 J9 9 i0 i5 lm high.eq J D S F e7 e8;rcases splitMultiple53 h.hd (by decide) (20) with e9|e9;exact jnp17 J6 23 h9 i1 i0 h8 h7 i2 ut ya lm high.w5 J D K N F e8 e9;exact jnp17 J6 24 h9 i1 i0 h8 h7 i2 ut ya lm high.eq J D K N F V e9;exact jnp17 J6 25 h9 i1 i0 h8 h7 i2 ut ya lm high.eq J D K N F e3 d0;exact jnp17 J6 26 h9 i0 h8 h7 i2 ut ya lm high.eq high.w5 J D K N F e1 e2;exact jnp17 J6 27 h9 i1 i0 h8 h7 i2 ut ya lm high.eq J D K N F d7 c9;rcases h.highCash64 high with ⟨b1,d1⟩|b1|⟨b1,d1,g3,g9⟩|⟨b1,d1,g3,g9⟩;exact jLb fun A=>FQ.f1 Be 0 I b1;exact jnp17 J6 28 h9 i0 h8 h7 i2 ut ya hg high.eq D K N S F a9 c1 b1;exact jnp17 J6 29 h9 i0 h8 h7 i2 ut ya high.eq J D K N S F a9 d1 g3;rcases splitMultiple53 htri (by decide) (1) with c2|c2;exact jnp17 J6 30 h9 i1 h8 h7 i2 ut ya lm high.eq J D K N F a9 d1 c2;exact jnp17 J6 31 h9 i0 h8 h7 i2 ut ya lm high.eq high.w5 J D K N F a9 c2;exact jLb fun A=>FQ.f7 Bc 7 i1 i5 lm high.eq high.w2 S V;rcases h.highCash64 high with ⟨U,a6⟩|U|⟨U,a6,b8,c4⟩|⟨U,a6,b8,c4⟩;exact jLb fun A=>FQ.f1 Be 0 I U;exact jnp17 Ba 0 h9 i0 h8 h7 i2 ut ya hg high.eq D K N S F Q W U;exact jnp17 Ba 1 h9 i0 h8 h7 i2 ut ya high.eq J D K N S F Q a6 b8;rcases splitMultiple53 hgre (by decide) (-1) with V|V;exact jnp17 Ba 2 h9 i0 h8 h7 i2 ut ya lm high.eq high.w5 J D K N F Q V;exact jnp17 Ba 3 h9 i1 h8 h7 i2 ut ya lm high.eq J D K N F Q a6 V
     ·exact jLb fun A=>FQ.f6 Bb 0 i1 i0 high.w2 o F j
    ·rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;exact jnp17 Ba 4 h9 i0 h8 h7 i2 ut ya hmin lm high.eq J D K N S o F;exact jLb fun A=>FQ.f6 Bb 6 ie high.w2 S F j
    ·rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;exact jnp17 Ba 4 h9 i0 h8 h7 i2 ut ya hmin lm high.eq J D K N S o F;exact jLb fun A=>FQ.f6 Bb 6 ie high.w2 S F j
   ·rcases se J D with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact jnp17 Ba 5 h9 i3 i1 i0 h8 h7 un ut uv ya hmin high.eq high.w2 high.w5 J D y7
    ·exact jnp17 Ba 6 h9 i3 i1 i0 h8 h7 un ut uv ya hmin high.eq high.w2 high.w5 J K ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp17 Ba 7 i3 i1 i0 h8 i4 h7 un ut uv ya hmin high.eq high.w2 high.w5 J a5 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp17 Ba 8 i3 i1 i0 h8 i4 h7 un ut uv ya cm hmin high.eq high.w2 high.w5 J y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp17 Ba 9 i3 i1 i0 h8 i4 h7 un ut uv ya cm hmin high.eq high.w2 high.w5 a5 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchF128Cert0x66
