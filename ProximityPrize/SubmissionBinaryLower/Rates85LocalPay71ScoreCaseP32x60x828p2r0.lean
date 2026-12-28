import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71ScoreCaseP32x60x828p2r0
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgp:Rules53 .p 32 ⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.pay.pole.1
  have y:=h.q.hL
  have o:=h.q.hX
  have u7:=h.q.hv.1
  have u8:=h.q.he.2
  have u9:=h.q.hi
  have v2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,j,t,d⟩|⟨l,j,t,d,v8⟩|⟨l,j⟩|⟨l,j,t⟩|⟨l,j⟩|⟨l,j,t⟩|⟨l,j,t⟩|⟨l,j⟩
  ·rcases h.ucJ with ⟨u0,u1⟩|⟨u0,u1⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩
   ·linarith only[ζ,m,h.bi,h.so,h.cz,re,un,ez,ezr,erz,l,j,t,d,u0]
   ·obtain s|s:=step53 r 0
    ·obtain x|x:=step53 k (-1);linarith only[ζ,m,h.q.he.1,u7,h.q.hr,h.so,h.cz,n,ut,ez,l,j,t,d,x];linarith only[ζ,m,u9,h.bi,h.cz,n,re,un,ezr,l,j,t,d,s,x]
    ·rcases h.vCases with x|⟨x,v5,y1,y2,y3,v9⟩
     ·obtain u3|u3:=ubS (ubj a) (by decide) 0;linarith only[ζ,m,h.bi,h.cz,n,ut,ay,ez,erz,l,j,t,d,u1,s,x,u3];obtain v1|v1:=step53 e 0;linarith only[ζ,m,v2,h.bi,h.so,h.cz,n,ut,l,j,t,d,s,x,v1];linarith only[ζ,m,u7,h.bi,h.cz,n,ut,ez,erz,l,j,t,d,s,v1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
      linarith only[ζ,m,u9,h.bi,h.cz,n,l,j,t,d,u1,x,v5,v9,ve,vr]
   ·linarith only[ζ,m,h.bi,h.so,h.cz,n,ut,ez,ezr,erz,l,j,t,d,u1,u4]
   ·linarith only[ζ,m,h.bi,h.so,h.cz,n,ut,ez,ezr,erz,l,j,t,d,u1,u4]
   ·linarith only[ζ,m,h.bi,h.so,h.cz,n,ut,ez,ezr,erz,l,j,t,d,u1,u4]
   ·linarith only[ζ,m,h.bi,h.so,h.cz,n,ut,ez,ezr,erz,l,j,t,d,u1,u4]
   ·linarith only[ζ,m,h.bi,h.so,h.cz,n,ut,ez,ezr,erz,l,j,t,d,u1,u4]
  ·linarith only[ζ,m,u7,h.bi,h.so,un,ut,ez,ezr,erz,l,j,t,d,v8]
  ·linarith only[ζ,m,y,o,u7,v2,h.q.hr,h.bi,h.cz,un,ut,ez,erz,l,j]
  ·linarith only[ζ,m,y,o,u7,v2,h.q.hr,h.bi,un,ut,ez,erz,l,j,t]
  ·linarith only[ζ,m,y,o,u7,v2,h.q.hr,h.bi,h.cz,un,ut,ez,erz,l,j]
  ·linarith only[ζ,m,y,u8,u9,h.bi,h.so,h.cz,un,ut,ez,kwz,l,j,t]
  ·linarith only[ζ,m,y,o,u8,u9,h.bi,h.so,un,ut,ez,kwz,l,j,t]
  ·obtain u0|u0:=h.byR74 7
   ·linarith only[u7,ez,kwz,l,u0]
   ·rcases h.vCases with s|⟨s,y4,y5,y0,y6,v7⟩
    ·obtain x|x:=ubV hb0 (by decide) (-3);linarith only[ζ,m,y,o,u8,h.bi,h.so,h.cz,un,ut,ez,kwz,j,s,x];rcases h.ucJ with ⟨u3,u2⟩|⟨u3,u2⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩;linarith only[ζ,m,y,o,u8,h.bi,h.so,h.cz,uk,ez,j,u0,s,x,u3];obtain v1|v1:=ubS (ubj a) (by decide) 0;obtain u6|u6:=step53 r 16;obtain v0|v0:=step53 k (-1);linarith only[ζ,m,y,o,h.q.he.1,u7,v2,h.so,h.cz,n,ut,j,u0,x,v0];linarith only[ζ,m,y,o,u9,h.bi,h.cz,n,ut,l,j,u0,s,u6,v0];linarith only[ζ,m,y,o,u9,h.bi,h.cz,n,ut,ay,ez,j,s,x,u2,v1,u6];obtain u6|u6:=step53 w 0;linarith only[ζ,m,y,o,u9,h.bi,h.cz,n,ut,kwz,j,u0,s,x,u6];obtain v0|v0:=step53 k 0;obtain v6|v6:=step53 e 0;linarith only[ζ,m,y,o,u7,v2,h.bi,h.so,h.cz,n,ut,l,j,u6,v6];linarith only[u7,h.b0,h.so,ez,u6,v0,v6];linarith only[ζ,m,y,o,u8,u9,h.bi,h.cz,n,ut,l,j,s,u6,v0];linarith only[ζ,m,y,o,u8,h.bi,h.so,h.cz,n,ut,ez,l,j,s,u2,u5];linarith only[ζ,m,y,o,u8,h.bi,h.so,h.cz,n,ut,ez,l,j,s,u2,u5];linarith only[ζ,m,y,o,u8,h.bi,h.so,h.cz,n,ut,ez,l,j,s,u2,u5];linarith only[ζ,m,y,o,u8,h.bi,h.so,h.cz,n,ut,ez,l,j,s,u2,u5];linarith only[ζ,m,y,o,u8,h.bi,h.so,h.cz,n,ut,ez,l,j,s,u2,u5]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
     rcases h.neg hz with x|⟨x,v5⟩;linarith only[ζ,m,y,o,u9,h.bi,h.cz,n,l,j,s,y0,v7,ve,x];linarith only[ζ,m,y,o,v2,h.bi,h.cz,n,kz,l,j,s,v7,ve,v5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨m,l⟩|⟨m,l,n⟩|⟨m,l,n⟩|⟨m,l⟩;rcases hf with j|j;linarith only[ζ,h.q.hL,s,t,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,l,j];linarith only[ζ,h.q.hL,s,h.q.hv.1,t,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,m,l,j];rcases hf with j|j;linarith only[ζ,h.q.hL,s,t,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,l,n,j];linarith only[ζ,h.q.hL,s,h.q.hv.1,t,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,l,n,j];rcases hf with j|j;linarith only[ζ,s,t,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,m,l,n,j];linarith only[ζ,s,h.q.he.1,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,her,m,l,n,j];linarith only[ζ,h.q.hL,s,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,ef,gr,hw,m,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hv.2
  have m:=h.q.hc
  have n:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,m,n,l,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,ie,hk,hL,hX,wax0,wax1,j];linarith only[ζ,m,l,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,m,n,l,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,m,l,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];rcases nu with j|j;linarith only[ζ,m,n,l,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,m,l,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,m,h.q.hr,h.bi,h.so,h.cz,re,un,ut,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,n,l,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,ie,hk,hL,hX,lmu,g0x0,y,j];linarith only[ζ,l,h.bi,h.so,h.cz,re,un,ut,cm,ie,hk,rv,lmu,xmu,g0x0,y,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.hc
  have n:=h.q.hv.2
  have s:=h.q.hL
  have o:=h.q.hv.1
  have d:=h.q.hX
  have u1:=high.w2
  have u2:=h.q.ha
  have u4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y2 0 o n u2 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Y2 1 o n u2 h.b0 h.so hg hw l wax0
   ·linarith only[ζ,m,d,o,n,h.so,h.cz,un,ut,hg,ie,la,hw,l,wax0,wax1,wax2]
   ·linarith only[ζ,m,s,d,o,u2,h.bi,h.so,h.cz,un,ut,hg,ie,la,l,wax0,wax1]
   ·obtain j|j:=step53 r 25;linarith only[ζ,m,o,n,u2,h.cz,un,ut,hg,ie,la,l,wax0,wax1,wax2,wax3,j];rcases h.vCases with x|⟨x,u3,v3,v0,v4,u7⟩;linarith only[ζ,m,n,h.bi,h.so,h.cz,un,ut,ie,g0x0,wax0,wax1,wax2,wax3,j,x];linarith only[ζ,m,n,h.bi,h.so,h.cz,u4,hg,ie,l,wax0,wax1,wax2,wax3,x,u3,u7]
   ·obtain j|j:=step53 r 22;linarith only[ζ,m,s,o,n,u2,h.cz,un,ut,hg,ie,la,l,wax0,wax1,wax2,j];rcases h.vCases with x|⟨x,u3,v3,v0,v4,u7⟩;rcases h.ueM high with ⟨t,u5⟩|t|⟨t,u5,v1,v5⟩|⟨t,u5,v1,v5⟩;linarith only[ζ,m,s,n,h.bi,h.so,h.cz,av,ie,l,g0x0,wax0,wax1,wax2,j,x,t];obtain u0|u0:=h.byR74 11;linarith only[ζ,m,s,h.q.hi,h.bi,h.cz,un,ut,l,g0x0,wax0,wax1,wax2,j,x,t,u0];linarith only[ζ,m,s,h.q.hi,o,h.bi,h.cz,un,ut,ie,l,g0x0,wax0,wax1,wax2,t,u0];obtain u0|u0:=ubS (ubj a) (by decide) 0;exact FQ.f2 Y9 0 ay u5 u0;obtain u6|u6:=step53 k 20;linarith only[ζ,m,s,o,n,h.so,h.cz,u4,ut,ie,g0x0,wax0,wax1,wax2,j,u6];obtain u8|u8:=step53 r 23;linarith only[hg,l,wax0,u5,u6,u8];linarith only[ζ,m,s,h.bi,h.so,h.cz,u4,ut,ie,g0x0,wax0,wax1,wax2,x,u6,u8];linarith only[ζ,m,s,h.q.he.2,h.q.hi,o,h.bi,h.so,h.cz,u4,ut,hg,l,wax0,wax1,wax2,v1];obtain t|t:=h.byR74 11;linarith only[h.q.he.2,hg,l,wax0,u3,v0,t];linarith only[ζ,m,s,h.q.hi,h.bi,h.cz,u4,ie,l,g0x0,wax0,wax1,wax2,x,u3,u7,t]
   ·linarith only[ζ,m,d,n,h.bi,h.cz,un,ut,uv,ie,u1,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with j|⟨j,u9,v2,v7,v8,v6⟩;linarith only[ζ,m,s,d,n,h.bi,h.cz,un,ut,ie,lm,l,u1,g0x0,wax0,wax1,j];linarith only[ζ,m,s,d,n,h.bi,h.cz,u4,ie,l,u1,g0x0,wax0,wax1,j,u9,v6]
    ·linarith only[ζ,m,s,d,n,h.bi,h.cz,un,ut,uv,ie,u1,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,s,d,n,h.bi,h.so,h.cz,un,ut,ie,lm,la,l,u1,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,u9,v2⟩|j;linarith only[ζ,s,d,o,u2,h.bi,h.so,h.cz,un,ut,ie,la,l,g0x0,g0x1,y,j];linarith only[ζ,h.bi,h.so,h.cz,un,ut,ie,lm,la,l,u1,g0x0,g0x1,y,j,u9,v2];linarith only[ζ,s,d,n,h.bi,h.cz,un,ut,uv,ie,u1,high.w5,g0x0,g0x1,y,j]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,s,d,n,h.bi,h.so,h.cz,un,ut,cm,ie,lm,la,l,u1,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71ScoreCaseP32x60x828p2r0
