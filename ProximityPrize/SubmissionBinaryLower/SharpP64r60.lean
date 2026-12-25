
 
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem sharpP64r60:Rules53 .p 64 ⟨100000060,95526216,-94038089,25129797,52575671,30410656,-22164955,4,6662216,0,1413748,15205398,-24225028,3982106,963474,1620865,2584773⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.he.1
  have K:=h.oddLimit
  have M:=h.cz
  have N:=h.bi
  have Q:=h.q.hr
  have R:=h.pay.floor
  have S:=h.q.hi
  have U:=h.so
  have V:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,K,M,ur,yn,ezr,kz,t,l,x,y]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,h.limit,av,yn,cm,rb,lev,kz,t,l,x,qz,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.pay.pos,h.limit,M,ut,ay,lev,ezr,erz,az,t,y,s0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,h.limit,M,av,yn,rb,lev,ezr,erz,t,y,s0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,h.limit,M,ut,ay,lev,erz,az,t,y,s0x2,s0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.pay.pole.1,h.limit,K,M,av,yn,rb,lev,ezr,erz,t,y,s0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,h.limit,M,ut,ay,lev,erz,az,t,y,s0x2,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.pay.pole.1,h.limit,M,ut,ay,rb,lev,ezr,erz,t,y,s0x3,s1x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.pay.pole.1,h.limit,M,ut,ay,rb,lev,ezr,erz,t,y,s0x3,s1x]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.so,h.pay.pos,h.limit,M,yn,rb,lev,ezr,erz,t,y,s0x3,s1x,s1x1]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.pole.1,h.limit,K,M,ut,yn,rb,lev,ezr,erz,t,y,s0x3,s2x]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.so,h.pay.pole.1,h.limit,M,yn,lev,ezr,erz,t,y,s0x3,s1x,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.pay.pole.1,h.limit,M,ut,ay,ezr,erz,t,y,s0x3,s1x,s2x1,s2x7]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.pay.pole.1,h.limit,M,ut,ay,rb,lev,ezr,erz,t,y,s0x3,s1x]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.limit,M,yn,lev,ezr,erz,t,y,s0x3,s1x,s1x1]
    ·rcases h.vCases with cut0x0|⟨cut0x0,cut0x1,cut0x2,cut0x3,cut0x4,cut0x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.pay.pole.1,h.limit,M,yn,lev,ezr,erz,t,y,s0x3,s1x,cut0x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.pay.pole.1,h.limit,M,ay,lev,ezr,erz,t,y,s0x3,s1x,cut0x1,cut0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.limit,av,yn,rb,lev,erz,t,qz,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.so,h.pay.pos,h.limit,M,ut,av,yn,lev,erz,az,t,y,s0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,h.limit,M,av,yn,rb,lev,ezr,erz,t,y,s0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.so,h.pay.pos,h.limit,M,ut,av,yn,rb,lev,erz,az,t,y,s0x2,s0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.so,h.pay.pole.1,h.limit,M,av,yn,rb,lev,ezr,erz,kz,t,y,s0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,h.limit,M,ut,av,yn,lev,erz,t,y,s0x2,s0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.limit,M,ut,ay,rb,lev,ezr,erz,t,y,s0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,h.limit,M,yn,rb,lev,ezr,erz,t,y,s0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.q.hs,h.so,h.pay.pos,h.limit,M,ut,av,yn,rb,lev,kz,kwz,t,x,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.limit,av,yn,rb,lev,kz,t,qz,y]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0x|s0x
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.floor,M,ut,av,ur,ay,rb,lev,kz,kwz,t,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.floor,M,ut,av,ur,ay,rb,lev,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hX
  have J:=h.q.hL
  have K:=h.q.hi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pos,hg,ie,M,ut,av,uk,ur,ay,lev,her,lf,y,s0x]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pole.1,h.pay.floor,hg,ie,M,av,yn,lev,her,lf,t,y,s0x]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,ie,M,ut,av,yn,lev,gr,her,j,y]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,ie,M,ut,av,yn,lev,gr,her,t,l,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,h.pay.floor,ie,hw,M,ut,av,yn,lev,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,hg,ie,hs,J,av,yn,rb,lev,lmu,xmu,t,y,s0x]
    ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pos,hg,ie,hs,J,ut,av,ur,ay,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.hr,h.q.ha,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,hg,ie,hs,J,av,yn,rb,lev,rv,xmu,t,l,y,s0x]
    ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pos,hg,ie,hs,J,ut,av,ur,ay,rb,lev,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hL,h.q.hX,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ie,hs,J,ut,av,yn,cm,rb,lev,rv,xmu,t,y,s0x]
    ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pos,ie,hs,J,ut,av,ur,ay,cm,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,hs,J,ur,yn,cm,rb,lev,rv,g,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,h.pay.floor,hg,ie,hs,J,um,yn,rb,lev,y,s0x]
   ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pos,ie,hs,hL,J,ut,av,ur,ay,rb,lev,rv,lmu,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.ha
  have M:=h.q.hX
  have N:=h.q.hc
  have Q:=h.b0
  have R:=h.q.hv.1
  have S:=h.so
  have U:=h.bi
  have V:=h.q.hs
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.src,high.eq,J,av,yn,lev,lb,t,l,x,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.src,high.eq,J,av,yn,lev,t,x,y]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,J,ut,yn,lev,t,l,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,J,ut,yn,lev,t,y]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,high.hi,high.eq,J,av,yn,lev,t,l,x,y,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (12) with s1x|s1x
     ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.w2,J,av,yn,lev,lm,t,l,x,y,s1x]
     ·have cut0:r-e ≤ 50 ∨ 52 ≤ r-e :=by have := h.q.hp; omega
      rcases cut0 with cut0x0|cut0x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,la,t,l,x,y,cut0x0]
      ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.src,high.eq,J,ut,av,yn,cm,lev,g,t,l,x,y,cut0x0]
    ·linarith only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,J,ut,av,yn,lev,lm,la,t,l,x,y,s0x2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,J,ut,yn,lev,t,l,x,y,s0x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,t,l,x,y,s0x1,s0x4]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,J,ut,yn,cm,lev,lm,la,t,x,y,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2x|s2x
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,J,ut,yn,cm,lev,lm,la,t,x,y,s2x]
      ·have cut0:r-e ≤ 44 ∨ 46 ≤ r-e :=by have := h.q.hp; omega
       rcases cut0 with cut0x0|cut0x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,J,ut,yn,lev,t,x,y,s1x,cut0x0]
       ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.src,high.eq,J,ut,av,yn,cm,lev,g,t,x,y,cut0x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,lm,la,t,x,y,s1x]
   ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.bi,h.pay.pole.1,h.pay.floor,high.src,high.eq,high.w2,high.w5,J,ut,yn,cm,lev,lm,g,t,l,y]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.pay.pos,high.src,high.w2,high.w5,J,av,yn,cm,lev,lm,la,g,t,y,s0x,s0x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,ut,yn,cm,lev,g,t,y,s0x1,s0x3]
     ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,high.src,high.w2,high.w5,J,ut,ay,cm,lev,lm,g,t,y,s0x1,s0x3,s1x]
      ·have s1x6:1≤e:=by have:=F;omega
       linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,J,ut,ay,cm,lev,lm,g,t,y,s0x3,s1x1,s1x6]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,J,ut,yn,cm,lev,g,t,y,s0x3,s0x4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.pay.pole.1,high.src,high.w2,high.w5,J,ut,ay,cm,lev,lm,g,t,y,s0x3,s0x4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,high.src,high.w2,high.w5,J,ut,yn,cm,lev,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,J,ut,av,yn,lev,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.eq,high.w2,J,av,yn,lev,lm,g,cg,y,s0x]
   ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,J,ut,yn,lev,lm,cg,y,s0x,s0x2,s0x3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,J,ut,yn,lev,lm,g,cg,y,s0x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,J,ut,av,yn,cm,lev,lm,cg,y]
