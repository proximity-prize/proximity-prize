import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem sharpG512r121:Rules53 .g 512 ⟨100000060,100000060,-335821624,56545806,160393718,-216939324,-43454254,4,1200000005,547539300,3946933,58469772,-84869527,10,8139738,1735695,5233732⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  have M:=h.oddLimit
  have N:=h.q.hr
  have Q:=h.q.hv.1
  have R:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.pay.pos,h.pay.pole.1,K,re,un,yn,ezr,erz,kz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.pay.pos,h.limit,K,ut,ay,lev,ez,ezr,erz,az,t,y,s01]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,K,re,yn,rb,lev,ez,ezr,erz,t,y,s01]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.pay.pos,h.pay.pole.1,h.limit,K,ut,ay,lev,ez,erz,az,t,y,s02,s03]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,K,ut,ay,lev,ez,ezr,erz,t,y,s03]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,K,ut,ay,lev,ez,erz,t,y,s02,s03]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.pay.pole.1,h.limit,K,yn,rb,lev,ez,ezr,erz,t,y,s03,s1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.pay.pos,h.limit,K,yn,lev,ez,ezr,erz,t,y,s03,s1,s11]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.pay.pole.1,h.limit,K,re,ay,rb,lev,ez,ezr,t,y,s03,s1,s2,s3]
      ·have cut0:k ≤ 144 ∨ 145 ≤ k :=by omega
       rcases cut0 with cut0x0|cut0x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.pay.pole.1,h.limit,K,re,ay,lev,ez,ezr,t,y,s03,s1,s2,s3,cut0x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.pay.pole.1,h.limit,K,re,ay,lev,ez,ezr,t,y,s03,s1,s2,cut0x0]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.pay.pole.1,h.limit,K,un,ay,lev,ez,ezr,t,y,s03,s1,s2,s21,s27]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,K,yn,rb,lev,ez,ezr,erz,t,y,s03]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.pay.pos,h.limit,K,ay,lev,ez,ezr,erz,t,y,s03,s1,s11]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,K,yn,lev,ez,ezr,erz,t,y,s03,s1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.limit,K,um,ut,ay,rb,lev,ez,ezr,erz,az,t,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.pay.pos,h.limit,K,re,ut,ay,rb,lev,ez,ezr,az,t,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.pay.pos,h.pay.floor,K,ut,av,yn,rb,lev,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hi
  have K:=h.q.hX
  have M:=h.pay.pos
  have N:=h.cz
  have Q:=h.so
  have R:=h.q.ha
  have S:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hK,h.b0,h.so,h.pay.floor,hg,ie,N,ut,av,uk,yn,lev,lf,y,s0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,hg,ie,N,av,yn,lev,t,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hs,h.b0,h.so,h.pay.floor,hg,ie,N,ut,av,ur,ay,lev,lf,t,y,x,s0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,hg,ie,N,av,yn,lev,her,t,y,x,s0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,ie,N,ut,av,ur,ay,cm,lev,gr,lf,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.pay.pole.1,h.pay.floor,ie,N,ut,av,yn,lev,gr,her,lf,t,y,l]
    linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.pay.pole.1,h.pay.floor,ie,N,ut,av,yn,lev,ef,gr,her,lf,l,y2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.pay.floor,ie,N,ut,av,ur,ay,lev,ef,gr,her,lf,y,z3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.pay.floor,ie,hw,N,ut,av,ur,ay,lev,ef,gr,lf,t,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,ie,hw,N,ut,uv,av,ur,ay,cm,lev,ef,gr,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,h.pay.floor,hg,ie,hs,K,av,yn,rb,lev,lmu,xmu,t,y,s0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.pay.pos,h.pay.floor,hg,ie,hs,K,ut,av,ur,ay,rb,lev,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,ie,hk,hs,K,ut,av,yn,rb,lev,lmu,xmu,t,l,y,s0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.pay.pos,h.pay.floor,hg,ie,hs,K,ut,av,ur,ay,rb,lev,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,ie,hk,hs,K,ut,av,ur,yn,cm,rb,lev,lmu,l,x,y,s0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.pay.pos,ie,hk,hs,K,ut,ur,yn,cm,rb,lev,lmu,xmu,t,y,s0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.pay.pos,ie,hs,K,ut,ur,yn,cm,rb,lev,rv,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.floor,hg,ie,hk,hs,K,um,ut,yn,rb,lev,y,s0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.pay.pos,ie,hk,hs,hL,K,ut,ur,yn,rb,lev,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.q.ha
  have N:=h.bi
  have Q:=h.q.hc
  have R:=h.so
  have S:=h.b0
  have U:=h.mains60
  have V:=h.q.hv.1
  have W:=h.q.hp
  have y0:=h.vCases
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
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.src,high.eq,K,av,yn,lev,t,l,x,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.src,high.eq,K,av,yn,lev,t,x,y]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.src,high.eq,K,av,yn,lev,t,l,y]
   ·rcases splitGap53 W (by decide) (13) with s0|s0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.q.hs,h.pay.pos,high.hi,high.src,high.w2,K,ut,av,yn,lev,lm,lb,t,y,s0]
    ·rcases U high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,high.hi,high.src,high.eq,K,ut,av,yn,lev,t,y,s1]
     ·rcases splitGap53 W (by decide) (14) with s2|s2
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,high.src,high.w2,K,av,yn,lev,lm,lb,t,y,s11,s2]
      ·have cut0:r-e ≤ 460 ∨ 462 ≤ r-e :=by have := h.q.hp; omega
       rcases cut0 with cut0x0|cut0x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,K,ut,yn,lev,t,y,cut0x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.src,high.eq,K,ut,av,yn,cm,lev,t,y,cut0x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.eq,high.w2,K,ut,yn,lev,lm,t,y,s11,s12,s13]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,K,ut,yn,lev,t,y,s11]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,K,ut,yn,lev,t,y,s11]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,high.w2,K,av,yn,lm,t,l,x,y]
   ·rcases splitGap53 W (by decide) (10) with s0|s0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,high.src,high.w2,K,ut,av,yn,lev,lm,lb,t,x,y,s0]
    ·rcases step53 e 0 with s1|s1
     ·rcases splitGap53 W (by decide) (11) with s2|s2
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,high.src,high.w2,K,ut,av,yn,lev,lm,lb,t,x,y,s2]
      ·have cut0:r-e ≤ 358 ∨ 360 ≤ r-e :=by have := h.q.hp; omega
       rcases cut0 with cut0x0|cut0x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,K,ut,yn,lev,t,x,y,s1,cut0x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.src,high.eq,K,ut,av,yn,cm,lev,t,x,y,cut0x0]
     ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,K,ut,yn,lev,lm,t,x,y,s1]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,high.w2,K,av,yn,lev,t,x,y,s1,s21,s23]
   ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.pay.pos,high.src,high.w2,high.w5,K,ut,av,yn,cm,lev,lm,t,l,y,s01]
    ·rcases step53 b 0 with s1|s1
     ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 W (by decide) (10) with s3|s3
       ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,high.src,high.w2,K,av,yn,cm,lev,lb,t,l,y,s01,s3]
       ·have cut0:r-e ≤ 340 ∨ 342 ≤ r-e :=by have := h.q.hp; omega
        rcases cut0 with cut0x0|cut0x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.pay.pole.1,high.src,high.eq,high.w2,K,av,yn,cm,lev,t,l,y,s01,s03,cut0x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.pay.pole.1,high.src,high.eq,high.w2,K,ut,yn,cm,lev,t,l,y,s01,s03,cut0x0]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[h.q.hc,h.q.hX,h.pay.pos,h.pay.pole.1,high.src,high.eq,high.w2,K,ut,yn,cm,lev,t,l,y,s01,s03,s21,s26]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.pay.pole.1,high.src,high.eq,high.w2,K,av,yn,cm,lev,t,l,y,s01,s03,s1]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.pay.pole.1,high.src,high.w2,high.w5,K,ut,ay,cm,lev,lm,t,l,y,s01,s03,s1]
     ·have s16:1≤e:=by have:=F;omega
      linarith only[h.q.hc,h.q.hX,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,high.w5,K,ut,ay,cm,lev,t,l,y,s01,s03,s11,s16]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.pay.pole.1,high.src,high.w2,high.w5,K,ut,yn,cm,lev,lm,t,l,y,s03,s04]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.pay.pole.1,high.src,high.w2,high.w5,K,ut,yn,cm,lev,lm,t,l,y,s03,s04]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.pay.pos,high.src,high.w2,high.w5,K,ut,av,yn,cm,lev,lm,t,y7,s01]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.pay.pos,h.pay.pole.1,high.src,high.eq,high.w2,K,ut,yn,cm,lev,t,y7,s01,s03]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.pay.pole.1,h.pay.floor,high.src,high.w2,high.w5,K,ut,ay,cm,lev,lm,t,y7,s01,s03]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.pay.pos,h.pay.pole.1,high.src,high.w2,high.w5,K,ut,yn,cm,lev,lm,t,y7,s04]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pole.1,high.src,high.w2,high.w5,K,ut,yn,cm,lev,lm,t,y7,s04]
    ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.pay.pos,high.src,high.w2,high.w5,K,ut,av,yn,cm,lev,lm,y,ge8,s01]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.pay.pos,h.pay.pole.1,high.src,high.eq,high.w2,K,ut,av,yn,cm,lev,y,ge8,s01,s03]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.pay.pole.1,h.pay.floor,high.src,high.w2,high.w5,K,ut,ay,cm,lev,lm,y,ge8,s01,s03]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pole.1,high.src,high.w2,high.w5,K,ut,yn,cm,lev,lm,y,ge8,s04]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pole.1,high.src,high.w2,high.w5,K,ut,yn,cm,lev,lm,y,ge8,s04]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,high.src,high.w5,K,ut,av,yn,lev,lm,lb,g,cg,y]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,high.src,high.w5,K,ut,av,yn,lev,lm,lb,cg,y,s0,s02]
   ·rcases U high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,high.src,high.w5,K,ut,av,yn,lev,lm,lb,cg,y,s0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,high.src,high.w2,K,ut,av,yn,lev,lm,lb,cg,y,s0,s11]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.pay.floor,high.eq,high.w2,K,ut,uk,ur,ay,cm,rb,lev,y,s0,s11,s13]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,high.src,high.w5,K,ut,av,yn,lev,lm,lb,cg,y,s0,s14]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.pay.pole.1,high.src,high.w2,K,ut,av,yn,cm,lev,lm,cg,y,s0,s14]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,high.src,high.w2,high.w5,K,ut,ur,yn,lev,lb,g,cg,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,high.src,high.w2,high.w5,K,ut,ur,yn,lev,lb,cg,y,s0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,high.src,high.w2,high.w5,K,ut,ur,yn,lev,lb,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,high.src,high.w5,K,ut,av,yn,cm,lev,lm,lb,cg,y]
