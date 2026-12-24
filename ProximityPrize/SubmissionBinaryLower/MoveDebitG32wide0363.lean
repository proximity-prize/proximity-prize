import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG32wide03:Rules53 .g 32 ⟨765065944490,765065944490,-945872990790,180615023244,430368819121,-610983841263,-147695949559,0,35974809619,745912371063,11115793478,63452654467,-217529143998,0,20692635875,0,14973177856⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·have rk:b-i≤k:=by
    have h1:=h.q.hv
    have h2:=h.q.hr
    have h3:=h.bi
    have h4:=h.so
    clear * - t h1 h2 h3 h4
    omega
   linarith only[re,h.q.hr,un,h.pay.pos,A,y,ezr,h.q.hi,h.q.hc,erz,t,l]
  ·rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.hv.2,lev,h.q.hv.1,h.q.hL,av,y,h.q.hc,pp1,h.limit,h.q.he.1,h.q.hr,t,erz,h.pay.floor]
   ·linarith only[y,um,h.q.hc,h.q.hi,rb,h.q.hL,pp0,h.q.he.2,t,h.limit,h.q.hv.2,pp1,re,lev]
   ·linarith only[y,pp0,h.q.hi,h.q.hv.1,erz,h.q.hL,h.limit,h.q.hc,t,ut,h.q.he.1,pp3,h.q.hr,lev]
   ·linarith only[un,erz,h.q.hc,ezr,h.q.he.1,h.limit,A,pp3,h.q.hL,h.q.hi,t,y,lev,h.q.hr]
   ·linarith only[h.q.hv.2,pp0,h.q.hv.1,t,az,erz,y,h.q.hc,h.q.ha,ut,h.q.hL,pp3,lev,h.q.he.1]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with bx1t0|bx1t0
     ·rcases h.noGPay with bx2t0|⟨bx2t0,bx2t1⟩|bx2t0
      ·linarith only[h.limit,t,lev,re,pp0,bx2t0,bx0t0,ay,bx1t0,h.q.hc,h.q.hL,pp3,ut,erz,y]
      ·linarith only[bx2t0,pp0]
      ·rcases step53 k (8) with bx3t0|bx3t0
       ·linarith only[pp0,bx3t0,y,t,h.q.hL,re,ut,pp3,bx0t0,ay,lev,h.q.hi,h.q.hc,h.limit,bx1t0]
       ·linarith only[h.q.hL,y,re,bx1t0,bx0t0,h.q.hi,t,ut,bx3t0,ay,h.q.hc,bx2t0,pp3,pp0,lev]
     ·rcases h.noGPay with bx2t0|⟨bx2t0,bx2t1⟩|bx2t0
      ·linarith only[y,lev,h.pay.common63,t,bx2t0,pp3,bx0t0,h.q.hi,h.q.hc,h.q.hL,re,pp0,bx1t0,ut,h.oddLimit]
      ·linarith only[bx2t0,pp0]
      ·rcases step53 k (9) with bx3t0|bx3t0
       ·linarith only[ut,h.q.he.2,bx1t0,lev,h.pay.common63,pp0,h.q.hc,re,bx3t0,t,bx0t0,y,h.oddLimit,pp3,h.q.hL]
       ·linarith only[bx3t0,bx1t0,um,h.q.hc,bx2t0,h.q.hL,t,h.q.he.2,h.oddLimit,bx0t0,A,y,ya,lev,h.q.hi]
    ·linarith only[pp3,un,h.q.hi,h.q.hL,ezr,bx0t1,h.q.hc,t,bx0t0,A,h.pay.pos,y,h.q.he.1,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·linarith only[h.q.hL,t,re,y,lev,h.q.hc,erz,bx0t0,pp3,h.pay.common63,h.limit,ut,h.q.hi,pp0]
    ·linarith only[h.q.hi,h.q.he.1,h.q.hc,y,t,erz,pp3,bx0t0,un,h.q.hL,bx0t1,lev,ezr,A]
  ·rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[t,h.q.ha,h.q.hr,erz,pp1,h.q.hi,um,y,h.q.hv.1,h.q.hL,h.pay.pos,h.q.hc,lev,h.q.he.2]
   ·linarith only[rb,um,h.q.hv.2,h.q.he.2,h.limit,y,re,pp1,h.q.hL,t,pp0,h.q.hi,h.q.hc,lev]
   ·linarith only[h.q.hc,A,h.q.he.1,um,h.q.hv.1,h.q.hL,pp3,y,erz,h.q.hr,h.q.hi,t,lev,h.limit]
   ·linarith only[h.q.hv.2,um,h.q.hr,t,h.q.he.2,h.q.hc,erz,A,pp3,y,h.limit,h.q.hL,lev,h.q.hi]
   ·linarith only[pp0,y,t,pp3,h.q.hL,h.q.hv.2,h.q.hv.1,h.q.ha,h.q.he.1,h.q.hc,erz,az,ut,lev]
   ·linarith only[pp0,re,t,ez,h.q.hc,ut,pp3,h.pay.pos,y,h.q.hi,h.q.hv.2,h.limit,lev,h.q.hL]
   ·linarith only[t,erz,h.q.hc,h.q.hi,h.q.hL,A,pp3,h.q.he.2,re,um,y,h.q.hv.2,h.limit,lev]
  ·linarith only[t,y,h.q.hc,h.q.ha,h.q.he.1,h.q.hL,h.q.hv.2,h.pay.floor,um,erz,ezr,rb,h.q.hv.1,lev]
  ·linarith only[h.so,kwz,um,h.pay.pos,h.q.hL,h.q.hv.2,y,ut,h.q.hc,h.q.hi,h.q.he.2,h.b0,t,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,hi,y⟩|⟨t,hi,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[s0,h.q.hL,h.q.he.1,h.q.ha,uk,h.q.hv.2,h.q.hc,h.pay.floor,y,h.pay.pos,ut,h.q.hK,h.q.hi,hg,lev]
   ·linarith only[h.q.hL,ie,h.pay.pos,h.q.ha,s0,h.b0,um,h.q.hi,h.so,hg,h.q.hc,y,t,A,h.q.hv.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[A,hg,h.q.hv.2,h.b0,um,h.q.hc,h.q.hi,h.q.hL,h.so,y,h.pay.pos,t,h.q.he.1,s0,lev]
   ·linarith only[h.b0,s0,ie,h.q.ha,t,uv,h.so,h.pay.pos,y,h.q.hc,h.q.hi,ut,h.q.hL,hg,av,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,h.so,s0,A,h.pay.pos,h.q.he.1,h.q.hL,hg,h.q.hc,y,h.q.hi,h.b0,um,t,lev]
   ·linarith only[h.q.hL,s0,av,hg,h.q.hi,h.pay.pos,un,A,h.q.he.1,h.b0,ie,h.q.hc,gr,y,h.so,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,hg,t,h.q.hc,h.pay.floor,h.q.hv.2,h.q.ha,um,h.q.hL,y,h.q.he.1,hw,s0,A,lev]
   ·linarith only[h.q.hL,h.q.hc,h.q.hi,h.q.he.1,t,h.pay.floor,hg,hw,y,um,h.q.ha,gr,h.q.hv.2,lev,A]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hL,hg,h.q.he.1,um,A,h.pay.floor,h.q.hc,h.q.ha,h.q.hv.2,h.q.hi,s0,y,hw,t,lev]
   ·linarith only[hw,um,t,h.q.hi,h.q.hv.2,h.q.hL,h.pay.floor,h.q.he.1,h.q.hc,gr,y,h.q.ha,A,hg,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[h.q.hi,h.pay.pos,h.b0,y,h.q.ha,t,A,hk,h.q.hv.2,s0,um,h.q.he.1,h.q.hc,h.so,hg,lmu,lev]
    ·linarith only[lmu,um,h.so,y,t,h.b0,h.q.hi,h.q.hc,hk,s0,h.q.he.1,A,hg,h.q.hv.2,h.pay.pos,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hv.2,h.q.hc,y,h.pay.pos,A,h.q.ha,l,h.b0,h.so,h.q.hi,t,h.q.he.1,hg,s0,hk,um,lev]
    ·linarith only[hg,t,h.b0,h.q.hc,l,A,um,h.q.he.1,h.q.hv.2,hk,y,s0,h.q.hi,h.so,h.pay.pos,lev]
   ·rcases nu with s0|s0
    ·linarith only[hk,y,A,h.q.hi,s0,um,hg,h.q.he.1,h.pay.pos,h.so,lmu,h.q.ha,t,h.b0,h.q.hc,h.q.hv.2,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[t,h.so,h.q.hi,y,hg,h.pay.pos,h.q.he.1,h.q.hc,hk,A,h.b0,lmu,s0,s1,um,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[s16,y,hk,h.q.hc,h.so,hg,lmu,t,h.pay.pos,s15,s1,h.b0,h.q.hi,A,s0,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.so,h.q.hi,h.q.hc,h.q.hr,h.q.he.1,uk,h.b0,l,ut,h.pay.pos,g,y,s0,hk,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.pay.pos,h.q.hc,s05,y,s07,h.q.hi,h.b0,s06,h.so,hk,g,l,A,s0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.ha,hL,y,hk,ut,cm,h.q.hi,h.pay.pos,lmu,h.q.hv.2,h.b0,s0,av,g,h.q.he.1,h.so,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.b0,A,h.q.hv.2,hk,g,s1,s0,h.so,y,lmu,um,cm,h.q.he.1,h.pay.pos,h.q.hi,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[g,y,h.q.hv.2,um,h.q.he.1,h.q.hi,s1,s0,hk,h.b0,h.q.hr,s21,h.so,A,h.pay.pos,lev]
     ·linarith only[h.q.hi,s0,h.q.hr,um,hk,s1,cm,h.pay.pos,h.q.hv.2,y,h.b0,h.so,h.q.he.1,A,s2,lev]
     ·linarith only[A,s0,hk,h.q.hr,h.so,um,h.q.hi,s21,h.q.hv.2,s1,y,h.q.he.1,h.pay.pos,h.b0,s2,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.oddLimit
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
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
   ·linarith only[t,h.so,hw,h.b0,h.q.hv.1,h.q.hv.2,hg,h.q.ha,high.eq,lev]
   ·linarith only[high.eq,h.q.ha,h.q.hv.2,h.b0,t,h.so,hg,hw,h.q.hv.1,lev]
   ·linarith only[h.q.hv.1,um,h.q.hc,high.eq,l,h.so,hg,hw,h.pay.pos,y,ie,t,A,h.q.ha,h.b0,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.q.hc,y,h.so,un,t,high.eq,h.q.hi,h.q.hL,h.b0,h.q.ha,hg,av,lev,h.pay.pos,pp0,h.q.he.1]
    ·rcases splitGap53 h.q.hp (by decide) (14) with bx0t0|bx0t0
     ·linarith only[ut,h.so,y,h.q.hc,lev,pp0,la,t,h.q.hL,hg,h.pay.pos,h.q.he.2,bx0t0,h.q.ha,h.b0,high.eq]
     ·linarith only[ie,h.q.hL,h.q.hv.1,h.q.hi,h.b0,t,h.so,y,h.q.hc,h.pay.pos,pp0,bx0t0,ut,g,lev]
    ·linarith only[pp2,h.so,h.q.hv.1,hg,high.eq,h.q.he.2,t,hw,h.b0,lev,h.q.hv.2]
    ·linarith only[hw,hg,t,h.q.hv.2,h.so,h.q.hv.1,h.q.he.1,pp1,h.b0,high.eq,lev]
    ·linarith only[hg,high.eq,h.so,h.q.hv.1,h.q.he.1,h.b0,t,hw,pp1,h.q.hv.2,lev]
   ·linarith only[y,h.q.ha,l,h.pay.pos,h.q.hv.2,h.q.he.1,h.so,h.q.hc,ut,high.eq,h.b0,hg,t,um,h.q.hi,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·have tp4:4≤T+2*u:=by have pole:=h.pay.pole;clear * - pole pp0;omega
     have tv0:=h.pay.pole.2.2.1 (by clear * - pp0;omega)
     rcases step53 u (0) with bx0t0|bx0t0
     ·rcases splitGap53 h.q.hp (by decide) (11) with bx1t0|bx1t0
      ·rcases step53 e (0) with bx2t0|bx2t0
       ·linarith only[t,h.so,ie,h.q.ha,high.eq,h.b0,hg,bx2t0,bx1t0,h.q.hv.1,lev]
       ·linarith only[bx0t0,tp4,hg,high.eq,h.pay.pos,h.q.hL,h.q.hc,h.q.hi,tv0,y,h.q.ha,t,h.b0,lev,bx2t0,la]
      ·linarith only[g,bx0t0,h.so,high.eq,h.q.hL,y,pp1,h.b0,t,tv0,h.q.he.1,h.pay.pos,h.q.hc,lev,bx1t0,h.q.hi]
     ·linarith only[h.pay.pos,h.so,y,high.eq,h.q.hc,h.b0,pp0,hg,bx0t0,h.q.he.1,av,h.q.hv.1,h.q.hL,t,h.q.hi,lev]
    ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with bx1t0|bx1t0
      ·rcases step53 e (0) with bx2t0|bx2t0
       ·linarith only[bx1t0,h.b0,h.so,hg,ie,bx2t0,h.q.hv.1,high.eq,lev,t,h.q.ha]
       ·rcases splitGap53 h.q.hp (by decide) (10) with bx3t0|bx3t0
        ·linarith only[h.q.hv.1,h.b0,h.q.he.2,t,h.so,high.eq,h.q.ha,hg,h.q.hv.2,lev,bx3t0]
        ·linarith only[h.q.hL,bx0t0,h.q.hc,h.b0,bx3t0,pp0,bx2t0,ut,g,h.so,t,y,lev,h.q.hi,h.pay.pos]
      ·linarith only[h.pay.pos,pp0,h.q.hc,h.b0,ut,g,bx1t0,y,h.q.hL,h.q.hi,h.so,t,bx0t0,h.q.he.1,lev]
     ·rcases splitGap53 h.q.hp (by decide) (11) with bx1t0|bx1t0
      ·linarith only[ie,high.eq,h.so,bx1t0,bx0t0,h.q.he.2,h.b0,t,hg,bx0t1,lev]
      ·linarith only[bx0t1,y,h.q.hc,h.q.hL,high.eq,h.q.hi,t,bx0t5,g,h.pay.floor,bx0t0,bx1t0,ie,lev,A]
    ·linarith only[h.q.hv.1,h.q.hi,h.pay.pos,h.q.hL,h.b0,hg,y,A,h.q.hc,h.so,t,high.eq,pp2,um,h.q.he.2,lev]
    ·linarith only[h.q.he.1,pp1,t,y,A,h.q.hc,h.so,h.q.hL,h.q.hv.2,pp3,high.eq,h.q.hv.1,um,hg,h.b0,lev]
    ·linarith only[h.b0,h.q.hv.1,h.q.hL,pp3,t,A,h.q.hv.2,y,um,h.so,h.q.hc,h.q.he.1,pp1,hg,high.eq,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[av,h.q.ha,y,h.q.hc,hg,h.q.hv.1,bx0t0,h.q.he.2,h.pay.pos,l,pp1,t,lev,high.w2,high.eq]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with bx1t0|bx1t0
       ·rcases step53 u (0) with bx2t0|bx2t0
        ·rcases splitGap53 h.pay.pole.2.1 (by decide) (5) with bx3t0|bx3t0
         ·linarith only[h.q.hi,bx3t0,g,t,high.eq,lev,pp1,ay,s0,bx0t0,h.q.hc,h.q.he.1,bx1t0,y,l,bx2t0]
         ·linarith only[ay,t,bx2t0,y,bx0t0,h.q.hc,h.q.hi,l,bx1t0,bx3t0,s0,high.eq,h.q.he.1,h.pay.floor,lev,g]
        ·linarith only[ay,h.q.hv.1,bx2t0,av,bx1t0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with bx2t0|bx2t0
        ·rcases step53 e (0) with bx3t0|bx3t0
         ·linarith only[h.q.hv.1,lev,hg,ie,bx1t0,bx2t0,high.eq,bx3t0,ya,high.w5]
         ·linarith only[h.pay.pos,high.eq,t,pp1,bx0t0,bx3t0,y,s0,high.w5,h.q.hc,um,g,h.q.hi,l,lev]
        ·linarith only[h.q.hi,s0,pp1,um,high.w5,y,t,l,g,h.pay.pos,high.eq,h.q.hc,h.q.he.1,lev,bx2t0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[g,pp3,h.q.ha,high.eq,h.q.hv.1,t,bx0t0,h.q.he.2,pp0,l,ut,y,h.q.hc,high.w2,lev]
      ·linarith only[bx0t0,l,ut,y,g,high.eq,h.q.hi,pp1,t,pp0,h.q.he.1,h.q.hc,s0,lev,pp3]
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[hg,h.q.hv.1,pp1,h.q.he.2,h.q.ha,bx0t0,high.eq,high.w2,lev]
      ·linarith only[pp1,h.q.hc,ut,s0,y,h.q.hi,high.eq,bx0t0,g,lm,l,pp3,t,pp0,lev]
     ·linarith only[high.eq,g,h.q.ha,A,l,h.q.he.1,y,pp3,lm,t,s0,h.q.hv.2,lev,um,h.q.hc]
     ·linarith only[A,h.q.ha,lm,g,um,h.q.hv.2,h.q.he.1,t,s0,l,pp3,h.q.hc,y,high.eq,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[A,s01,high.w2,high.eq,h.q.hi,g,h.q.hc,l,s0,y,lev,pp3,s05,t,s06]
     ·linarith only[s0,high.w2,h.q.he.2,pp2,h.q.hi,s01]
     ·linarith only[s0,pp1,high.w2,s01,h.q.hv.2,s06]
     ·linarith only[high.w2,s0,s06,s01,pp1,h.q.hv.2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[lm,h.q.hL,y7,high.eq,high.w2,g,h.q.hi,pp1,h.q.hc,av,h.pay.floor,um,lev,t,ie]
     ·linarith only[y7,g,h.q.hi,h.q.he.1,high.w5,pp3,h.b0,high.eq,pp0,h.q.hL,t,h.so,high.w2,ut,lev,h.q.hc]
     ·linarith only[g,t,h.q.hL,h.q.hc,h.q.he.2,pp3,y7,high.eq,ut,high.w2,h.q.hi,high.w5,ie,pp0,lev]
     ·linarith only[g,h.q.he.1,y,A,pp3,h.q.hv.2,lm,h.q.hi,t,h.q.hL,high.eq,h.q.hc,pp1,um,lev]
     ·linarith only[y,pp3,g,h.q.hi,t,h.q.hv.2,h.q.hc,lm,h.q.he.1,h.q.hL,pp1,um,high.eq,A,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[g,ge8,h.q.he.1,av,high.w5,high.eq,high.w2,y,h.q.hL,h.q.hc,pp1,lev,h.pay.pos,h.q.hi,uv]
     ·linarith only[h.b0,pp3,h.q.hc,h.q.hi,y,ge8,pp0,g,h.so,ut,h.q.he.1,high.w2,high.eq,h.q.hL,lev,high.w5]
     ·linarith only[ge8,lm,h.q.hv.2,y,pp3,h.q.ha,A,high.eq,pp1,g,um,h.q.hi,h.q.hL,lev,h.q.hc]
     ·linarith only[ge8,A,high.eq,h.q.hL,h.q.hi,pp3,h.q.hc,pp1,h.q.he.1,um,lm,h.q.hv.2,g,y,lev]
     ·linarith only[high.eq,um,g,pp3,y,h.q.he.1,h.q.hL,ge8,A,lm,pp1,h.q.hc,h.q.hv.2,h.q.hi,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
   ·have tp4:4≤T+2*u:=by have pole:=h.pay.pole;clear * - pole pp0;omega
    have tv0:=h.pay.pole.2.2.1 (by clear * - pp0;omega)
    linarith only[h.q.hL,tv0,high.w2,h.pay.pos,y,av,cg,lm,high.eq,tp4,h.b0,h.q.he.1,lev,h.q.hi,g,h.so]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1⟩|bx0t0
    ·linarith only[h.q.he.1,h.q.ha,h.pay.pos,bx0t0,lev,high.eq,g,h.so,h.b0,h.q.hv.2,cg,h.q.hi,um,y,A,h.q.hL]
    ·linarith only[bx0t1,bx0t0,h.b0,h.q.ha,cg,h.q.he.1,A,y,h.pay.pos,h.q.hi,um,g,h.q.hv.2,high.eq,h.so,lev]
    ·linarith only[h.q.hi,y,h.so,h.q.hv.1,bx0t0,pp0,h.b0,high.eq,cg,h.q.he.1,high.w2,h.q.hL,g,ut,pp3,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·rcases top with bx1t0|⟨bx1t0,bx1t1⟩|bx1t0
     ·linarith only[h.q.he.2,h.q.hv.2,lev,h.q.hL,pp2,h.q.hv.1,bx1t0,A,cg,um,g,h.pay.floor,y,h.b0,high.eq,h.so]
     ·linarith only[h.b0,pp2,cg,h.so,h.q.hi,h.pay.pos,h.q.hv.1,A,um,high.eq,y,bx1t1,h.q.he.2,g,bx1t0,lev]
     ·linarith only[cg,y,A,h.q.hi,pp3,g,bx1t0,bx0t0,high.eq,h.q.hL,pp1,um,h.q.ha,lm,lev]
    ·linarith only[h.q.hi,pp2,bx0t1,h.q.he.2,high.w2,bx0t0]
   ·linarith only[y,h.so,ut,ie,pp1,h.b0,pp0,h.q.hL,h.pay.pos,high.eq,g,h.q.hi,lm,lev,h.q.he.1,cg]
   ·linarith only[lm,h.so,pp0,ie,high.eq,h.q.he.1,cg,pp1,h.q.hL,g,ut,h.pay.pos,h.b0,y,h.q.hi,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
   ·have tv0:=h.pay.pole.2.2.1 (by clear * - pp0;omega)
    rcases top with bx0t0|⟨bx0t0,bx0t1,bx0t2⟩|bx0t0
    ·linarith only[lev,h.pay.pos,um,bx0t0,g,pp0,h.so,tv0,high.eq,h.q.he.1,h.q.ha,h.b0,h.q.hi,cm,h.q.hL,y]
    ·linarith only[h.b0,g,h.pay.pos,high.eq,cm,h.q.he.1,um,h.q.hv.1,h.q.ha,h.q.hi,bx0t1,y,h.so,high.w2,lev,pp0]
    ·linarith only[g,cm,y,um,h.q.hL,high.w2,h.q.hv.1,h.q.he.1,high.eq,h.so,h.b0,h.q.hi,pp1,lev,h.pay.pos,bx0t0]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1,bx0t2⟩|bx0t0
    ·linarith only[h.b0,y,h.q.hi,um,h.q.ha,h.pay.pos,h.q.hv.2,cm,bx0t0,h.q.hL,high.eq,h.q.he.1,h.so,lev,A,g]
    ·linarith only[bx0t1,g,h.q.hv.1,y,ut,h.q.he.1,h.q.ha,h.b0,cm,h.so,pp0,high.eq,h.pay.pos,high.w2,lev,h.q.hi]
    ·linarith only[h.q.he.1,pp3,h.so,um,h.q.hi,high.w2,h.b0,h.q.hv.1,high.eq,cm,g,bx0t0,h.q.hL,A,y,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·rcases top with bx1t0|⟨bx1t0,bx1t1,bx1t2⟩|bx1t0
     ·linarith only[h.q.hL,h.so,bx1t0,h.q.hv.2,g,um,A,lev,pp2,cm,h.pay.floor,h.b0,y,high.eq,h.q.he.2,h.q.hv.1]
     ·linarith only[y,g,cm,pp1,la,bx1t0,h.b0,pp2,bx0t0,A,high.eq,lev,h.pay.pos,h.q.hi,um,bx1t1]
     ·linarith only[high.eq,bx1t0,bx0t0,lm,g,h.q.hi,pp3,h.q.hL,pp1,cm,h.q.ha,A,y,um,lev]
    ·linarith only[h.q.he.2,bx0t0,bx0t1,h.q.hi,pp2,high.w2]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1,bx0t2⟩|bx0t0
    ·linarith only[h.q.he.1,lev,bx0t0,h.q.hv.2,h.so,cm,h.q.hv.1,h.b0,pp1,y,high.eq,pp3,A,h.q.hL,g,um]
    ·linarith only[cm,A,h.q.he.1,h.b0,h.so,high.eq,bx0t1,bx0t0,g,pp1,h.pay.pos,h.q.hv.1,h.q.ha,lev,um,y]
    ·linarith only[h.q.hL,h.so,pp3,A,pp1,y,h.q.hv.2,h.q.he.1,lm,g,high.eq,um,cm,h.b0,bx0t0,lev]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1,bx0t2⟩|bx0t0
    ·linarith only[h.b0,h.q.he.1,cm,um,lev,h.q.hL,h.q.hv.2,y,h.q.hv.1,pp3,g,pp1,high.eq,h.so,bx0t0,A]
    ·linarith only[h.b0,h.q.ha,bx0t0,h.q.he.1,high.eq,y,h.q.hv.1,A,h.so,h.pay.pos,g,um,pp1,bx0t1,cm,lev]
    ·linarith only[h.q.hL,pp1,um,pp3,bx0t0,high.eq,h.so,A,y,cm,h.q.hv.2,lm,h.b0,h.q.he.1,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.b0,h.so,high.w2,h.q.he.1,ut,h.q.hi,cg,h.pay.pos,y,high.eq,cm,av,h.q.hv.1,h.q.ha,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
