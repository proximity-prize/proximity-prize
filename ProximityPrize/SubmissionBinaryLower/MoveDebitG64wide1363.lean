import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG64wide13:Rules53 .g 64 ⟨789310522135,779167696856,-731872162630,184640319211,420048831371,-604689149480,-136635578030,0,25473790158,741343675549,11001344537,85224798417,-221251783184,0,20201221934,12656737431,11386298151⟩:=by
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
   linarith only[h.so,h.bi,h.q.hc,y,h.q.hi,l,t,ut,erz,re,x,h.pay.pos,ezr,h.q.hv.1]
  ·rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[lev,h.q.hr,h.bi,erz,h.q.he.1,h.q.hi,h.pay.pos,h.q.hc,pp1,y,h.q.hv.1,h.q.hL,h.q.hX,av,t,h.limit]
   ·linarith only[h.q.he.2,h.q.hv.2,h.limit,h.bi,pp0,h.q.hi,um,pp1,re,rb,h.q.hL,h.q.hX,y,h.q.hc,lev,t]
   ·linarith only[h.q.hL,h.q.hr,pp3,h.q.hX,erz,h.q.hi,y,ut,h.q.hv.1,h.limit,h.q.he.1,h.bi,t,pp0,h.q.hc,lev]
   ·linarith only[erz,h.q.hr,h.limit,pp3,A,h.q.hL,h.q.hc,y,ezr,h.bi,t,h.q.hX,re,h.q.hi,h.q.hv.2,lev]
   ·linarith only[ut,h.q.hc,pp0,pp3,y,h.q.hv.1,h.bi,h.q.hX,h.q.he.1,t,erz,h.q.hv.2,h.q.hL,az,h.q.ha,lev]
   ·rcases h.noGPay with bx0t0|⟨bx0t0,bx0t1⟩|bx0t0
    ·linarith only[h.q.hL,h.so,y,A,um,pp3,h.q.he.1,h.q.hv.1,t,h.b0,lev,h.q.hv.2,erz,h.q.hX,bx0t0,h.q.hc]
    ·linarith only[pp0,bx0t0]
    ·rcases h.vCases with bx1t0|⟨bx1t0,bx1t1,bx1t2,bx1t3,bx1t4,bx1t5⟩
     ·rcases step53 k (17) with bx2t0|bx2t0
      ·linarith only[h.q.hX,y,bx2t0,h.pay.common63,h.q.hc,ut,lev,t,h.q.hL,bx1t0,h.limit,re,pp0,pp3,h.q.hi,h.bi]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with bx3t0|bx3t0
       ·linarith only[bx3t0,h.q.hc,re,ut,ay,h.q.hX,h.q.hL,pp3,h.q.hi,t,bx0t0,pp0,bx2t0,h.bi,lev,bx1t0,y]
       ·rcases step53 k (18) with bx4t0|bx4t0
        ·linarith only[pp3,h.q.hX,y,h.q.hL,re,h.pay.common63,h.oddLimit,lev,h.bi,bx3t0,t,h.q.he.2,ut,bx1t0,bx4t0,h.q.hc,pp0]
        ·linarith only[ya,bx3t0,A,bx0t0,y,h.bi,um,h.q.hi,h.q.hX,h.q.hL,t,bx1t0,h.q.he.2,bx4t0,h.oddLimit,lev,h.q.hc]
     ·linarith only[t,h.bi,bx1t1,A,bx1t0,un,pp3,ezr,h.q.hc,y,h.q.hX,h.q.hi,h.q.hL,h.q.he.1,h.pay.pos,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·linarith only[t,h.q.hX,y,re,pp3,pp0,h.q.hi,h.pay.common63,h.limit,h.bi,ut,lev,erz,h.q.hc,bx0t0,h.q.hL]
    ·linarith only[y,A,ezr,h.q.he.1,erz,h.q.hX,h.q.hi,bx0t0,un,t,h.q.hL,bx0t1,pp3,h.q.hc,h.bi,lev]
  ·linarith only[h.bi,um,h.q.hL,y,t,rb,h.pay.pos,erz,h.q.he.2,h.q.hv.2,h.q.hc,h.q.hv.1,h.q.hX,h.q.hr,lev]
  ·linarith only[h.q.hv.1,t,h.q.hv.2,rb,h.pay.pos,h.q.hr,h.q.hL,y,h.bi,um,h.q.hc,erz,h.q.he.2,h.q.hX,lev]
  ·linarith only[h.q.hX,h.q.hv.2,t,A,h.b0,h.so,um,h.q.he.2,h.q.hL,y,h.pay.pos,kwz,h.q.hc,lev,h.q.hi]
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
   ·linarith only[h.q.hi,h.q.hv.2,h.pay.pos,h.so,hg,um,h.q.hX,y,s0,h.q.hc,h.q.hK,h.q.he.1,h.bi,A,h.q.hL,lev]
   ·linarith only[h.q.hL,h.q.hv.1,A,h.pay.pos,ie,h.q.hX,h.so,h.b0,y,h.q.ha,um,s0,h.q.hc,t,h.q.hi,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,h.q.hc,h.q.hX,hg,A,h.q.hv.2,h.so,h.b0,h.pay.pos,t,s0,h.q.hL,h.q.he.1,y,um,lev]
   ·linarith only[h.q.hi,y,A,um,hg,h.so,h.q.ha,s0,h.pay.pos,h.q.hv.1,h.q.hc,h.b0,ie,h.q.hX,t,h.q.hL,lev]
  ·rcases hf with s0|s0
   ·linarith only[s0,h.q.hv.2,hg,h.q.hL,y,h.q.hi,h.q.hX,h.b0,t,h.q.hc,h.q.he.1,h.pay.pos,A,h.so,lev,um]
   ·linarith only[y,h.q.hi,h.q.ha,um,h.b0,h.q.hL,gr,h.pay.pos,hg,h.so,h.q.hv.2,h.q.he.1,A,h.q.hX,s0,h.q.hc,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,h.q.he.1,h.q.hX,A,y,h.q.hL,hw,s0,um,h.bi,h.q.hv.2,h.q.ha,h.pay.floor,h.q.hc,t,hg,lev]
   ·linarith only[t,h.q.hL,A,y,h.pay.floor,h.q.hv.2,h.q.hi,hw,h.q.hc,h.q.ha,h.q.he.1,gr,hg,h.bi,um,h.q.hX,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.he.1,A,y,s0,h.q.hv.2,h.q.hX,hw,um,h.q.hc,h.q.hi,hg,h.q.hL,h.q.ha,t,h.pay.floor,h.bi,lev]
   ·linarith only[h.q.hX,h.q.hv.2,y,t,h.q.hc,h.q.ha,A,hw,h.pay.floor,h.bi,hg,h.q.he.1,um,h.q.hL,gr,lev,h.q.hi]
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
    ·linarith only[t,h.q.hc,h.q.ha,y,A,hk,h.q.hi,h.q.hv.1,hg,h.q.he.1,h.so,lmu,xmu,s0,h.pay.pos,h.b0,um,lev]
    ·linarith only[h.q.hv.2,h.so,s0,h.q.hi,h.b0,h.q.hc,y,hg,lmu,A,t,um,hk,h.q.he.1,h.pay.pos,xmu,lev]
   ·rcases nu with s0|s0
    ·linarith only[hg,hk,y,h.q.hc,h.q.hv.1,t,um,A,h.pay.pos,h.q.ha,l,xmu,s0,h.q.hi,h.b0,h.q.he.1,h.so,lev]
    ·linarith only[h.so,h.b0,h.q.hc,hk,um,xmu,l,hg,s0,h.q.he.1,y,t,h.q.hi,h.pay.pos,A,h.q.hv.2,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hc,hg,h.pay.pos,t,h.q.ha,h.q.hi,h.so,h.q.hv.1,h.b0,h.q.he.1,lmu,xmu,A,um,s0,hk,y,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[hg,A,y,s1,xmu,h.so,um,h.pay.pos,h.b0,hk,h.q.hi,h.q.he.1,lmu,h.q.hc,t,s0,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[A,t,xmu,s1,s15,h.pay.pos,h.q.hi,hk,h.b0,h.q.hc,h.so,hg,y,s0,lmu,s16,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[x,h.q.he.1,h.so,h.q.hi,h.q.hr,y,h.q.hc,s0,uk,g,l,hk,ut,h.pay.pos,h.b0,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[g,h.q.hi,s06,s0,s05,h.so,s07,l,A,y,x,h.b0,hk,h.q.hc,h.pay.pos,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.ha,lmu,xmu,h.so,h.q.hv.1,hL,s0,y,h.q.he.1,av,hk,ut,h.q.hi,h.b0,cm,g,h.pay.pos,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.q.hi,hk,g,h.b0,s0,cm,um,h.pay.pos,h.so,h.q.he.1,s1,lmu,h.q.hv.2,A,xmu,y,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[h.q.hr,A,s21,xmu,hk,um,h.b0,h.pay.pos,h.q.hi,g,s0,h.q.he.1,y,s1,h.q.hv.2,h.so,lev]
     ·linarith only[h.pay.pos,s0,um,s1,h.q.he.1,s2,A,h.so,h.b0,hk,y,h.q.hv.2,h.q.hi,xmu,h.q.hr,cm,lev]
     ·linarith only[s0,A,h.q.he.1,xmu,h.q.hr,h.q.hv.2,s21,y,h.q.hi,h.pay.pos,um,h.so,s1,hk,h.b0,s2,lev]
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
   ·linarith only[h.q.hv.2,h.b0,hw,h.q.ha,hg,h.q.hv.1,t,high.eq,h.so,lev]
   ·linarith only[h.q.hv.2,t,high.eq,h.q.ha,hw,hg,h.q.hv.1,h.b0,h.so,lev]
   ·linarith only[um,ie,A,h.pay.pos,h.q.ha,hg,h.q.hv.1,h.q.hc,h.so,h.b0,y,l,hw,t,high.eq,h.q.hX,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·have tp4:4≤T+2*u:=by have pole:=h.pay.pole;clear * - pole pp0;omega
     rcases splitGap53 h.q.hp (by decide) (28) with bx0t0|bx0t0
     ·linarith only[high.eq,h.q.hX,y,lev,bx0t0,av,h.pay.pos,h.q.he.2,h.q.hL,tp4,t,h.q.ha,hg,h.q.hc,h.b0,h.q.hv.1,h.so]
     ·linarith only[av,hg,h.q.hX,bx0t0,h.q.he.1,h.q.hv.1,h.q.hL,tp4,h.pay.pos,h.q.hc,h.b0,t,h.so,y,h.q.hi,high.eq,lev]
    ·rcases splitGap53 h.q.hp (by decide) (28) with bx0t0|bx0t0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.he.2,ut,y,high.eq,lev,h.q.hL,h.q.ha,h.pay.pos,pp0,h.so,t,hg,bx0t0,h.q.hX,h.b0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with bx1t0|bx1t0
      ·rcases step53 k (35) with bx2t0|bx2t0
       ·linarith only[bx2t0,lev,h.q.hv.1,g,ie,h.b0,h.so,bx0t0,bx1t0,ay,t,high.eq]
       ·rcases h.vCases with bx3t0|⟨bx3t0,bx3t1,bx3t2,bx3t3,bx3t4,bx3t5⟩
        ·linarith only[t,h.pay.pos,y,h.q.hi,g,bx3t0,h.q.hc,ut,bx0t0,h.q.hL,h.q.hX,h.q.he.1,pp0,bx2t0,lev,h.bi]
        ·linarith only[h.q.hX,h.pay.pos,bx0t0,ie,A,h.so,high.eq,h.q.hL,bx3t0,h.q.hi,h.b0,bx3t5,bx3t1,h.q.hc,g,y,lev]
      ·linarith only[h.b0,ya,h.pay.pos,h.q.hi,h.so,t,pp0,h.q.hX,hg,h.q.he.1,h.q.hL,bx1t0,ut,h.q.hc,y,high.eq,h.q.hv.1,lev]
    ·linarith only[h.b0,pp2,h.q.he.2,h.q.hv.1,t,high.eq,h.q.hv.2,hw,h.so,hg,lev]
    ·linarith only[hg,hw,pp1,high.eq,h.q.hv.2,h.b0,h.q.he.1,t,h.q.hv.1,h.so,lev]
    ·linarith only[pp1,h.q.he.1,high.eq,h.q.hv.2,h.b0,hg,t,h.so,hw,h.q.hv.1,lev]
   ·linarith only[h.q.ha,h.q.he.1,h.so,um,h.b0,h.q.hi,h.pay.pos,t,hg,h.q.hc,l,high.eq,ut,y,h.q.hX,h.q.hv.1,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·have tp4:4≤T+2*u:=by have pole:=h.pay.pole;clear * - pole pp0;omega
     linarith only[tp4,y,h.pay.pos,h.q.hi,h.q.hv.1,x,h.q.ha,h.b0,lev,t,h.so,high.eq,av,h.q.hc,hg,h.q.he.1,h.q.hL]
    ·rcases splitGap53 h.q.hp (by decide) (22) with bx0t0|bx0t0
     ·rcases step53 e (0) with bx1t0|bx1t0
      ·linarith only[h.q.hv.2,high.eq,t,hg,h.q.hv.1,bx0t0,h.q.ha,lev,h.so,bx1t0,h.b0]
      ·linarith only[bx1t0,la,h.q.hL,h.b0,pp0,ut,y,h.pay.pos,h.q.hi,h.q.hv.1,t,h.q.hc,hg,x,high.eq,lev,h.q.ha]
     ·linarith only[x,h.q.hc,ie,h.so,h.q.hi,y,bx0t0,h.b0,t,h.pay.pos,g,h.q.hL,h.q.hv.1,pp0,ut,lev]
    ·linarith only[A,h.q.hi,h.q.hc,h.q.hL,high.eq,h.pay.pos,x,hg,h.so,um,t,h.q.he.2,h.q.hv.1,y,pp2,lev,h.b0]
    ·linarith only[h.q.hv.2,h.b0,h.q.he.1,hg,high.eq,h.so,t,pp1,h.q.hL,pp3,y,h.q.hc,um,x,h.q.hv.1,A,lev]
    ·linarith only[x,h.q.hv.1,h.b0,high.eq,um,h.q.he.1,y,pp3,h.q.hL,A,hg,h.q.hv.2,t,h.q.hc,pp1,h.so,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with bx0t0|bx0t0
      ·rcases step53 e (0) with bx1t0|bx1t0
       ·linarith only[bx0t0,h.q.hv.2,hg,bx1t0,high.w2,h.q.hv.1,high.eq,lev,h.q.ha]
       ·linarith only[y,lm,h.q.hc,s0,pp1,h.q.ha,l,high.eq,h.q.hv.2,bx1t0,h.bi,h.pay.floor,g,av,lev,h.q.hX,t]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with bx1t0|bx1t0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with bx2t0|bx2t0
        ·linarith only[h.q.he.1,g,h.pay.pos,h.bi,h.q.hc,lev,h.q.hX,pp1,t,bx2t0,high.eq,l,h.q.hi,av,y,bx0t0,ay,s0]
        ·rcases step53 u (0) with bx3t0|bx3t0
         ·linarith only[ay,g,s0,h.bi,pp1,lm,l,t,h.q.hc,bx3t0,h.q.he.1,bx1t0,high.eq,h.pay.floor,bx0t0,lev,h.q.hX,y]
         ·rcases splitGap53 h.q.hp (by decide) (22) with bx4t0|bx4t0
          ·rcases step53 e (0) with bx5t0|bx5t0
           ·linarith only[high.eq,bx4t0,high.w5,av,bx5t0,hg,h.q.hv.1,lev,ie,bx3t0]
           ·linarith only[t,h.q.hX,h.bi,h.q.hi,bx5t0,h.pay.pos,h.q.hc,bx0t0,pp1,um,s0,ay,y,high.eq,bx1t0,l,g,lev]
          ·linarith only[h.q.he.1,pp1,h.q.hi,bx4t0,um,y,t,s0,h.q.hX,l,bx1t0,g,high.eq,h.bi,h.q.hc,h.pay.pos,ay,lev]
       ·rcases splitGap53 h.q.hp (by decide) (22) with bx2t0|bx2t0
        ·linarith only[y,pp1,lev,high.w5,s0,um,g,ya,h.bi,h.q.hX,h.pay.floor,bx1t0,h.q.hc,l,bx2t0,t,high.eq,ie]
        ·linarith only[pp1,h.q.hX,bx2t0,um,h.q.hc,high.eq,h.q.he.1,h.q.hi,l,h.bi,y,high.w5,h.pay.pos,s0,t,g,lev]
     ·rcases splitGap53 h.q.hp (by decide) (20) with bx0t0|bx0t0
      ·linarith only[lev,bx0t0,h.q.hv.1,high.w2,h.q.he.2,h.q.hv.2,high.eq,hg,h.q.ha]
      ·rcases step53 e (0) with bx1t0|bx1t0
       ·rcases splitGap53 h.q.hp (by decide) (21) with bx2t0|bx2t0
        ·linarith only[hg,h.q.hv.1,h.q.hv.2,lev,high.w2,high.eq,h.q.ha,bx1t0,bx2t0]
        ·linarith only[h.bi,s0,g,y,pp3,h.q.hc,h.q.hi,pp0,ut,l,h.q.he.1,t,high.eq,bx2t0,h.q.hX,pp1,lev]
       ·linarith only[h.q.hX,l,pp0,y,h.q.hc,ut,bx0t0,g,bx1t0,high.eq,h.q.hi,h.bi,pp2,s0,pp3,t,lev]
     ·rcases splitGap53 h.q.hp (by decide) (20) with bx0t0|bx0t0
      ·linarith only[high.eq,h.q.hv.1,h.q.he.2,h.q.hv.2,high.w2,bx0t0,lev,hg,h.q.ha]
      ·rcases splitGap53 h.q.hp (by decide) (21) with bx1t0|bx1t0
       ·rcases step53 e (0) with bx2t0|bx2t0
        ·linarith only[lev,h.q.hv.2,h.q.hv.1,bx1t0,h.q.ha,high.w2,high.eq,bx2t0,hg]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with bx3t0|bx3t0
         ·rcases step53 k (53) with bx4t0|bx4t0
          ·linarith only[g,s0,lm,pp1,high.eq,h.q.he.2,t,bx4t0,lev]
          ·linarith only[h.bi,bx0t0,h.q.he.2,pp0,s0,t,high.eq,ut,pp3,g,y,h.q.hX,h.q.hc,l,h.q.hi,bx4t0,lev]
         ·linarith only[high.eq,bx3t0,h.q.he.2,h.q.hv.1,h.q.hv.2,ya,bx1t0,high.w5,lev,hg]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with bx2t0|bx2t0
        ·linarith only[bx2t0,g,um,lev,h.q.hX,h.q.hc,A,h.q.hi,h.bi,ay,high.eq,y,pp3,l,t,s0,pp1,bx1t0]
        ·rcases splitGap53 h.q.hp (by decide) (22) with bx3t0|bx3t0
         ·rcases step53 e (0) with bx4t0|bx4t0
          ·linarith only[hg,bx3t0,bx4t0,bx2t0,high.eq,h.q.hv.1,lev,ya,h.q.hv.2,high.w5]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with bx5t0|bx5t0
           ·rcases step53 k (53) with bx6t0|bx6t0
            ·linarith only[lev,high.w5,t,pp1,s0,g,h.q.he.2,bx1t0,bx6t0]
            ·linarith only[ut,pp3,g,pp0,high.eq,h.bi,high.w5,h.q.hX,bx1t0,bx4t0,h.q.hc,bx6t0,h.q.hi,s0,lev,y,l]
           ·linarith only[ya,high.eq,h.q.hv.1,high.w5,hg,h.q.he.2,bx5t0,h.q.hv.2,bx3t0,lev]
         ·linarith only[high.eq,high.w5,h.q.hi,ut,t,s0,bx3t0,pp3,h.q.hX,g,l,y,h.q.hc,h.bi,pp1,pp0,lev]
     ·linarith only[lm,h.q.hX,um,g,pp3,high.eq,t,h.bi,l,h.q.hv.2,y,h.q.he.1,h.q.ha,s0,h.q.hc,lev,A]
     ·linarith only[high.eq,t,A,g,um,h.bi,h.q.hv.2,l,h.q.he.1,pp3,y,h.q.hc,h.q.hX,h.q.ha,s0,lm,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[h.bi,h.q.hX,s05,high.w2,s01,high.eq,h.q.hi,A,s06,t,l,pp3,g,h.q.hc,lev,s0,y]
     ·linarith only[h.q.he.2,s0,h.q.hi,s01,high.w2,pp2]
     ·linarith only[s06,high.w2,s01,h.q.hv.2,s0,pp1]
     ·linarith only[high.w2,pp1,s0,s06,s01,h.q.hv.2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hX,h.bi,h.q.hc,pp1,h.q.hL,high.w5,h.q.he.1,t,y7,high.w2,um,lev,g,high.eq,h.q.hi,h.q.hv.1,h.pay.pos]
     ·linarith only[high.w2,pp0,t,y7,h.q.he.1,h.bi,h.q.hv.1,high.eq,high.w5,h.q.hi,h.q.hc,ut,h.q.hL,h.q.hX,g,pp3,lev]
     ·linarith only[y7,h.q.ha,h.bi,lm,g,pp3,h.q.hi,um,h.q.hL,h.q.hc,h.q.hX,t,h.q.hv.2,high.eq,A,lev,pp1]
     ·linarith only[g,y,high.eq,lm,h.q.hv.2,pp3,um,h.q.hc,A,t,h.q.hL,h.q.hi,h.bi,h.q.he.1,h.q.hX,pp1,lev]
     ·linarith only[h.q.hc,g,h.q.hi,um,pp1,h.q.hL,h.q.hv.2,h.q.hX,h.q.he.1,y,lm,h.bi,pp3,A,high.eq,lev,t]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.pay.pos,h.q.hv.1,um,g,h.q.hL,high.eq,h.q.hX,pp1,lev,h.q.hc,high.w5,high.w2,ge8,h.q.he.1,h.bi,y,h.q.hi]
     ·linarith only[high.eq,h.q.hi,g,h.q.hv.1,pp0,ut,y,pp3,ge8,high.w5,h.q.he.1,h.q.hc,high.w2,h.bi,h.q.hX,h.q.hL,lev]
     ·linarith only[um,h.q.hX,y,high.eq,g,h.q.hc,h.q.hi,pp3,h.q.hv.2,A,ge8,h.q.he.1,h.q.ha,h.bi,lm,h.q.hL,lev]
     ·linarith only[h.q.hi,h.bi,y,lm,A,pp1,h.q.hL,ge8,high.eq,h.q.hv.2,pp3,h.q.hX,h.q.he.1,h.q.hc,um,lev,g]
     ·linarith only[h.q.hi,pp1,lm,h.q.hX,A,g,ge8,y,h.q.hc,h.q.hv.2,h.bi,um,pp3,high.eq,h.q.he.1,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
   ·have tv0:=h.pay.pole.2.2.1 (by clear * - pp0;omega)
    rcases top with bx0t0|⟨bx0t0,bx0t1⟩|bx0t0
    ·linarith only[h.q.hv.1,h.so,h.q.hi,lev,h.pay.pos,high.eq,bx0t0,h.q.hX,h.q.he.1,h.q.ha,h.b0,pp0,um,y,g,cg,h.q.hL]
    ·linarith only[bx0t0,y,um,h.pay.pos,h.q.hi,pp0,bx0t1,h.b0,h.so,high.eq,h.q.hX,h.q.he.1,h.q.ha,h.q.hv.1,cg,lev,g]
    ·linarith only[h.q.hX,lm,h.q.hi,h.q.he.1,pp1,h.bi,cg,h.q.hL,h.pay.pos,y,g,tv0,bx0t0,av,high.eq,high.w2,lev]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1⟩|bx0t0
    ·linarith only[bx0t0,h.pay.pos,h.q.hL,g,h.q.hi,h.q.ha,high.eq,um,lev,h.b0,A,h.q.hv.1,cg,h.so,y,h.q.he.1,h.q.hX]
    ·linarith only[bx0t0,h.q.ha,h.pay.pos,h.so,g,um,bx0t1,y,h.q.he.1,A,h.q.hv.1,high.eq,h.b0,cg,h.q.hX,lev,h.q.hi]
    ·linarith only[lm,ie,h.q.he.1,h.q.hX,pp0,h.bi,y,g,pp3,cg,h.q.hi,bx0t0,h.q.hL,ut,high.eq,high.w2,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·rcases top with bx1t0|⟨bx1t0,bx1t1⟩|bx1t0
     ·linarith only[h.b0,A,h.so,h.q.hL,bx1t0,h.q.hv.1,cg,h.q.hX,um,h.q.he.2,pp2,g,h.pay.floor,high.eq,y,lev,h.q.hi]
     ·linarith only[bx1t0,y,bx1t1,pp2,g,h.q.hv.1,high.eq,um,h.q.hi,h.b0,h.pay.floor,cg,h.q.he.2,h.so,h.q.hX,A,lev]
     ·linarith only[high.eq,pp0,y,h.bi,h.q.hX,bx0t0,g,pp1,ut,cg,h.q.ha,bx1t0,h.q.hi,pp3,h.q.hL,lm,lev]
    ·linarith only[bx0t0,high.w2,bx0t1,h.q.he.2,h.q.hi,pp2]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1⟩|bx0t0
    ·linarith only[cg,A,h.q.hX,um,y,pp1,h.b0,h.q.hL,high.eq,h.q.hv.1,h.q.hv.2,g,bx0t0,h.so,h.q.he.1,lev,pp3]
    ·linarith only[pp3,um,high.eq,bx0t0,h.q.he.1,h.so,bx0t1,h.q.hv.2,g,y,h.q.hv.1,pp1,A,h.b0,cg,h.q.hX,lev]
    ·linarith only[A,h.q.he.1,bx0t0,y,h.q.hL,cg,um,pp3,h.q.hi,h.q.hX,h.q.hv.2,g,lm,high.eq,h.bi,pp1,lev]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1⟩|bx0t0
    ·linarith only[um,h.so,pp3,h.b0,h.q.hL,pp1,h.q.hX,A,y,g,h.q.hv.1,cg,h.q.hv.2,bx0t0,h.q.he.1,lev,high.eq]
    ·linarith only[h.so,high.eq,h.q.he.1,pp1,um,h.q.hv.2,g,pp3,bx0t1,bx0t0,cg,h.q.hX,A,y,h.q.hv.1,h.b0,lev]
    ·linarith only[h.q.hv.2,h.q.hX,h.q.he.1,h.q.hi,cg,lm,y,h.q.hL,A,bx0t0,pp3,g,high.eq,um,pp1,h.bi,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
   ·rcases top with bx0t0|⟨bx0t0,bx0t1,bx0t2⟩|bx0t0
    ·linarith only[cm,g,h.pay.pos,h.b0,h.q.ha,lev,h.q.hv.1,um,h.q.hi,bx0t0,h.q.hX,pp0,h.q.hL,h.q.he.1,high.eq,h.so,y]
    ·linarith only[cm,h.pay.pos,g,pp0,h.so,h.b0,bx0t2,h.q.hi,high.w2,h.q.hv.1,h.q.ha,high.eq,h.q.he.1,y,bx0t1,um,lev]
    ·linarith only[high.eq,cm,h.q.hX,y,high.w2,bx0t0,um,h.q.hi,h.q.hL,h.so,h.b0,g,h.q.hv.1,pp1,h.q.he.1,h.pay.pos,lev]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1,bx0t2⟩|bx0t0
    ·linarith only[high.eq,h.q.hL,y,h.q.ha,A,h.q.hX,h.q.he.1,lev,g,h.pay.pos,h.b0,h.so,bx0t0,h.q.hv.1,h.q.hi,um,cm]
    ·linarith only[g,pp0,high.eq,h.q.he.1,ut,h.b0,bx0t1,h.q.hv.1,high.w2,cm,h.q.hi,h.q.ha,lev,h.pay.pos,bx0t2,h.so,y]
    ·linarith only[h.q.hX,h.q.hi,h.q.hv.1,bx0t0,pp3,h.b0,cm,high.eq,y,g,high.w2,A,h.q.hL,h.so,h.q.he.1,um,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·rcases top with bx1t0|⟨bx1t0,bx1t1,bx1t2⟩|bx1t0
     ·linarith only[h.q.hv.1,A,h.q.hX,um,h.q.hL,cm,h.pay.floor,h.q.hi,lev,h.q.he.2,y,pp2,h.b0,high.eq,h.so,g,bx1t0]
     ·linarith only[g,y,cm,h.pay.pos,h.q.hi,bx1t2,bx1t0,pp1,um,A,pp2,high.eq,bx1t1,h.b0,la,h.q.hv.1,lev]
     ·linarith only[h.q.hX,A,h.bi,lm,h.q.hi,um,pp1,y,cm,h.q.ha,high.eq,pp3,h.q.hL,g,bx0t0,bx1t0,lev]
    ·linarith only[h.q.he.2,high.w2,bx0t0,h.q.hi,pp2,bx0t1]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1,bx0t2⟩|bx0t0
    ·linarith only[g,h.q.hv.1,h.so,pp3,h.q.hL,h.q.he.1,pp1,um,A,h.b0,h.q.hX,cm,high.eq,bx0t0,h.q.hv.2,y,lev]
    ·linarith only[pp0,y,h.q.hX,h.pay.pos,h.q.hv.1,h.q.he.2,h.b0,ut,pp1,bx0t0,ie,g,bx0t1,high.eq,cm,h.so,lev]
    ·linarith only[h.q.hi,h.q.he.1,cm,A,bx0t0,y,g,um,lm,h.bi,h.q.hX,high.eq,h.q.hv.2,pp3,pp1,h.q.hL,lev]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1,bx0t2⟩|bx0t0
    ·linarith only[h.q.hv.1,bx0t0,A,y,h.so,um,pp1,high.eq,pp3,cm,g,h.q.hv.2,h.q.hX,h.q.hL,h.b0,h.q.he.1,lev]
    ·linarith only[pp0,cm,h.q.hX,bx0t1,high.eq,bx0t0,h.pay.pos,y,h.so,ut,h.q.hv.1,g,h.q.he.2,h.b0,pp1,ie,lev]
    ·linarith only[y,h.q.hv.2,pp3,h.bi,h.q.hL,A,lm,high.eq,pp1,um,g,h.q.he.1,h.q.hX,h.q.hi,cm,bx0t0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hv.1,cm,h.q.hL,ut,high.eq,y,h.so,h.b0,h.pay.pos,h.q.hX,h.q.hi,high.w2,h.q.he.1,av,cg,lev,h.q.ha]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
