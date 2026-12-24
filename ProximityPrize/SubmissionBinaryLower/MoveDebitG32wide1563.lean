import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG32wide15:Rules53 .g 32 ⟨763740088593,763740088593,-726682236520,198895262608,401523142718,-600418404225,-143090902550,0,37192753485,691742796789,10923694623,87254825700,-213715569519,0,20451282433,8197421081,11924241861⟩:=by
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
   linarith only[h.q.hr,ue,A,h.q.hc,h.pay.pos,h.q.hi,t,l,x,y,ezr,erz,re]
  ·rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[pp1,t,h.q.ha,h.q.hX,lev,h.q.he.1,um,h.q.hi,erz,h.q.hr,h.q.hc,h.q.hL,h.pay.pos,h.q.hv.1,y]
   ·linarith only[y,rb,um,re,pp1,h.q.hL,t,h.q.hv.2,h.q.he.2,h.limit,h.q.hX,h.q.hc,pp0,h.q.hi,lev]
   ·linarith only[t,h.q.hL,h.q.hX,ut,h.q.hr,pp3,erz,h.q.hi,h.q.he.1,y,pp0,h.q.hv.1,h.q.hc,h.limit,lev]
   ·linarith only[h.q.hc,h.q.hL,h.limit,re,h.q.hr,y,t,pp3,A,erz,h.q.hi,h.q.hX,h.q.hv.2,lev,ezr]
   ·linarith only[erz,h.q.hc,h.q.hv.1,h.q.hX,y,pp3,ut,pp0,h.q.ha,h.q.he.1,az,h.q.hv.2,t,h.q.hL,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·linarith only[re,h.q.hL,h.q.hX,erz,h.q.hc,pp0,h.pay.common63,h.limit,lev,y,bx0t0,h.q.hi,t,pp3,ut]
    ·linarith only[A,erz,y,ezr,h.q.hL,t,pp3,h.q.hi,h.q.hc,lev,h.q.hX,h.q.he.1,un,bx0t1,bx0t0]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·linarith only[pp3,pp0,t,h.q.hc,y,erz,lev,h.q.hi,h.q.hX,h.q.hL,bx0t0,re,h.pay.common63,ut,h.limit]
    ·linarith only[h.q.hi,h.q.hL,bx0t1,bx0t0,t,y,ezr,erz,h.q.hX,h.q.he.1,h.q.hc,un,pp3,A,lev]
  ·linarith only[av,rb,h.q.hc,h.q.hL,A,h.q.hv.1,h.q.he.1,h.q.hX,t,h.pay.floor,erz,y,h.q.hv.2,ezr,lev]
  ·linarith only[h.q.hL,h.q.hv.2,h.pay.pos,rb,erz,h.q.he.2,t,y,h.q.hr,um,h.q.hc,h.q.hv.1,h.q.hX,lev]
  ·linarith only[h.b0,t,h.q.he.2,h.q.hv.2,h.q.hc,h.pay.pos,uv,h.so,ut,y,kwz,h.q.hL,h.q.hX,h.q.hi,lev]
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
   ·linarith only[h.b0,h.q.he.1,y,h.q.hX,s0,h.q.hc,hg,h.q.hi,h.q.hv.2,um,A,h.q.hL,h.pay.pos,h.so,lev,h.q.hK]
   ·linarith only[h.q.hX,h.b0,h.q.hc,h.pay.pos,h.q.hv.1,y,t,ie,A,h.so,um,hg,s0,h.q.hL,h.q.hi,h.q.ha,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hX,h.q.hL,h.q.hi,um,t,h.q.hc,y,h.q.he.1,h.b0,hg,h.pay.pos,h.so,A,s0,h.q.hv.2,lev]
   ·linarith only[y,h.pay.pos,h.q.hc,h.q.hi,um,h.so,ie,A,h.q.ha,s0,t,h.q.hX,h.b0,h.q.hv.1,h.q.hL,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.so,h.q.hv.2,h.b0,h.pay.pos,hg,s0,h.q.hc,A,h.q.hL,um,h.q.hX,h.q.hi,y,h.q.he.1,t,lev]
   ·linarith only[av,h.q.hc,h.q.ha,h.q.hL,gr,h.b0,hg,h.so,h.q.hX,h.q.he.1,s0,ut,h.pay.pos,A,y,h.q.hi,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.ha,h.q.hc,A,h.q.hv.2,h.q.hX,h.q.hi,t,s0,hg,h.pay.floor,um,h.q.he.1,hw,y,h.q.hL,lev]
   ·linarith only[um,y,h.q.ha,h.q.he.1,h.pay.floor,t,h.q.hc,hg,h.q.hL,h.q.hv.2,h.q.hX,A,hw,gr,h.q.hi,lev]
  ·rcases hf with s0|s0
   ·linarith only[hw,t,h.q.he.1,h.q.hi,h.q.hL,h.pay.floor,um,A,hg,h.q.hX,s0,y,h.q.hv.2,h.q.ha,lev,h.q.hc]
   ·linarith only[h.pay.floor,h.q.hX,h.q.ha,gr,h.q.hi,h.q.hL,y,h.q.hv.2,hg,t,hw,h.q.hc,A,um,h.q.he.1,lev]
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
    ·linarith only[A,h.q.hc,s0,h.pay.pos,hg,xmu,h.q.hi,um,h.so,hk,h.b0,t,h.q.he.1,h.q.hv.1,lmu,h.q.ha,y,lev]
    ·linarith only[lmu,h.q.hc,h.q.he.1,h.q.hi,t,h.b0,hk,A,xmu,y,s0,h.q.hv.2,h.so,um,h.pay.pos,hg,lev]
   ·rcases nu with s0|s0
    ·linarith only[um,y,h.pay.pos,l,h.q.hi,h.q.ha,hg,A,hk,h.q.hv.1,s0,xmu,h.b0,h.so,h.q.hc,h.q.he.1,t,lev]
    ·linarith only[h.b0,A,hk,h.q.he.1,l,um,hg,t,y,h.q.hi,h.q.hv.2,xmu,h.q.hc,h.so,h.pay.pos,s0,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.so,h.b0,hk,h.pay.pos,h.q.hv.1,h.q.ha,h.q.hi,y,s0,um,xmu,h.q.hc,A,hg,lmu,t,h.q.he.1,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.he.1,A,h.q.hc,hg,y,xmu,um,s0,hk,lmu,h.q.hi,h.pay.pos,h.b0,h.so,s1,t,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[A,hk,y,t,s1,h.pay.pos,s16,s15,lmu,h.b0,h.q.hi,hg,h.q.hc,s0,h.so,xmu,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.b0,h.q.hc,h.q.hr,h.so,x,uk,h.q.hi,ut,hk,h.q.he.1,g,h.pay.pos,s0,l,y,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s0,s05,A,s06,s07,y,g,x,h.pay.pos,h.b0,hk,l,h.q.hi,h.so,h.q.hc,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[ut,s0,cm,h.so,h.q.hi,h.pay.pos,hk,av,h.q.ha,hL,lmu,y,h.b0,xmu,h.q.hv.1,g,h.q.he.1,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.so,um,h.pay.pos,h.q.hi,h.q.he.1,s0,y,h.b0,h.q.hv.2,hk,s1,lmu,A,xmu,g,cm,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[xmu,h.q.hv.2,h.b0,s1,h.so,um,h.q.he.1,y,h.q.hr,A,s21,hk,g,s0,h.q.hi,h.pay.pos,lev]
     ·linarith only[h.b0,h.q.he.1,cm,h.so,h.pay.pos,s0,xmu,h.q.hr,hk,s2,h.q.hv.2,s1,h.q.hi,A,um,y,lev]
     ·linarith only[h.q.he.1,h.q.hr,s2,xmu,um,s1,h.q.hv.2,s21,h.pay.pos,h.b0,h.q.hi,h.so,s0,hk,A,y,lev]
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
   ·linarith only[h.b0,t,h.q.hv.2,high.eq,hg,h.so,h.q.hv.1,hw,h.q.ha,lev]
   ·linarith only[h.b0,h.q.ha,hg,high.eq,hw,t,h.q.hv.1,h.so,h.q.hv.2,lev]
   ·linarith only[high.eq,t,um,l,h.q.ha,h.b0,hw,hg,h.q.hc,h.so,h.q.hX,h.q.hv.1,y,h.pay.pos,A,ie,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·have tp4:4≤T+2*u:=by have pole:=h.pay.pole;clear * - pole pp0;omega
     linarith only[h.q.hL,h.b0,h.so,h.q.he.1,y,lev,hg,t,h.q.hX,high.eq,tp4,h.q.hc,h.q.hv.1,h.q.hi,av,h.q.ha,h.pay.pos]
    ·rcases splitGap53 h.q.hp (by decide) (14) with bx0t0|bx0t0
     ·rcases step53 e (0) with bx1t0|bx1t0
      ·linarith only[bx1t0,h.q.ha,high.eq,h.q.hv.1,h.q.hv.2,h.so,h.b0,hg,lev,bx0t0,t]
      ·linarith only[t,h.pay.pos,hg,h.q.hc,bx1t0,la,h.q.hL,high.eq,h.q.hi,ut,y,h.q.ha,h.b0,pp0,lev,h.q.hX,h.q.hv.1]
     ·linarith only[h.q.hL,pp0,h.b0,ut,t,h.q.hi,h.so,ie,g,h.q.hv.1,h.q.hX,bx0t0,h.q.hc,h.pay.pos,y,lev]
    ·linarith only[h.q.he.2,hg,high.eq,h.b0,h.so,h.q.hv.2,hw,t,pp2,h.q.hv.1,lev]
    ·linarith only[pp1,h.q.he.1,hg,t,high.eq,h.so,hw,h.q.hv.1,h.b0,h.q.hv.2,lev]
    ·linarith only[hw,hg,pp1,high.eq,t,h.q.hv.1,h.q.he.1,h.b0,h.q.hv.2,h.so,lev]
   ·linarith only[l,hg,ut,y,h.so,um,t,h.q.hX,h.q.ha,high.eq,h.q.he.1,h.b0,h.pay.pos,h.q.hv.1,h.q.hc,h.q.hi,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·have tp4:4≤T+2*u:=by have pole:=h.pay.pole;clear * - pole pp0;omega
     linarith only[h.q.hv.1,h.so,lev,x,high.eq,h.pay.pos,h.q.ha,h.q.hc,hg,h.q.he.1,y,av,tp4,t,h.q.hL,h.q.hi,h.b0]
    ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx1t0|bx1t0
      ·linarith only[t,h.q.he.2,lev,h.q.ha,h.q.hv.2,high.eq,h.q.hv.1,h.so,h.b0,hg,bx1t0]
      ·rcases step53 e (0) with bx2t0|bx2t0
       ·rcases splitGap53 h.q.hp (by decide) (11) with bx3t0|bx3t0
        ·linarith only[t,h.q.hv.1,lev,bx3t0,bx2t0,h.so,h.q.ha,high.eq,hg,ie,h.b0]
        ·linarith only[bx3t0,bx0t0,h.q.hL,t,h.q.he.1,A,g,h.q.hc,h.q.hi,h.so,x,y,lev,h.pay.pos,um,h.b0]
       ·linarith only[x,h.q.hi,t,h.q.hL,g,h.q.hc,bx1t0,y,bx0t0,bx2t0,h.pay.pos,h.so,h.b0,ut,pp0,lev]
     ·linarith only[x,h.b0,bx0t5,A,h.so,bx0t1,y,ie,hg,h.q.hc,h.q.hi,h.pay.pos,bx0t0,h.q.hL,t,lev,high.eq]
    ·linarith only[high.eq,h.q.hc,h.q.hi,h.q.he.2,x,t,A,pp2,h.b0,h.q.hL,y,h.q.hv.1,h.pay.pos,hg,h.so,um,lev]
    ·linarith only[high.eq,pp1,y,hg,x,A,h.so,h.q.hL,pp3,h.b0,t,um,h.q.he.1,h.q.hv.2,lev,h.q.hv.1,h.q.hc]
    ·linarith only[um,h.q.hv.2,pp1,pp3,h.q.he.1,x,h.so,high.eq,A,hg,h.q.hL,h.q.hv.1,y,h.b0,t,h.q.hc,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[lev,h.q.he.2,h.q.hX,h.q.hv.1,high.w2,hg,t,pp1,high.eq,l,h.q.ha,h.pay.pos,h.q.hc,bx0t0,y,um]
      ·linarith only[h.q.hX,h.q.he.1,ie,y,h.q.hc,g,lm,s0,bx0t0,av,h.pay.floor,pp1,l,high.eq,t,lev]
     ·rcases step53 b (0) with bx0t0|bx0t0
      ·rcases splitGap53 h.q.hp (by decide) (10) with bx1t0|bx1t0
       ·linarith only[pp0,h.q.hc,h.q.ha,h.q.he.2,pp3,high.eq,bx1t0,high.w2,h.q.hv.1,l,ut,h.q.hX,y,t,g,lev]
       ·linarith only[h.q.hc,y,bx1t0,l,ut,pp1,high.eq,g,pp3,pp0,h.q.hX,s0,t,h.q.hi,h.q.he.1,lev]
      ·linarith only[pp0,ie,bx0t0,t,h.q.hc,h.q.hX,ut,lm,h.q.hv.1,g,high.eq,pp3,high.w2,l,y,lev,h.bi]
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[pp1,h.q.ha,high.eq,h.q.hv.1,lev,bx0t0,high.w2,h.q.he.2,hg]
      ·linarith only[bx0t0,pp1,h.q.hc,y,g,pp3,l,h.q.hi,lm,t,lev,high.eq,pp0,h.q.hX,ut,s0]
     ·linarith only[pp3,t,y,l,high.eq,um,h.q.hc,g,h.q.ha,h.q.hv.2,lm,h.q.hX,A,h.q.he.1,s0,lev]
     ·linarith only[h.q.hv.2,high.eq,t,g,s0,h.q.he.1,h.q.ha,um,lm,A,y,lev,h.q.hc,l,h.q.hX,pp3]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[l,high.eq,h.q.hc,h.q.hX,s0,h.q.hi,A,s05,s01,g,s06,y,high.w2,t,pp3,lev]
     ·linarith only[high.w2,h.q.he.2,s0,h.q.hi,s01,pp2]
     ·linarith only[pp1,s06,h.q.hv.2,s01,s0,high.w2]
     ·linarith only[s0,pp1,h.q.hv.2,s01,s06,high.w2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[high.w5,h.q.hL,lev,pp1,h.q.he.1,h.q.hv.1,g,h.q.hi,h.q.hc,h.q.hX,um,t,high.eq,y7,high.w2,h.pay.pos]
     ·linarith only[h.q.hi,pp3,high.eq,pp0,y7,h.q.he.1,t,high.w5,high.w2,h.q.hX,ut,g,h.q.hc,h.q.hv.1,h.q.hL,lev]
     ·linarith only[h.q.ha,pp1,h.q.hX,t,h.q.hL,pp3,h.q.hv.2,pp0,high.eq,ut,h.q.hc,g,lm,h.q.hi,y7,lev]
     ·linarith only[h.q.hv.2,h.q.he.1,lm,h.q.hL,pp1,pp3,g,h.q.hX,h.q.hi,t,A,y,high.eq,um,h.q.hc,lev]
     ·linarith only[pp3,g,h.q.hi,y,t,lm,h.q.hL,h.q.hv.2,h.q.hc,um,high.eq,h.q.hX,h.q.he.1,A,pp1,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp1,h.pay.pos,h.q.hv.1,h.q.hi,lev,y,ge8,um,h.q.he.1,h.q.hL,h.q.hX,high.w2,high.eq,h.q.hc,high.w5,g]
     ·linarith only[h.q.hi,h.q.hc,h.q.hv.1,g,high.w5,high.eq,h.q.he.1,ut,ge8,high.w2,y,pp0,h.q.hX,pp3,h.q.hL,lev]
     ·linarith only[ge8,lm,um,A,h.q.ha,h.q.hi,h.q.hv.2,h.q.hX,h.q.he.1,high.eq,h.q.hc,y,pp3,h.q.hL,g,lev]
     ·linarith only[um,ge8,A,pp3,h.q.he.1,h.q.hL,h.q.hX,lm,h.q.hi,y,g,pp1,h.q.hv.2,lev,h.q.hc,high.eq]
     ·linarith only[ge8,um,h.q.hc,high.eq,h.q.hX,A,pp1,pp3,y,g,h.q.hi,h.q.hL,h.q.hv.2,h.q.he.1,lm,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
   ·have tp4:4≤T+2*u:=by have pole:=h.pay.pole;clear * - pole pp0;omega
    linarith only[h.pay.pos,lev,high.w2,tp4,h.so,h.q.hX,av,g,cg,h.b0,pp0,h.q.hL,high.eq,h.q.he.1,h.q.hv.1,h.q.hi,y]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1⟩|bx0t0
    ·linarith only[g,h.q.ha,h.q.he.1,h.q.hi,h.b0,high.eq,cg,h.q.hL,y,h.pay.pos,h.so,bx0t0,A,h.q.hX,lev,um,h.q.hv.1]
    ·linarith only[y,high.eq,um,h.q.hi,h.q.ha,h.so,g,h.pay.pos,bx0t0,h.q.hv.1,h.q.he.1,A,cg,lev,h.b0,bx0t1,h.q.hX]
    ·linarith only[g,h.q.hv.1,y,high.w2,h.q.hL,pp0,ut,cg,bx0t0,h.so,h.b0,h.q.hi,pp3,high.eq,h.q.hX,h.q.he.1,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·rcases top with bx1t0|⟨bx1t0,bx1t1⟩|bx1t0
     ·linarith only[h.q.hv.1,h.b0,h.q.hL,cg,h.q.hv.2,pp2,h.q.hX,bx1t0,A,g,um,lev,h.pay.floor,high.eq,y,h.q.he.2,h.so]
     ·linarith only[y,h.b0,g,h.pay.pos,cg,bx1t0,bx1t1,A,h.q.he.2,h.q.hX,um,pp2,h.q.hv.1,high.eq,h.q.hi,h.so,lev]
     ·linarith only[h.q.ha,lm,bx1t0,h.q.hX,y,A,g,h.q.hL,bx0t0,um,h.q.hi,cg,pp1,pp3,high.eq,lev]
    ·linarith only[bx0t0,pp2,h.q.hi,bx0t1,high.w2,h.q.he.2]
   ·linarith only[h.q.hi,cg,h.q.hL,h.q.hX,h.q.he.1,high.eq,h.so,g,ut,lm,lev,pp0,ie,y,h.pay.pos,h.b0,pp1]
   ·linarith only[h.q.hL,h.b0,h.q.hi,y,h.q.hX,pp1,ut,pp0,h.q.he.1,ie,h.so,g,h.pay.pos,lm,cg,lev,high.eq]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
   ·have tp4:4≤T+2*u:=by have pole:=h.pay.pole;clear * - pole pp0;omega
    linarith only[high.eq,av,h.q.hX,h.so,tp4,lm,h.pay.pos,h.q.hL,high.w2,h.q.hv.1,h.b0,h.q.hi,lev,y,cm,h.q.he.1,g]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·rcases top with bx1t0|⟨bx1t0,bx1t1,bx1t2⟩|bx1t0
     ·linarith only[h.q.he.1,um,high.eq,h.q.hi,h.q.hv.1,h.q.hL,h.pay.pos,h.q.ha,h.q.hX,h.b0,y,bx1t0,lev,h.so,g,cm,A]
     ·linarith only[g,h.q.hv.1,um,y,high.w2,h.q.hX,cm,h.so,h.q.ha,h.q.he.1,bx1t1,h.b0,h.pay.pos,A,h.q.hi,high.eq,lev]
     ·linarith only[h.q.hv.1,pp3,um,high.eq,h.q.hL,g,h.b0,h.q.hi,y,h.so,high.w2,h.q.he.1,h.q.hX,bx1t0,A,cm,lev]
    ·linarith only[h.pay.pos,bx0t0,h.b0,g,h.q.hi,bx0t5,h.so,bx0t1,A,high.eq,y,ie,high.w2,h.q.hX,h.q.hL,cm,lev]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1,bx0t2⟩|bx0t0
    ·linarith only[high.eq,h.q.hv.1,pp2,h.so,h.q.hL,um,h.q.hX,cm,h.q.hv.2,lev,h.b0,g,A,h.q.he.2,h.pay.floor,y,bx0t0]
    ·linarith only[h.q.hv.1,cm,g,pp2,la,um,h.q.hX,h.q.hi,high.eq,A,pp1,h.b0,y,h.pay.pos,bx0t1,bx0t0,lev]
    ·linarith only[g,y,A,h.q.hX,h.q.ha,cm,high.eq,um,bx0t0,h.q.hL,h.q.he.1,pp3,h.q.hi,lev,lm,h.q.hv.2]
   ·linarith only[ie,high.eq,h.q.hi,pp0,h.q.hL,h.q.hX,cm,h.pay.pos,g,ut,pp1,h.so,lm,h.q.he.1,y,h.b0,lev]
   ·linarith only[h.b0,high.eq,pp1,y,g,ut,ie,lm,cm,h.q.hX,pp0,h.so,h.q.he.1,h.q.hL,h.pay.pos,h.q.hi,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.so,h.q.he.1,h.q.hi,h.b0,av,high.w2,cg,h.q.hX,cm,h.pay.pos,ut,y,high.eq,h.q.hL,h.q.ha,h.q.hv.1,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
