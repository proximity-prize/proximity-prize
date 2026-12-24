import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG64w005xlong:Rules53 .g 64 ⟨773146855471,773146855471,-736972010724,180509204849,428376566570,-608885770317,-137665150345,0,29934464462,212116236050,11077646734,74605369014,-216489164905,0,18438257686,1448531445,15376726670⟩:=by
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
   linarith only[h.b0,h.q.hi,t,h.q.hc,l,ut,re,ezr,erz,h.so,h.pay.pos,h.q.hv.1,x,y]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[av,lev,h.pay.pos,h.limit,y,pp1,h.q.hi,h.q.hv.1,h.q.hc,erz,h.q.he.2,t,h.q.hr,h.q.hX,h.q.hL]
   ·linarith only[re,t,um,y,h.limit,rb,h.q.hv.2,h.q.hL,h.q.hi,pp1,h.q.hc,pp0,h.q.he.2,lev,h.q.hX]
   ·linarith only[t,um,pp3,h.q.hi,h.q.hc,A,h.q.hr,h.q.hv.1,h.q.he.1,erz,h.q.hL,h.q.hX,h.limit,y,lev]
   ·linarith only[un,h.q.he.2,ezr,h.q.hX,pp3,h.limit,re,h.q.hL,erz,y,A,h.q.hc,t,h.q.hi,lev]
   ·linarith only[h.q.hX,h.q.hL,h.q.hc,h.q.ha,t,erz,h.q.hv.1,A,y,az,um,h.q.hr,pp3,ez,lev]
   ·linarith only[h.q.hX,h.q.hL,y,rb,re,un,h.q.hc,pp3,t,ezr,ez,h.limit,A,h.q.hi,lev]
   ·linarith only[h.q.he.2,un,h.q.hL,erz,y,pp3,h.q.hX,h.q.hi,A,h.q.hv.2,t,h.q.hc,h.limit,ezr,lev]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.hX,h.q.hc,h.q.ha,pp1,h.q.hL,y,h.q.hr,erz,lev,h.q.hi,h.q.he.2,um,h.q.hv.1,h.pay.pos,t]
   ·linarith only[y,rb,t,h.q.he.2,h.limit,pp0,h.q.hv.2,h.q.hi,pp1,um,h.q.hL,h.q.hc,h.q.hX,re,lev]
   ·linarith only[h.limit,erz,h.q.hL,h.q.he.1,h.q.hr,ut,h.q.hv.1,pp0,h.q.hc,y,pp3,h.q.hX,lev,h.q.hi,t]
   ·linarith only[ezr,h.q.he.2,h.q.hv.2,erz,pp3,h.q.hc,y,A,h.q.hi,h.q.hX,h.limit,h.q.hL,h.q.hr,t,lev]
   ·linarith only[A,az,h.q.hX,h.q.hL,av,ez,t,ut,h.q.hv.2,erz,y,pp3,h.q.hc,lev,h.q.hv.1]
   ·linarith only[y,h.pay.pos,t,h.q.hX,h.q.hc,h.q.hr,h.q.hL,pp3,h.q.hv.2,h.limit,h.q.he.2,ezr,A,h.q.hi,lev]
   ·linarith only[t,h.q.hc,re,pp0,h.q.hv.2,ut,h.so,pp3,h.q.he.2,y,h.b0,h.q.hX,h.limit,h.q.hi,h.q.hL,lev]
  ·linarith only[h.q.hc,h.q.hv.2,rb,t,h.q.he.2,h.q.hv.1,h.q.hL,h.q.hX,y,um,h.pay.pos,erz,h.q.hr,lev]
  ·linarith only[h.q.hL,A,y,h.q.he.2,kwz,h.pay.pos,h.q.hc,h.so,h.q.hi,h.q.hv.2,h.b0,t,um,h.q.hX,lev]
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
   ·linarith only[h.q.hK,ut,h.q.he.2,h.q.hc,h.q.hi,h.q.hv.2,h.q.ha,hg,h.q.hX,y,h.pay.floor,uk,lf,h.q.hL,s0,lev]
   ·linarith only[h.q.hi,h.q.hv.1,h.q.he.2,h.q.ha,A,s0,hg,h.pay.pos,h.q.hc,h.b0,h.q.hL,t,y,h.q.hX,h.so,um,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,s0,h.q.hc,y,h.b0,hg,h.q.hX,h.q.hi,um,h.q.he.2,t,h.pay.pos,A,h.so,h.q.hL,lev]
   ·linarith only[av,h.q.hi,h.q.hc,h.pay.pos,hg,t,ut,h.q.hX,h.q.hL,h.b0,h.q.hv.1,h.so,h.q.he.2,y,s0,h.q.ha,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hc,t,hg,um,s0,h.so,A,h.pay.pos,h.q.he.2,h.b0,h.q.hL,h.q.hi,h.q.hv.2,y,h.q.hX,lev]
   ·linarith only[h.q.hi,h.q.ha,s0,ut,h.q.hL,her,t,h.pay.pos,h.b0,y,h.so,h.q.he.2,cm,av,h.q.hv.2,h.q.hX,lev]
  ·rcases hf with s0|s0
   ·linarith only[hw,h.q.he.2,h.pay.floor,A,s0,hg,y,h.q.hi,um,h.q.hL,h.q.hX,h.q.hv.2,t,h.q.hc,h.q.ha,lev]
   ·linarith only[h.q.hc,A,t,h.q.ha,h.q.hL,um,hg,h.q.hv.2,y,h.pay.floor,h.q.hi,gr,h.q.he.2,h.q.hX,hw,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hL,um,h.q.hX,h.q.hv.2,h.pay.floor,hg,h.q.hi,y,s0,h.q.ha,h.q.he.2,h.q.hc,A,hw,t,lev]
   ·linarith only[t,h.q.he.2,h.q.hv.2,y,h.q.hi,h.q.hc,hg,h.q.hX,h.q.hL,h.q.ha,um,hw,A,h.pay.floor,gr,lev]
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
    ·linarith only[h.pay.pos,um,h.q.hv.1,xmu,y,h.b0,h.so,t,lmu,h.q.he.2,s0,hg,h.q.hc,hk,h.q.hi,h.q.ha,A,lev]
    ·linarith only[um,h.so,y,h.q.he.2,hk,hg,h.pay.pos,h.q.hv.2,h.q.hc,s0,h.b0,A,h.q.hi,xmu,lmu,t,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hc,t,um,y,hg,h.q.hv.1,xmu,h.b0,h.so,A,l,h.q.hi,hk,h.q.ha,s0,h.pay.pos,h.q.he.2,lev]
    ·linarith only[h.q.he.2,um,xmu,hg,s0,h.q.hc,y,h.q.hi,t,h.so,l,h.q.hv.2,h.pay.pos,A,h.b0,hk,lev]
   ·rcases nu with s0|s0
    ·linarith only[t,A,xmu,lmu,h.q.hi,h.q.ha,h.b0,y,s0,hk,um,h.q.he.2,h.so,hg,h.q.hv.1,h.q.hc,h.pay.pos,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lmu,xmu,h.q.he.2,hk,t,s0,hg,y,h.so,h.pay.pos,s1,um,h.q.hc,h.b0,A,h.q.hi,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[h.q.hi,h.b0,y,h.so,lmu,h.q.he.2,s0,A,s1,xmu,s15,h.pay.pos,t,hk,h.q.hc,hg,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[g,h.q.hi,l,h.pay.pos,h.b0,s0,ut,h.q.hc,uk,x,re,y,hk,h.so,ue,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[hk,h.pay.pos,h.b0,h.q.hc,s07,s0,y,s05,h.so,A,g,h.q.hi,x,l,h.q.he.2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.hi,h.b0,av,h.q.ha,cm,h.so,lmu,xmu,h.q.hv.1,s0,g,hk,ut,h.pay.pos,h.q.he.2,y,hL,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[xmu,h.q.hv.2,A,h.pay.pos,s1,h.so,h.q.hi,h.b0,cm,um,h.q.he.2,lmu,y,s0,hk,g,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[um,s1,g,h.pay.pos,re,hk,y,s0,h.q.hv.2,h.q.hi,h.q.he.2,s21,h.so,A,xmu,h.b0,lev]
     ·linarith only[re,h.q.he.2,y,um,s1,cm,h.q.hv.2,s0,h.pay.pos,h.q.hi,A,h.so,s2,hk,h.b0,xmu,lev]
     ·linarith only[h.b0,re,s2,y,hk,h.q.he.2,s0,h.q.hv.2,h.so,A,xmu,h.pay.pos,s1,s21,h.q.hi,um,lev]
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
   ·linarith only[t,hg,h.b0,h.q.ha,h.so,h.q.hv.1,high.eq,h.q.hv.2,hw,lev]
   ·linarith only[high.eq,h.so,hg,t,hw,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,lev]
   ·linarith only[t,um,h.q.hv.1,hg,h.q.ha,h.q.hc,high.eq,y,h.b0,h.q.he.2,hw,A,l,h.q.hX,h.so,h.pay.pos,lev]
   ·linarith only[h.b0,h.q.he.2,h.q.hc,t,h.q.ha,high.eq,h.q.hX,la,av,h.q.hv.1,h.pay.pos,ut,h.q.hi,h.q.hL,y,hg,lev]
   ·linarith only[l,A,hg,h.q.hc,t,h.q.hi,h.q.hX,h.q.hv.1,high.eq,um,h.q.ha,y,h.q.he.2,h.b0,h.pay.pos,h.so,lev]
   ·linarith only[high.eq,ut,h.q.he.2,h.q.hv.1,h.q.hL,h.pay.pos,x,hg,t,la,h.b0,h.q.hi,y,h.q.hc,h.q.ha,av,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[y,g,h.q.ha,pp1,h.q.he.2,lev,high.eq,h.pay.floor,h.q.hc,t,lm,s0,h.q.hv.2,av,l,h.q.hX]
     ·linarith only[h.q.ha,s0,ut,l,h.q.he.2,h.q.hX,h.q.hv.2,high.eq,t,h.q.hc,lm,y,pp0,g,pp3,lev]
     ·linarith only[h.q.hi,h.q.he.2,lm,h.q.ha,g,high.eq,pp3,pp0,s0,ut,h.q.hc,y,l,t,h.q.hX,lev]
     ·linarith only[h.q.he.1,high.eq,um,lm,pp3,s0,h.q.hv.2,h.q.hX,h.q.hc,t,y,h.q.ha,A,l,lev,g]
     ·linarith only[um,t,y,h.q.hX,A,h.q.he.1,lm,high.eq,h.q.ha,h.q.hc,g,h.q.hv.2,pp3,l,s0,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[t,lev,y,s0,pp3,h.q.hi,s01,h.q.hX,high.w2,high.eq,l,A,s05,h.q.hc,h.q.he.2,g]
     ·linarith only[h.q.hi,high.w2,s01,h.q.he.2,s0,pp2]
     ·linarith only[h.q.hv.2,s01,s06,high.w2,s0,pp1]
     ·linarith only[pp1,high.w2,h.q.hv.2,s01,s0,s06]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hi,lev,t,uv,pp1,av,g,h.q.hL,high.w2,lm,h.q.hX,h.q.he.2,high.eq,h.pay.pos,y7,h.q.hc]
     ·linarith only[pp0,h.q.hv.1,ut,high.eq,h.q.hX,pp3,h.q.hc,y7,h.q.hL,h.q.he.2,t,h.q.hi,g,high.w5,high.w2,lev]
     ·linarith only[h.q.hi,lm,t,h.q.hc,h.q.ha,um,high.eq,g,h.q.he.2,h.q.hX,h.q.hv.2,h.q.hL,pp3,y7,A,lev]
     ·linarith only[um,A,h.q.hv.1,high.eq,lm,h.q.hc,g,h.q.hv.2,h.q.he.1,pp1,t,pp3,y,h.q.hL,h.q.hX,lev]
     ·linarith only[um,pp3,A,h.q.hv.1,lm,h.q.hX,g,h.q.he.1,high.eq,y,h.q.hL,pp1,h.q.hc,t,h.q.hv.2,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[g,um,h.q.hc,lev,h.q.hL,pp1,y,h.q.hi,h.q.he.2,ge8,high.w5,h.q.hv.1,high.eq,high.w2,h.q.hX,h.pay.pos]
     ·linarith only[pp0,h.q.hL,ut,g,y,h.q.he.2,ge8,h.q.hv.1,pp3,h.q.hc,high.eq,h.q.hX,high.w5,high.w2,lev,h.q.hi]
     ·linarith only[h.q.hv.2,y,h.q.hi,h.q.ha,h.q.hc,h.q.he.2,g,lm,h.q.hL,A,h.q.hX,pp3,high.eq,um,lev,ge8]
     ·linarith only[h.q.hc,ge8,pp1,high.eq,um,h.q.hL,A,h.q.hv.2,h.q.hv.1,y,h.q.hX,g,pp3,lm,h.q.he.1,lev]
     ·linarith only[h.q.hX,y,A,pp3,um,h.q.hL,h.q.hc,ge8,h.q.hv.2,h.q.hv.1,h.q.he.1,g,pp1,lm,high.eq,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[la,high.eq,h.b0,h.q.hL,lm,A,high.w2,h.q.hi,av,g,y,h.q.he.2,h.q.hX,h.pay.pos,cg,lev,ut]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[ut,h.pay.pos,h.b0,um,h.q.he.2,h.q.hv.1,h.q.ha,high.w2,cm,h.q.hL,h.q.hi,y,high.eq,h.q.hX,g,h.so,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.b0,cg,h.q.hL,h.q.hv.1,um,h.q.hi,h.q.he.2,high.eq,high.w2,y,g,h.pay.pos,A,h.so,h.q.ha,h.q.hX,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
