import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG64wide03:Rules53 .g 64 ⟨349716799716,349716799716,-338008432902,80027848247,199230658876,-279258506022,-59486734450,0,14363409062,195503888519,5080625251,34295253519,-104508552253,0,9638254910,1399845947,6861777220⟩:=by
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
   linarith only[h.q.hi,x,re,t,ezr,erz,ue,h.q.hr,A,y,h.q.hc,l,h.pay.pos]
  ·rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.he.1,h.q.hv.1,t,h.q.hL,um,pp1,h.pay.floor,erz,y,h.q.hr,h.q.hX,lev,h.q.hv.2,h.q.ha,h.q.hc]
   ·linarith only[y,rb,um,t,h.q.hL,pp1,h.q.hi,re,h.q.he.2,h.q.hc,pp0,h.q.hX,h.limit,h.q.hv.2,lev]
   ·linarith only[ut,pp3,t,h.q.hi,h.q.hr,erz,h.q.hc,pp0,h.q.hv.1,h.q.hL,h.limit,h.q.hX,h.q.he.1,y,lev]
   ·linarith only[h.q.hi,h.q.hr,t,h.q.hX,pp3,h.q.hc,y,h.q.he.2,ezr,h.q.hv.2,A,h.limit,h.q.hL,erz,lev]
   ·linarith only[h.q.ha,h.q.hv.2,pp0,h.q.he.1,erz,t,pp3,h.q.hv.1,h.q.hL,h.q.hX,az,ut,y,h.q.hc,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·linarith only[t,pp3,ut,h.q.hX,h.limit,rb,h.q.hc,h.pay.common63,pp0,re,bx0t0,y,lev,h.q.hL,h.q.hi]
    ·linarith only[h.q.he.1,h.q.hc,h.q.hX,bx0t0,y,h.q.hL,bx0t1,pp3,ezr,A,h.q.hi,h.pay.pos,t,lev,un]
   ·linarith only[h.q.hc,h.q.hv.2,erz,h.q.hL,h.pay.common63,pp3,t,A,h.limit,un,ezr,y,h.q.hi,lev,h.q.hX]
  ·rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[pp1,h.q.hv.1,h.q.hc,h.q.hi,erz,t,y,h.pay.pos,lev,h.q.hX,um,h.q.hr,h.q.he.2,h.q.hL,h.q.ha]
   ·linarith only[y,um,h.q.hX,re,pp1,h.q.hi,h.q.hL,h.limit,h.q.he.2,pp0,t,h.q.hv.2,rb,h.q.hc,lev]
   ·linarith only[h.q.hX,h.q.hv.1,A,h.q.hL,h.q.hc,h.limit,pp3,h.q.hr,erz,t,h.q.hi,h.q.he.1,um,lev,y]
   ·linarith only[um,h.q.he.2,h.limit,t,h.q.hc,y,h.q.hL,pp3,h.q.hX,erz,h.q.hv.2,h.q.hr,h.q.hi,A,lev]
   ·linarith only[erz,pp0,h.q.ha,y,h.q.he.1,h.q.hv.2,h.q.hc,h.q.hv.1,h.q.hL,pp3,az,t,ut,h.q.hX,lev]
   ·linarith only[h.q.hc,t,h.q.he.2,h.q.hL,pp0,h.pay.pos,pp3,h.q.hi,ut,y,h.q.hv.2,h.limit,h.q.hX,h.q.hr,lev]
   ·linarith only[h.q.hi,um,h.q.hX,h.q.hr,h.q.he.2,A,h.q.hv.2,erz,t,h.q.hL,pp3,y,h.q.hc,h.limit,lev]
  ·linarith only[h.q.hX,h.q.hc,h.q.hr,h.q.hL,y,h.q.hv.1,h.pay.pos,erz,h.q.hv.2,re,rb,t,lev,um]
  ·linarith only[h.q.hv.2,h.q.hi,h.q.hL,h.q.hX,A,um,h.so,y,h.q.hc,t,kwz,h.q.he.2,h.pay.pos,h.b0,lev]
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
   ·linarith only[h.q.hL,h.pay.floor,lf,av,h.q.hi,h.q.hX,h.q.he.2,s0,y,uk,h.q.hv.2,ut,hg,h.q.hc,h.q.hK,lev]
   ·linarith only[A,h.q.he.2,um,hg,h.q.hc,h.q.ha,y,h.pay.pos,h.q.hX,h.q.hL,s0,t,h.so,h.q.hv.2,h.b0,h.q.hi,lev]
  ·rcases hf with s0|s0
   ·linarith only[s0,h.b0,h.q.hL,h.q.hi,t,um,h.so,h.pay.pos,h.q.hc,h.q.he.2,h.q.hX,hg,A,y,h.q.hv.2,lev]
   ·linarith only[hg,h.q.hX,h.q.he.2,ut,s0,av,h.q.hv.1,h.q.ha,h.q.hL,h.so,y,h.pay.pos,h.q.hc,h.b0,t,h.q.hi,lev]
  ·rcases hf with s0|s0
   ·linarith only[hg,h.q.he.2,h.q.hi,um,h.pay.pos,h.q.hv.2,h.q.hc,h.b0,h.so,h.q.hL,y,A,t,s0,h.q.hX,lev]
   ·linarith only[h.q.ha,ut,t,her,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hL,av,h.so,h.q.hi,h.pay.pos,h.q.hc,s0,h.b0,y,lev]
  ·rcases hf with s0|s0
   ·linarith only[hg,h.q.hL,h.q.ha,y,h.q.hc,um,A,h.q.hv.2,hw,t,h.q.hX,h.q.hi,s0,h.pay.floor,h.q.he.2,lev]
   ·linarith only[um,hw,h.q.hX,t,h.q.hL,h.q.hc,gr,h.q.hv.2,h.pay.floor,h.q.he.2,A,y,hg,h.q.ha,h.q.hi,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hL,h.q.hc,hg,t,h.q.hi,y,A,h.q.hX,hw,um,s0,h.pay.floor,h.q.hv.2,h.q.ha,h.q.he.2,lev]
   ·linarith only[h.q.hv.2,hg,A,t,y,um,h.q.hL,h.q.hc,h.q.he.2,h.q.ha,h.q.hX,h.pay.floor,hw,h.q.hi,gr,lev]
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
    ·linarith only[h.pay.pos,h.q.he.2,h.so,h.q.hv.2,h.b0,hk,um,xmu,t,h.q.ha,A,s0,lmu,h.q.hc,h.q.hi,hg,y,lev]
    ·linarith only[h.q.hc,lmu,t,h.q.he.2,A,hk,h.b0,y,hg,xmu,s0,h.q.hv.2,h.so,h.q.hi,um,h.pay.pos,lev]
   ·rcases nu with s0|s0
    ·linarith only[y,l,s0,h.so,h.q.he.2,hk,h.q.ha,h.q.hc,xmu,h.b0,h.pay.pos,h.q.hi,um,A,h.q.hv.2,hg,t,lev]
    ·linarith only[y,um,xmu,hk,hg,t,h.so,l,h.q.he.2,h.b0,s0,A,h.q.hi,h.q.hc,h.pay.pos,h.q.hv.2,lev]
   ·rcases nu with s0|s0
    ·linarith only[A,um,y,xmu,h.q.hc,h.q.hv.2,h.pay.pos,h.b0,hg,h.q.he.2,h.q.ha,lmu,h.so,s0,hk,t,h.q.hi,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.so,xmu,lmu,h.b0,hk,h.q.he.2,A,s1,um,h.q.hc,h.pay.pos,y,s0,hg,h.q.hi,t,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[hk,h.so,A,s0,hg,y,h.pay.pos,h.q.he.2,lmu,s15,s1,h.b0,xmu,h.q.hc,t,h.q.hi,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.so,h.q.hr,g,h.b0,s0,hk,x,uk,h.q.hc,re,y,h.q.hi,h.pay.pos,ut,l,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[hk,x,s07,h.q.hc,A,h.b0,g,h.pay.pos,s0,h.q.hi,l,y,h.q.he.2,s05,h.so,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[s0,h.so,h.q.hv.1,h.b0,av,ut,y,cm,h.q.ha,hL,g,lmu,h.q.hi,h.q.he.2,h.pay.pos,hk,xmu,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.pay.pos,s1,y,h.q.hi,g,h.so,lmu,h.b0,h.q.he.2,xmu,hk,cm,um,A,s0,h.q.hv.2,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[h.q.hi,h.q.hr,s1,y,s21,hk,g,h.b0,re,h.so,h.q.hv.2,um,xmu,s0,h.pay.pos,A,lev]
     ·linarith only[h.q.hv.2,hk,cm,um,A,h.q.hi,h.b0,s1,xmu,h.so,y,s0,s2,h.q.hr,re,h.pay.pos,lev]
     ·linarith only[um,re,A,s2,y,h.b0,xmu,s0,s21,s1,h.so,hk,h.q.hr,h.q.hi,h.pay.pos,h.q.hv.2,lev]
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
   ·linarith only[high.eq,h.b0,hw,h.q.hv.2,h.so,h.q.hv.1,h.q.ha,hg,t,lev]
   ·linarith only[hg,h.q.hv.1,hw,h.q.ha,high.eq,t,h.q.hv.2,h.b0,h.so,lev]
   ·linarith only[h.pay.pos,t,h.q.hX,h.q.hc,hw,h.b0,l,high.eq,h.q.hv.1,h.q.ha,um,hg,y,h.so,A,h.q.he.2,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[y,h.b0,h.pay.pos,h.q.hX,h.q.hi,la,t,h.q.hv.1,h.q.hL,hg,lev,h.so,pp0,h.q.he.2,h.q.hc,high.eq,av]
    ·rcases splitGap53 h.q.hp (by decide) (28) with bx0t0|bx0t0
     ·linarith only[h.b0,y,bx0t0,t,ut,h.q.he.2,hg,h.so,lev,pp0,h.q.hL,h.q.hv.1,high.eq,h.pay.pos,h.q.hc,h.q.hX,h.q.ha]
     ·linarith only[h.q.hX,h.q.hL,high.eq,y,h.b0,h.q.hc,un,h.so,h.q.he.2,h.pay.pos,A,av,t,hg,bx0t0,h.q.hi,lev]
    ·linarith only[h.b0,h.q.hv.1,pp2,h.so,high.eq,t,hw,h.q.hv.2,hg,lev,h.q.he.2]
    ·linarith only[t,h.b0,h.q.he.1,h.q.hv.1,high.eq,h.so,pp1,h.q.hv.2,hw,hg,lev]
    ·linarith only[hw,hg,h.q.he.1,pp1,t,h.so,h.q.hv.1,h.b0,h.q.hv.2,lev,high.eq]
   ·linarith only[h.q.hc,hg,h.q.ha,high.eq,h.b0,h.q.hv.2,h.q.hi,h.pay.pos,um,t,h.so,y,h.q.hX,A,l,h.q.he.2,lev]
   ·linarith only[h.q.ha,av,high.eq,ut,h.q.hv.1,y,h.pay.pos,h.q.hc,h.so,h.q.hL,h.q.hi,t,x,h.b0,la,hg,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hX,ie,h.pay.floor,lev,t,av,high.w2,g,y,l,pp1,h.q.hc,s0,lm,high.eq,h.q.hv.2]
     ·linarith only[high.w2,l,pp3,h.q.he.2,h.q.hc,lm,h.q.hX,h.q.ha,high.eq,y,pp0,s0,ut,g,t,lev]
     ·linarith only[pp3,l,s0,lm,h.q.hc,ut,h.q.ha,h.q.hX,y,t,pp0,g,h.q.he.2,high.eq,lev,h.q.hi]
     ·linarith only[s0,h.q.hc,y,pp3,t,h.q.he.1,lm,l,h.q.ha,g,high.eq,h.q.hX,A,um,h.q.hv.2,lev]
     ·linarith only[h.q.ha,g,l,um,A,s0,pp3,h.q.hX,h.q.hv.2,t,lm,high.eq,h.q.he.1,h.q.hc,lev,y]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[h.q.hX,A,s05,y,s01,lev,pp3,l,h.q.hc,h.q.he.2,s0,high.w2,high.eq,t,h.q.hi,g]
     ·linarith only[high.w2,pp2,h.q.he.2,h.q.hi,s01,s0]
     ·linarith only[high.w2,h.q.hv.2,s01,s0,s06,pp1]
     ·linarith only[s06,high.w2,s0,s01,pp1,h.q.hv.2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp1,h.q.he.2,h.q.hc,h.pay.floor,h.q.hL,lev,g,um,h.q.ha,h.q.hi,h.q.hX,lm,y7,ie,high.eq,t]
     ·linarith only[high.eq,h.q.hL,ut,h.q.hv.1,h.q.hi,h.q.hX,high.w5,t,h.q.he.2,pp3,h.q.hc,g,pp0,high.w2,y7,lev]
     ·linarith only[h.q.he.2,h.q.hX,t,h.q.hL,h.q.hc,g,y7,h.q.ha,um,high.eq,A,h.q.hv.2,pp3,lm,lev,h.q.hi]
     ·linarith only[t,g,h.q.hv.1,pp1,high.eq,pp3,h.q.hX,lm,h.q.hv.2,h.q.hc,y,um,h.q.he.1,h.q.hL,A,lev]
     ·linarith only[pp3,pp1,h.q.hv.2,high.eq,t,um,g,h.q.hL,lm,h.q.hv.1,h.q.hX,y,A,lev,h.q.he.1,h.q.hc]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.he.2,h.q.hL,um,high.eq,high.w2,h.pay.pos,h.q.hX,ge8,h.q.hi,h.q.hv.1,pp1,h.q.hc,y,g,high.w5,lev]
     ·linarith only[h.q.hc,pp3,g,pp0,h.q.hX,ut,h.q.hi,h.q.hL,h.q.hv.1,y,high.w5,ge8,h.q.he.2,lev,high.eq,high.w2]
     ·linarith only[h.q.he.2,h.q.hX,y,lm,um,h.q.hc,pp3,high.eq,h.q.hL,g,ge8,h.q.hv.2,h.q.ha,A,lev,h.q.hi]
     ·linarith only[h.q.hv.2,h.q.hX,y,pp3,A,ge8,h.q.hL,h.q.hv.1,high.eq,g,h.q.he.1,lm,um,h.q.hc,pp1,lev]
     ·linarith only[pp1,ge8,um,h.q.hc,g,y,h.q.he.1,h.q.hX,h.q.hL,h.q.hv.2,A,h.q.hv.1,pp3,lm,lev,high.eq]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.hL,h.q.hX,lm,high.w2,g,h.q.he.2,cg,h.b0,la,h.q.hi,y,ut,high.eq,A,av,h.pay.pos,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[cm,ut,h.q.hL,high.w2,h.so,h.q.hi,high.eq,y,um,h.pay.pos,g,h.q.ha,h.q.hv.1,h.q.he.2,h.q.hX,h.b0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,h.q.ha,cg,um,h.pay.pos,high.w2,h.q.he.2,h.q.hX,g,h.so,h.b0,h.q.hL,h.q.hv.1,h.q.hi,high.eq,y,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
