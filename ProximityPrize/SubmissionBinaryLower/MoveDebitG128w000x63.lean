import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG128w000x:Rules53 .g 128 ⟨771135351110,741505229904,-737606666641,167739006984,441669017293,-242169947396,-129332029150,0,5000000000005,109568674782,11087142240,81910295315,-229281515038,0,20785513085,3452696671,15086819210⟩:=by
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
   linarith only[h.b0,h.q.hr,h.so,h.q.hi,h.q.hc,h.pay.pos,l,x,y,erz,ezr,re,ut,A]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[um,h.q.hr,h.q.hX,h.q.hv.2,h.q.ha,erz,pp1,h.q.hv.1,h.bi,h.q.hL,h.q.hc,h.pay.floor,h.q.he.1,t,y,lev]
   ·linarith only[h.q.hL,pp0,h.q.hc,y,h.q.hv.2,h.q.hX,pp1,re,h.limit,h.bi,h.q.he.2,h.q.hi,rb,um,lev,t]
   ·linarith only[um,A,h.bi,y,h.q.he.1,h.q.hX,h.q.hi,h.q.hr,h.q.hc,pp3,h.limit,t,h.q.hv.1,h.q.hL,erz,lev]
   ·linarith only[pp3,ut,h.q.hi,h.q.hr,h.limit,h.q.hv.2,h.bi,h.q.hc,pp0,h.q.he.2,erz,h.q.hL,h.q.hX,y,lev,t]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.he.1,y,h.q.hX,ut,pp0,h.q.hc,erz,h.q.hL,t,h.q.ha,pp3,h.bi,az,lev]
   ·linarith only[h.limit,h.q.hi,y,t,h.bi,pp3,h.q.he.1,A,un,h.q.hL,ez,ezr,rb,h.q.hc,h.q.hX,lev]
   ·linarith only[t,pp3,h.q.hL,h.q.hi,pp0,h.limit,h.q.hr,h.bi,re,h.q.hX,h.q.hv.2,y,h.q.hc,ut,erz,lev]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.he.1,erz,h.q.hv.1,h.q.hL,h.q.hX,t,h.q.hi,um,h.q.ha,y,h.q.hc,h.pay.pos,h.bi,h.q.hr,lev,pp1]
   ·linarith only[h.q.hi,h.q.hv.2,re,pp0,t,pp1,h.q.hc,h.q.hX,y,h.q.hL,um,h.q.he.2,rb,h.bi,h.limit,lev]
   ·linarith only[um,y,h.bi,A,h.q.hi,h.q.hc,t,h.q.hr,h.q.hX,pp3,h.limit,erz,h.q.he.1,h.q.hL,h.q.hv.1,lev]
   ·linarith only[h.q.hX,um,pp3,y,t,h.bi,erz,h.q.he.2,h.q.hv.2,h.q.hL,A,h.q.hi,h.limit,h.q.hc,h.q.hr,lev]
   ·linarith only[h.q.hv.2,h.q.he.1,h.q.hc,h.q.hX,pp3,h.q.hL,pp0,ut,az,h.bi,h.q.ha,y,t,erz,h.q.hv.1,lev]
   ·linarith only[h.q.hX,h.bi,h.pay.pos,h.q.hv.2,h.q.hr,h.q.hi,h.q.hc,pp0,h.q.he.2,y,h.q.hL,h.limit,pp3,t,ut,lev]
   ·linarith only[h.q.hi,h.q.hL,h.q.he.2,h.q.hc,y,A,pp3,erz,um,h.bi,h.q.hr,t,h.limit,h.q.hX,h.q.hv.2,lev]
  ·linarith only[h.q.hc,rb,h.q.hv.1,h.bi,h.q.hr,h.q.hX,h.q.he.1,y,h.pay.pos,h.q.hL,h.q.hv.2,t,um,erz,lev]
  ·linarith only[A,y,h.pay.pos,h.q.hc,um,kwz,h.so,t,h.q.he.2,h.q.hL,h.b0,h.q.hi,h.q.hv.2,h.q.hX,lev]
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
   ·linarith only[h.q.hL,h.bi,h.b0,h.q.hc,uk,lf,h.q.hv.2,h.q.hK,ut,h.q.hX,hg,s0,h.q.he.2,y,h.pay.floor,av,lev]
   ·linarith only[um,h.q.hL,h.q.ha,y,h.q.hX,h.b0,h.q.he.2,h.pay.pos,hg,h.q.hc,h.q.hv.2,s0,A,h.so,h.q.hi,lev,t]
  ·rcases hf with s0|s0
   ·linarith only[t,um,h.q.hL,h.q.he.2,y,hg,h.q.hv.2,s0,h.b0,h.q.hc,h.so,h.q.hi,h.pay.pos,h.q.hX,A,lev]
   ·linarith only[A,um,h.pay.pos,s0,h.q.hv.2,y,h.q.hL,h.q.he.2,h.so,h.q.ha,h.q.hc,hg,h.q.hi,h.q.hX,h.b0,t,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,h.q.hc,h.q.he.2,t,A,h.q.hL,h.q.hv.2,um,hg,h.so,s0,h.b0,h.q.hX,y,h.pay.pos,lev]
   ·linarith only[h.b0,hg,h.q.hv.2,h.q.hX,h.q.hL,gr,h.pay.pos,h.q.he.2,um,h.q.hc,y,h.q.hi,h.so,h.q.ha,s0,ut,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.pay.floor,h.q.hL,A,s0,h.bi,h.q.hv.2,hw,h.q.ha,h.q.hi,y,h.q.he.2,hg,t,um,h.q.hc,h.q.hX,lev]
   ·linarith only[h.q.hv.2,h.q.hX,hg,h.q.ha,h.q.hi,hw,y,A,h.q.he.2,t,gr,h.pay.floor,h.q.hc,h.bi,um,h.q.hL,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.he.2,s0,A,h.q.hL,h.q.hv.2,um,h.q.ha,h.q.hX,h.bi,h.q.hi,h.pay.floor,h.q.hc,y,hw,t,hg,lev]
   ·linarith only[h.q.ha,h.q.he.2,gr,h.q.hc,t,h.pay.floor,h.bi,h.q.hv.2,h.q.hX,hg,h.q.hL,hw,h.q.hi,y,um,A,lev]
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
    ·linarith only[h.q.hi,hk,hg,h.pay.pos,um,h.q.ha,h.q.hv.2,lmu,A,h.q.hc,xmu,t,h.b0,s0,y,h.q.he.2,h.so,lev]
    ·linarith only[s0,y,um,h.q.hi,xmu,h.so,hk,h.q.he.2,t,A,h.q.hv.2,lmu,h.q.hc,h.b0,h.pay.pos,hg,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hv.2,h.q.hc,h.q.ha,h.b0,y,hg,h.pay.pos,t,hk,xmu,um,l,h.q.he.2,s0,h.so,h.q.hi,A,lev]
    ·linarith only[A,hg,h.pay.pos,s0,l,t,xmu,hk,um,h.b0,h.q.hi,y,h.q.he.2,h.q.hv.2,h.q.hc,h.so,lev]
   ·rcases nu with s0|s0
    ·linarith only[t,xmu,h.b0,hk,s0,h.q.hi,hg,h.q.he.2,h.q.hv.2,A,h.so,y,h.pay.pos,h.q.hc,h.q.ha,lmu,um,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[um,hg,h.b0,h.q.hc,h.q.hi,t,s0,A,h.pay.pos,y,hk,lmu,h.so,xmu,s1,h.q.he.2,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[hk,xmu,h.pay.pos,lmu,hg,y,t,h.b0,h.so,h.q.hc,h.q.he.2,s0,A,s15,s1,h.q.hi,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[x,y,h.q.hc,re,uk,h.pay.pos,h.b0,s0,l,h.q.hi,h.q.hr,h.so,hk,ut,g,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s0,l,y,h.b0,A,h.q.hi,s07,h.pay.pos,hk,h.q.hc,x,h.so,s05,h.q.he.2,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.ha,h.q.hr,cm,s0,h.q.hi,h.so,h.pay.pos,h.q.he.2,hk,h.q.hv.2,y,h.q.hX,ut,h.b0,hL,g,av,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[A,s0,g,hk,lmu,um,y,s1,h.q.he.2,h.q.hi,h.q.hv.2,xmu,h.pay.pos,h.so,h.b0,cm,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[s1,s21,xmu,h.q.hr,um,h.q.hv.2,g,A,re,s0,hk,h.b0,y,h.q.hi,h.pay.pos,h.so,lev]
     ·linarith only[A,um,h.so,h.q.hi,s2,h.b0,s0,h.q.hv.2,y,re,hk,h.pay.pos,s1,xmu,h.q.hr,cm,lev]
     ·linarith only[hk,s0,h.q.hr,h.so,h.q.hv.2,re,A,xmu,s2,h.b0,s1,h.pay.pos,y,h.q.hi,um,s21,lev]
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
   ·linarith only[h.so,h.q.hv.1,high.eq,h.b0,hg,h.q.hv.2,h.q.ha,t,hw,lev]
   ·linarith only[high.eq,h.so,hg,h.q.hv.1,t,h.q.ha,h.q.hv.2,hw,h.b0,lev]
   ·linarith only[h.so,l,h.q.hc,h.q.he.2,t,h.q.ha,A,hg,high.eq,hw,h.q.hX,y,h.pay.pos,um,h.b0,h.q.hv.1,lev]
   ·linarith only[y,h.so,h.q.hX,h.q.hi,h.b0,h.q.hv.1,h.q.hc,h.q.hL,h.pay.pos,la,ut,h.q.ha,high.eq,t,av,hg,lev]
   ·linarith only[h.q.hc,h.pay.pos,h.so,high.eq,h.q.ha,hg,h.q.hv.2,A,h.q.hX,h.q.he.2,l,h.b0,h.q.hi,um,y,t,lev]
   ·linarith only[h.q.ha,ut,h.q.hi,h.b0,x,h.q.hL,t,hg,y,h.so,h.pay.pos,av,h.q.hv.1,la,high.eq,h.q.hc,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hX,y,lev,t,av,high.eq,h.bi,h.q.hc,h.pay.floor,ie,pp1,h.q.hv.1,g,h.q.he.2,high.w5,high.w2,l]
     ·linarith only[ut,h.q.hi,lm,g,l,h.q.hc,pp3,s0,y,h.bi,h.q.hX,high.w2,t,high.eq,pp0,h.q.ha,lev]
     ·linarith only[g,lm,h.q.hi,pp3,h.q.ha,h.bi,s0,h.q.he.2,pp0,high.eq,ut,h.q.hX,y,t,h.q.hc,l,lev]
     ·linarith only[lm,l,y,h.q.hv.2,t,pp3,h.q.ha,h.q.hX,g,h.bi,high.eq,s0,h.q.hc,A,um,h.q.he.1,lev]
     ·linarith only[h.q.hv.2,h.bi,h.q.hc,l,y,t,um,high.eq,A,pp3,g,h.q.hX,lm,s0,h.q.ha,h.q.he.1,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[t,h.q.hi,pp3,high.eq,s0,A,s05,high.w2,h.q.he.2,l,h.q.hX,y,h.bi,lev,g,h.q.hc,s01]
     ·linarith only[h.q.hi,high.w2,h.q.he.2,s0,s01,pp2]
     ·linarith only[s01,high.w2,pp1,s06,s0,h.q.hv.2]
     ·linarith only[h.q.hv.2,s01,pp1,high.w2,s06,s0]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hL,high.w2,g,av,high.w5,h.q.hi,t,h.q.he.1,h.bi,lev,high.eq,pp1,h.q.hX,y7,h.q.hc,h.q.hv.1,h.pay.pos]
     ·linarith only[h.bi,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,pp3,h.q.hi,high.w5,y7,g,h.q.he.2,t,high.w2,ut,pp0,high.eq,lev]
     ·linarith only[h.q.hL,um,h.q.he.2,high.eq,h.q.ha,A,h.q.hc,y7,h.q.hv.2,lm,pp3,h.bi,h.q.hX,h.q.hi,t,g,lev]
     ·linarith only[h.bi,h.q.he.1,A,h.q.hv.2,y,high.eq,um,pp3,t,h.q.hL,lm,h.q.hv.1,h.q.hX,pp1,h.q.hc,g,lev]
     ·linarith only[g,h.q.hL,h.bi,t,pp3,pp1,y,h.q.he.1,h.q.hX,h.q.hv.1,A,high.eq,h.q.hv.2,lm,h.q.hc,um,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[g,h.q.hc,um,lev,h.q.hL,h.bi,high.eq,h.q.hv.1,h.q.hX,high.w5,h.pay.pos,pp1,h.q.he.2,y,h.q.hi,high.w2,ge8]
     ·linarith only[h.q.hi,high.eq,ge8,pp3,h.q.hc,h.q.hX,ut,high.w5,pp0,high.w2,h.q.hv.1,y,g,h.q.he.2,h.q.hL,h.bi,lev]
     ·linarith only[h.q.hi,h.q.hX,g,ge8,h.bi,um,h.q.ha,A,h.q.he.2,h.q.hc,lm,h.q.hL,high.eq,y,h.q.hv.2,lev,pp3]
     ·linarith only[h.q.hv.2,h.q.hX,g,h.q.hc,ge8,pp1,pp3,h.q.hL,high.eq,um,h.bi,h.q.hv.1,A,h.q.he.1,lm,y,lev]
     ·linarith only[h.q.hv.2,lm,pp1,h.q.hc,ge8,h.q.hL,high.eq,pp3,A,h.q.he.1,h.bi,y,g,um,h.q.hX,h.q.hv.1,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[y,high.eq,g,cg,h.q.hX,h.q.hL,h.q.he.2,h.q.hi,h.b0,um,high.w2,h.so,h.q.ha,A,h.pay.pos,h.q.hv.1,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[cm,um,h.so,h.q.hv.1,high.eq,high.w2,g,h.b0,h.q.ha,h.q.hX,h.pay.pos,A,h.q.he.2,y,h.q.hi,lev,h.q.hL]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hv.1,h.q.ha,h.so,A,h.q.hi,h.pay.pos,y,h.b0,h.q.he.2,high.eq,um,h.q.hX,cg,g,h.q.hL,high.w2,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
