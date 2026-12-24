import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG256w00allx {P:ℤ} (hp:256≤P):Rules53 .g P ⟨766988132989,733692736052,-735301291109,161771792814,445739157901,-307440848360,-123364926002,0,31896309065,0,11052649994,77432959197,-234325980498,0,21965131109,4665645102,14718724551⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   linarith only[h.so,h.q.hr,h.b0,ezr,h.q.hi,re,l,A,erz,h.q.hc,un,x,y,h.pay.pos]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.pay.floor,h.q.hL,h.q.he.1,lev,y,h.q.ha,t,h.q.hr,h.q.hc,h.q.hv.2,pp1,erz,um,h.q.hX,h.q.hv.1,h.bi]
   ·linarith only[t,rb,h.limit,h.q.hL,h.bi,pp1,h.q.hi,h.q.hX,h.q.hc,re,um,y,h.q.hv.2,h.q.he.2,lev,pp0]
   ·linarith only[h.q.hi,um,h.q.he.1,h.q.hr,A,h.q.hX,h.limit,pp3,h.q.hL,h.q.hv.1,h.bi,y,erz,h.q.hc,t,lev]
   ·linarith only[h.q.hX,h.q.hr,h.q.hi,erz,A,y,h.q.hv.2,pp3,h.q.hL,um,h.bi,h.q.he.2,h.limit,t,h.q.hc,lev]
   ·linarith only[ut,h.q.ha,az,h.q.he.1,y,t,pp3,h.q.hL,h.bi,h.q.hX,pp0,h.q.hv.1,h.q.hc,h.q.hv.2,erz,lev]
   ·linarith only[ez,ezr,un,h.q.hi,pp3,h.q.hX,h.q.hv.2,h.q.hL,t,rb,A,h.limit,h.bi,lev,y,h.q.hc]
   ·linarith only[h.q.hi,ut,h.q.hc,h.q.hL,h.limit,pp3,h.bi,y,erz,h.q.he.2,t,pp0,h.q.hv.2,h.q.hX,h.q.hr,lev]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[erz,um,h.q.hL,y,t,h.pay.pos,lev,h.q.hr,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hX,pp1,h.bi,h.q.ha]
   ·linarith only[h.q.hL,h.q.hv.2,h.q.hi,t,y,h.q.hX,h.bi,h.q.hc,pp0,pp1,rb,h.limit,h.q.he.2,re,um,lev]
   ·linarith only[h.limit,y,h.q.hL,A,erz,h.q.hi,h.q.hc,h.q.he.1,um,h.bi,h.q.hr,pp3,t,h.q.hv.1,lev,h.q.hX]
   ·linarith only[h.q.hi,h.q.hL,A,h.bi,h.q.hr,h.q.hv.2,pp3,h.limit,y,t,um,erz,h.q.he.2,h.q.hc,h.q.hX,lev]
   ·linarith only[h.q.hc,t,h.q.hv.1,pp3,h.q.hv.2,h.q.hX,erz,h.q.he.1,h.q.ha,h.bi,h.q.hL,pp0,y,ut,az,lev]
   ·linarith only[h.q.hL,h.q.hv.2,h.q.he.2,h.q.hi,ut,h.q.hX,pp3,h.bi,h.pay.pos,h.limit,y,pp0,t,h.q.hc,h.q.hr,lev]
   ·linarith only[t,h.q.hr,pp3,A,h.q.hX,erz,h.q.hi,h.q.he.2,um,h.q.hL,y,h.q.hc,h.bi,h.q.hv.2,h.limit,lev]
  ·linarith only[t,h.bi,h.q.hr,h.q.hv.1,h.q.hc,h.q.hX,erz,h.q.hv.2,h.q.hL,rb,h.pay.pos,y,h.q.he.1,um,lev]
  ·linarith only[t,kwz,y,h.q.hX,um,h.so,h.q.hc,h.q.hi,h.pay.pos,h.q.hv.2,h.q.he.2,A,h.q.hL,h.b0,lev]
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
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,hi,y⟩|⟨t,hi,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[h.pay.floor,h.q.hL,ut,h.b0,lf,s0,y,h.q.hK,h.bi,h.q.he.2,uk,h.q.hv.2,av,h.q.hX,h.q.hc,lev,hg]
   ·linarith only[h.q.hi,y,h.q.ha,h.b0,um,h.pay.pos,t,A,h.q.hL,h.so,h.q.hX,hg,s0,h.q.he.2,h.q.hc,h.q.hv.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.b0,s0,h.pay.pos,h.q.hc,h.q.he.2,hg,y,A,um,h.q.hi,h.q.hL,h.so,h.q.hX,h.q.hv.2,t,lev]
   ·linarith only[h.q.ha,um,h.q.hL,A,h.q.hX,h.q.he.2,y,h.q.hv.2,h.so,h.pay.pos,h.q.hi,h.q.hc,s0,hg,h.b0,t,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,t,h.so,hg,h.q.he.2,um,h.q.hL,y,A,h.q.hX,s0,h.b0,h.q.hi,h.pay.pos,h.q.hc,lev]
   ·linarith only[h.b0,h.q.he.2,gr,h.q.hi,hg,um,h.q.hX,h.q.hv.2,h.q.hL,h.pay.pos,h.q.hc,A,h.q.ha,s0,y,h.so,lev]
  ·rcases hf with s0|s0
   ·linarith only[hg,h.q.ha,h.q.hX,A,y,h.q.he.2,um,h.q.hc,h.bi,hw,h.q.hL,t,s0,h.q.hi,h.q.hv.2,h.pay.floor,lev]
   ·linarith only[h.q.hX,A,h.bi,h.pay.floor,hg,h.q.ha,y,h.q.hL,t,hw,h.q.he.2,um,gr,h.q.hc,h.q.hi,h.q.hv.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[hw,h.bi,t,h.q.hi,h.q.hL,y,h.q.ha,s0,A,h.pay.floor,um,hg,h.q.hX,h.q.hv.2,h.q.hc,h.q.he.2,lev]
   ·linarith only[gr,h.q.ha,h.q.hc,um,h.bi,h.q.hv.2,hw,h.q.he.2,hg,h.pay.floor,y,h.q.hX,t,h.q.hL,h.q.hi,A,lev]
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
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[h.q.he.2,h.pay.pos,h.q.ha,s0,um,h.q.hc,t,h.b0,A,xmu,h.q.hv.2,hk,hg,h.so,h.q.hi,lmu,y,lev]
    ·linarith only[hk,h.q.hv.2,h.q.hi,hg,t,h.q.hc,y,h.q.he.2,um,h.b0,lmu,s0,xmu,h.so,A,h.pay.pos,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.he.2,h.q.hv.2,l,A,um,xmu,hk,h.q.hc,h.b0,h.pay.pos,y,h.q.ha,h.so,hg,s0,t,h.q.hi,lev]
    ·linarith only[xmu,h.so,t,h.q.hi,l,hk,h.q.hc,A,h.b0,hg,y,h.q.he.2,s0,h.q.hv.2,um,h.pay.pos,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.pay.pos,um,h.q.hv.2,h.q.hi,lmu,y,t,h.q.hc,hk,s0,hg,h.b0,h.so,h.q.ha,A,xmu,h.q.he.2,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hc,xmu,y,hg,lmu,h.q.hi,s0,um,A,h.so,hk,h.q.he.2,h.b0,s1,t,h.pay.pos,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[y,A,xmu,h.b0,s1,h.so,hg,hk,s0,h.pay.pos,t,h.q.hc,s15,h.q.he.2,lmu,h.q.hi,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[x,l,y,hk,h.q.hc,ut,re,uk,g,h.pay.pos,h.so,s0,h.b0,h.q.hi,h.q.hr,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s0,h.pay.pos,g,h.q.hi,y,A,h.q.he.2,l,s07,x,s05,h.q.hc,hk,h.so,h.b0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.b0,h.so,h.q.ha,g,xmu,y,av,hL,hk,ut,h.q.hi,lmu,cm,h.q.hv.1,s0,h.pay.pos,h.q.he.2,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[cm,hk,lmu,s1,A,g,h.b0,um,y,h.q.he.2,h.pay.pos,h.so,h.q.hi,xmu,h.q.hv.2,s0,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[g,h.q.hr,h.pay.pos,y,h.so,s0,xmu,s21,um,h.b0,hk,h.q.hv.2,A,s1,re,lev,h.q.hi]
     ·linarith only[y,um,A,re,xmu,h.q.hv.2,cm,h.q.hr,hk,s2,h.so,s0,h.b0,h.q.hi,h.pay.pos,s1,lev]
     ·linarith only[re,h.pay.pos,h.q.hi,um,xmu,h.q.hv.2,s21,s0,y,h.b0,s1,A,h.so,h.q.hr,s2,hk,lev]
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
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[hg,t,h.q.ha,h.so,h.b0,h.q.hv.1,hw,h.q.hv.2,high.eq,lev]
   ·linarith only[h.q.hv.2,h.so,high.eq,h.q.hv.1,t,hg,h.b0,hw,h.q.ha,lev]
   ·linarith only[h.b0,h.pay.pos,hw,y,um,hg,h.q.hX,high.eq,A,h.so,h.q.hv.1,h.q.ha,h.q.hc,h.q.he.2,l,t,lev]
   ·linarith only[high.eq,h.pay.pos,h.q.hi,h.q.hv.1,h.q.ha,y,h.b0,h.q.hL,ut,la,av,t,h.q.hc,hg,h.q.hX,h.q.he.2,lev]
   ·linarith only[h.q.hX,h.q.hv.2,y,h.so,l,high.eq,A,h.b0,um,h.pay.pos,h.q.ha,h.q.hi,t,h.q.hc,hg,h.q.he.2,lev]
   ·linarith only[h.b0,h.q.hv.1,t,x,ut,h.q.ha,h.q.he.2,hg,h.q.hL,h.q.hi,h.q.hc,high.eq,la,y,h.pay.pos,av,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hX,pp1,h.bi,lev,h.q.hv.2,l,y,h.q.hv.1,high.w2,high.w5,h.q.hc,t,av,h.q.he.2,g,high.eq,h.pay.floor]
     ·linarith only[g,ut,t,h.q.hc,lm,l,h.q.hX,high.eq,s0,h.q.he.2,h.q.ha,h.q.hv.2,pp0,lev,pp3,y,h.bi]
     ·linarith only[h.bi,pp0,s0,h.q.hi,h.q.hc,h.q.hX,ut,pp3,t,y,g,h.q.ha,lm,h.q.he.2,l,lev,high.eq]
     ·linarith only[h.q.he.1,lm,h.q.hc,h.bi,h.q.hX,t,l,um,h.q.ha,g,h.q.hv.2,s0,A,high.eq,y,pp3,lev]
     ·linarith only[h.q.hc,g,h.q.hX,high.eq,t,pp3,l,h.q.hv.2,s0,h.q.ha,h.bi,um,y,A,h.q.he.1,lm,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[h.bi,h.q.hc,A,t,h.q.he.2,s05,pp3,h.q.hi,high.eq,h.q.hX,g,l,s01,lev,high.w2,y,s0]
     ·linarith only[h.q.hi,pp2,h.q.he.2,s01,high.w2,s0]
     ·linarith only[h.q.hv.2,s06,s01,high.w2,s0,pp1]
     ·linarith only[h.q.hv.2,s01,s06,s0,high.w2,pp1]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[high.w2,h.q.he.2,h.bi,pp1,high.eq,g,t,h.q.hv.1,h.q.hv.2,h.q.hc,h.q.hX,h.pay.floor,y7,high.w5,h.q.hL,um,lev]
     ·linarith only[y7,high.eq,ut,h.q.hc,h.q.hX,high.w2,t,h.q.hv.1,h.q.hi,h.q.hL,high.w5,pp0,pp3,g,h.bi,h.q.he.2,lev]
     ·linarith only[pp3,um,t,y7,h.q.hL,h.q.hi,h.q.hX,h.q.he.2,g,h.q.hv.2,A,h.q.ha,high.eq,lm,h.q.hc,h.bi,lev]
     ·linarith only[h.q.hX,h.q.hc,A,um,pp3,h.q.hv.2,h.q.hv.1,h.q.hL,g,y,lm,t,h.q.he.1,high.eq,h.bi,pp1,lev]
     ·linarith only[pp1,h.q.he.1,h.bi,pp3,lm,um,g,t,A,high.eq,h.q.hc,h.q.hv.1,h.q.hL,y,h.q.hv.2,h.q.hX,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hi,lev,ge8,high.eq,h.q.hL,y,um,h.pay.pos,h.q.he.2,h.q.hc,high.w5,h.bi,pp1,h.q.hX,g,high.w2,h.q.hv.1]
     ·linarith only[high.w5,high.w2,h.bi,pp3,y,high.eq,ge8,h.q.hc,g,pp0,h.q.hv.1,ut,h.q.he.2,lev,h.q.hi,h.q.hL,h.q.hX]
     ·linarith only[um,g,pp3,ge8,h.bi,h.q.he.2,high.eq,h.q.hX,h.q.ha,h.q.hi,lm,h.q.hL,A,h.q.hv.2,h.q.hc,y,lev]
     ·linarith only[um,A,pp3,h.q.hL,high.eq,h.bi,h.q.hv.2,y,lm,g,h.q.hX,pp1,ge8,h.q.hv.1,h.q.hc,h.q.he.1,lev]
     ·linarith only[h.q.hX,lm,pp3,A,high.eq,h.q.he.1,g,pp1,h.q.hL,y,ge8,h.bi,h.q.hc,h.q.hv.1,um,h.q.hv.2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[A,h.b0,g,h.q.he.2,high.eq,h.q.hi,h.q.hX,cg,h.pay.pos,h.q.hL,ut,y,av,la,lm,high.w2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.b0,h.q.hX,h.q.ha,g,h.pay.pos,h.q.he.2,um,h.so,h.q.hi,h.q.hL,y,high.w2,cm,h.q.hv.1,high.eq,A,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.b0,um,g,y,h.pay.pos,A,h.q.hX,h.q.ha,h.so,h.q.hv.1,high.eq,high.w2,h.q.hL,h.q.he.2,cg,h.q.hi,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
