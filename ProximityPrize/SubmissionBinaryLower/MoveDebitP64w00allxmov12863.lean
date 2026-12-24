import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitP64w00allxmov128 {P:ℤ} (hp:128≤P):Rules53 .p P ⟨794814506486,777332061077,-730135583629,194366697479,408893437280,-230626185013,-166027616509,0,51042623461,250499381,10975362431,69809735929,-189794701640,2683554960,6639055759,13340817524,20536004373⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·have rk:b-i≤k:=by
    have h1:=h.q.hv
    have h2:=h.q.hr
    have h3:=h.bi
    have h4:=h.so
    clear * - t h1 h2 h3 h4
    omega
   linarith only[h.b0,h.so,h.q.hi,l,h.q.hr,h.q.hc,y,h.pay.pos,x,ezr,erz,re,h.cz,ut,A]
  ·linarith only[h.q.he.2,x,h.q.hv.2,qz,h.q.hr,l,h.q.hi,y,ut,h.b0,h.pay.pos,ezr,h.q.hc,h.so,erz,lev]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[um,erz,h.q.hX,h.q.ha,h.q.hr,h.q.he.1,h.cz,h.bi,h.q.hv.2,pp1,y,t,h.q.hv.1,lev,h.q.hc,h.pay.floor,h.q.hL]
   ·linarith only[t,h.bi,re,h.q.hX,rb,h.q.hL,h.limit,h.q.he.2,h.q.hi,y,h.q.hv.2,h.cz,pp1,pp0,h.q.hc,um,lev]
   ·linarith only[erz,h.q.hv.1,y,h.q.hL,h.bi,h.q.hi,h.q.hc,h.q.hr,A,h.q.hX,t,h.limit,h.cz,pp3,um,h.q.he.1,lev]
   ·linarith only[h.cz,pp3,h.bi,t,h.limit,h.q.he.1,h.q.hc,A,h.q.hi,av,h.q.hv.2,h.q.hX,erz,h.q.hL,un,lev,y]
   ·linarith only[ut,h.q.hc,erz,h.q.ha,h.cz,pp3,h.q.he.1,y,pp0,h.q.hX,h.q.hv.1,h.q.hv.2,az,h.q.hL,h.bi,lev,t]
   ·linarith only[h.q.hX,h.bi,pp3,t,h.q.hL,h.q.hv.2,un,erz,ezr,h.q.hi,A,h.limit,ez,h.cz,y,h.q.hc,lev]
   ·linarith only[A,h.q.hv.2,erz,h.bi,h.q.hX,h.q.hc,h.q.hi,ezr,h.limit,pp3,t,y,h.q.he.1,h.cz,h.q.hL,h.q.hr,lev]
  ·linarith only[h.q.hv.1,erz,h.q.hc,h.q.hr,t,h.q.he.1,h.pay.pos,h.bi,h.q.hX,rb,um,qz,h.q.hL,lev,h.q.hv.2,y]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[um,erz,h.q.ha,h.q.hi,h.q.hr,h.q.hL,y,h.pay.pos,h.q.hv.1,h.q.hc,h.bi,lev,h.q.hX,pp1,t,h.cz,h.q.he.1]
   ·linarith only[um,h.limit,h.q.hX,h.cz,h.bi,y,t,h.q.he.2,pp0,h.q.hi,h.q.hv.2,h.q.hc,rb,h.q.hL,re,lev,pp1]
   ·linarith only[erz,t,h.q.hL,h.q.he.1,pp3,h.q.hc,ut,h.limit,h.q.hX,h.q.hv.1,h.bi,h.q.hi,h.q.hr,h.cz,y,pp0,lev]
   ·linarith only[y,A,h.q.hL,h.limit,h.q.he.1,erz,h.q.hr,h.bi,h.cz,t,h.q.hi,ezr,h.q.hX,h.q.hc,ut,lev,pp3]
   ·linarith only[t,erz,h.bi,h.q.he.1,av,h.q.hv.1,y,h.q.hX,az,ut,h.q.hv.2,pp3,h.q.hc,A,h.q.hL,lev,h.cz]
   ·linarith only[A,um,h.q.hv.2,h.q.hX,t,pp3,re,h.q.hc,h.q.he.2,h.bi,y,h.so,h.limit,h.cz,h.q.hL,lev,h.q.hi]
   ·linarith only[ezr,h.q.hv.2,h.q.hi,h.limit,h.q.hX,h.q.he.1,pp3,h.q.hc,h.q.hr,y,h.q.hL,h.cz,A,h.bi,erz,t,lev]
  ·linarith only[h.q.hv.2,h.q.he.2,h.q.hL,um,h.pay.pos,t,h.cz,A,h.b0,h.q.hc,h.so,kwz,h.q.hX,h.q.hi,y,lev]
  ·linarith only[h.q.hX,kwz,h.b0,qz,h.q.hc,h.so,h.q.hv.2,um,h.q.hi,h.q.he.2,h.q.hL,y,h.pay.pos,t,A,lev]
  ·linarith only[A,h.q.hX,h.pay.pos,h.cz,t,h.so,h.q.hL,h.q.hv.2,um,y,kwz,h.q.he.2,h.q.hi,h.q.hc,h.b0,lev]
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
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,h.q.hc,h.q.hL,um,h.so,h.q.hX,h.cz,hg,h.pay.pos,h.q.hK,h.b0,h.q.he.2,y,h.q.hi,s0,A,lev]
   ·linarith only[h.q.he.2,h.q.hi,y,t,h.q.hv.1,h.q.hL,h.cz,h.q.hX,h.q.ha,hg,h.so,h.q.hc,um,h.b0,s0,h.pay.pos,A,lev]
  ·rcases hf with s0|s0
   ·linarith only[um,hw,h.q.he.2,A,h.q.hc,h.cz,h.q.hv.2,h.b0,h.pay.pos,s0,h.q.hi,h.so,h.q.hL,hg,h.q.hX,y,lev]
   ·linarith only[h.q.hc,h.cz,h.b0,h.q.hX,h.q.hL,h.q.he.2,s0,h.q.hi,h.pay.pos,y,A,hg,j,h.q.ha,h.q.hv.1,h.so,um,lev]
  ·rcases hf with s0|s0
   ·linarith only[t,h.q.hc,hg,h.q.hX,h.b0,h.q.he.2,h.pay.pos,h.q.hv.2,A,h.q.hi,h.cz,s0,y,um,l,h.so,lev]
   ·linarith only[t,hg,h.q.hi,h.so,her,l,av,h.pay.pos,h.cz,h.q.he.2,un,y,A,h.b0,s0,h.q.hX,h.q.hc,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,h.q.hc,h.cz,h.q.hL,A,h.q.hv.2,h.q.he.2,h.q.hi,h.b0,um,s0,h.so,h.q.hX,h.pay.pos,hg,hw,lev]
   ·linarith only[ut,h.q.hi,h.q.hv.2,h.q.hX,y,h.q.hc,h.bi,hg,gr,h.q.he.2,hw,h.q.ha,h.pay.floor,h.q.hL,t,uv,h.cz,lev]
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
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[y,h.q.hv.1,h.q.hi,um,h.q.hc,h.b0,t,A,lmu,hk,h.q.he.2,s0,h.pay.pos,h.so,hg,h.cz,h.q.ha,xmu,lev]
    ·linarith only[h.q.hi,t,h.q.hc,h.cz,lmu,hg,y,h.pay.pos,hk,h.q.hv.2,s0,A,h.so,um,xmu,h.q.he.2,h.b0,lev]
   ·rcases nu with s0|s0
    ·linarith only[y,h.cz,um,h.b0,hg,h.q.ha,xmu,h.so,t,h.q.hc,l,A,s0,h.pay.pos,hk,h.q.he.2,h.q.hv.1,h.q.hi,lev]
    ·linarith only[t,h.so,xmu,h.q.he.2,h.pay.pos,A,h.b0,h.q.hc,h.q.hi,h.cz,y,hk,s0,l,h.q.hv.2,um,hg,lev]
   ·rcases nu with s0|s0
    ·linarith only[um,h.b0,h.q.ha,t,h.so,s0,h.q.he.2,h.q.hv.1,lmu,y,h.q.hc,h.pay.pos,A,h.cz,hk,hg,xmu,h.q.hi,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hc,h.cz,h.pay.pos,s1,xmu,t,h.q.he.2,h.so,h.b0,y,lmu,s0,hk,h.q.hi,hg,A,um,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[y,xmu,s15,h.cz,h.q.he.2,hg,s0,h.pay.pos,hk,h.b0,t,h.q.hc,h.so,s1,lmu,A,h.q.hi,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hi,h.q.hr,hk,y,h.so,h.q.hc,uk,s0,l,g,h.b0,h.cz,ut,x,h.pay.pos,re,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.q.he.2,h.so,x,h.b0,s07,h.cz,h.q.hi,A,s0,hk,h.pay.pos,s05,h.q.hc,y,g,l,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[s0,h.b0,hk,h.so,h.q.ha,lmu,y,av,h.pay.pos,h.q.he.2,hL,h.q.hv.1,cm,h.q.hi,xmu,ut,g,h.cz,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[s1,h.b0,g,lmu,um,h.q.he.2,y,s0,h.so,h.cz,h.pay.pos,h.q.hv.2,h.q.hi,xmu,A,cm,hk,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[xmu,h.cz,h.so,s0,h.b0,h.pay.pos,g,um,hk,h.q.hv.2,s1,s21,h.q.hi,h.q.hr,re,A,y,lev]
     ·linarith only[A,re,hk,h.q.hi,h.q.hr,h.b0,s1,h.q.hv.2,xmu,s0,h.cz,y,um,cm,h.so,h.pay.pos,s2,lev]
     ·linarith only[s0,xmu,y,h.q.hr,s1,h.q.hi,A,h.b0,re,h.so,hk,h.cz,h.pay.pos,um,s21,s2,h.q.hv.2,lev]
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
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hv.1,hg,high.eq,h.b0,h.q.hv.2,hw,h.so,h.q.ha,t,lev]
   ·linarith only[hg,t,hw,h.q.hv.2,h.q.hv.1,h.q.ha,h.b0,high.eq,h.so,lev]
   ·linarith only[h.cz,l,h.q.hc,h.pay.pos,y,av,h.so,la,t,hw,h.q.hX,h.b0,h.q.hv.1,hg,high.eq,ut,h.q.he.2,lev]
   ·linarith only[h.q.he.2,h.q.hX,hg,h.q.hi,h.pay.pos,A,h.q.ha,y,h.q.hL,t,h.q.hv.1,h.b0,h.q.hc,high.eq,h.cz,h.so,um,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[av,h.cz,hg,h.pay.pos,l,la,pp0,t,h.q.hc,h.so,h.b0,h.q.he.2,lev,high.eq,h.q.hv.1,y,h.q.hi,x]
    ·linarith only[l,h.q.ha,la,ut,h.q.he.2,h.cz,h.b0,h.q.hv.1,high.eq,hg,t,y,x,pp0,h.q.hi,h.q.hc,h.pay.pos,lev]
    ·linarith only[h.q.hc,l,y,h.q.hX,h.q.he.2,pp2,h.cz,h.b0,h.so,hg,h.q.hv.1,A,um,high.eq,h.pay.floor,h.q.hv.2,t,lev]
    ·linarith only[pp3,y,h.cz,pp1,h.b0,h.q.hX,h.q.he.2,t,h.q.hc,h.q.hv.1,h.so,A,hg,l,ie,high.eq,lev,um]
    ·linarith only[l,high.eq,h.q.he.2,h.cz,A,hg,h.q.hX,ie,pp1,h.so,t,h.b0,pp3,h.q.hv.1,h.q.hc,um,y,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[x,h.pay.pos,av,la,pp0,h.q.hL,h.q.he.2,h.cz,h.q.hv.1,h.so,t,hg,high.eq,lev,y,h.b0,h.q.hc,h.q.hi]
    ·linarith only[pp0,h.cz,h.b0,h.pay.pos,hg,h.q.hc,h.q.hL,ut,y,x,h.q.hv.1,h.q.hi,la,h.q.ha,h.q.he.2,lev,t,high.eq]
    ·linarith only[y,A,high.eq,h.q.hv.2,t,h.b0,hg,h.pay.floor,x,pp2,h.cz,h.q.hv.1,h.q.he.2,um,h.q.hL,h.q.hc,lev,h.so]
    ·linarith only[t,h.q.he.1,um,h.q.hL,pp3,A,high.eq,x,h.so,hg,y,h.q.hc,h.q.hv.1,h.b0,h.q.hv.2,pp1,h.cz,lev]
    ·linarith only[A,x,y,h.so,hg,h.q.hv.1,um,high.eq,t,pp3,h.q.hL,h.q.he.1,h.cz,h.q.hv.2,h.b0,h.q.hc,pp1,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[ut,h.pay.floor,um,high.w5,high.w2,t,h.q.hc,h.q.he.2,y,l,h.bi,g,h.cz,h.q.hv.1,high.eq,h.q.hv.2,h.q.hX,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[h.pay.floor,high.eq,h.q.hi,h.cz,h.bi,g,h.q.hc,h.q.he.2,s05,l,s0,A,high.w2,h.q.hX,y,s01,t,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[t,g,h.bi,lm,lev,ie,high.w2,h.pay.floor,av,pp1,h.cz,high.eq,h.q.hc,h.q.hL,y,h.q.he.2,h.q.hX,uv]
     ·linarith only[h.bi,g,h.q.hv.1,h.q.he.2,high.w2,ut,h.q.hL,pp3,high.w5,high.eq,h.q.hc,h.q.hX,y,t,pp0,lev,h.q.hi,h.cz]
     ·linarith only[t,h.bi,h.q.hL,h.q.hc,pp3,high.eq,h.q.hv.2,h.q.hX,g,h.q.he.2,pp0,y,high.w5,h.cz,ut,h.q.hi,high.w2,lev]
     ·linarith only[pp1,um,h.q.hc,h.q.hL,h.q.he.1,h.cz,h.q.hi,pp3,h.q.hv.2,lm,h.q.hX,h.bi,t,g,high.eq,A,y,lev]
     ·linarith only[um,h.q.hv.2,pp3,h.q.hc,A,h.cz,h.bi,high.eq,g,h.q.hi,lm,y,pp1,h.q.hX,h.q.hL,h.q.he.1,t,lev]
    ·linarith only[ge8,high.w2,h.q.hv.2,h.q.hc,h.cz,y,ut,um,high.w5,h.q.hL,h.q.hv.1,g,high.eq,h.pay.floor,h.q.hX,h.bi,h.q.he.2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.b0,h.q.hv.1,h.pay.pos,h.q.hX,cg,y,h.q.ha,h.cz,A,high.w2,h.so,high.eq,um,h.q.he.2,h.q.hi,g,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[av,h.q.hi,ut,high.eq,high.w2,lm,la,h.q.he.2,h.q.hX,h.q.hL,h.cz,h.pay.pos,g,cm,y,A,h.b0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y,h.q.hX,h.so,high.w2,cg,h.cz,av,h.q.hv.1,high.eq,h.pay.pos,cm,ut,h.q.ha,h.q.he.2,h.q.hL,h.b0,h.q.hi,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
