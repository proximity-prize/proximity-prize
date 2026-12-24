import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitP64wide0all:Rules53 .p 64 ⟨802743829320,774687549797,-727633778637,193401708951,407799712144,-331184812373,-171836581535,0,51008068259,101028256503,10937931273,73358017307,-182003144961,5788210573,5204135643,10697256239,21515805647⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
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
   linarith only[h.b0,h.q.hi,h.q.hr,h.so,h.q.hc,h.pay.pos,y,l,x,erz,h.cz,ezr,re,ut,A]
  ·linarith only[y,qz,h.pay.pos,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hr,ut,ezr,h.b0,erz,h.q.hc,h.so,l,x,lev]
  ·rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[lev,h.q.hL,h.q.ha,h.bi,h.q.hr,t,pp1,h.q.hX,h.cz,h.pay.floor,y,h.q.hv.1,h.q.he.1,um,erz,h.q.hc,h.q.hv.2]
   ·linarith only[h.limit,h.q.hi,h.cz,t,h.q.hL,rb,um,h.q.he.2,h.q.hX,h.q.hv.2,pp0,h.q.hc,re,y,h.bi,pp1,lev]
   ·linarith only[h.q.hX,h.limit,pp3,um,h.q.hv.1,erz,t,y,h.cz,h.q.hr,A,h.bi,h.q.hL,h.q.hc,h.q.he.1,h.q.hi,lev]
   ·linarith only[h.q.hc,h.cz,h.q.hi,h.q.hr,A,h.q.hL,h.q.he.1,y,h.q.hX,erz,pp3,ut,h.limit,ezr,h.bi,t,lev]
   ·linarith only[h.cz,pp0,h.bi,h.q.he.1,h.q.hL,az,h.q.hX,h.q.ha,pp3,h.q.hc,h.q.hv.2,erz,y,t,h.q.hv.1,lev,ut]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·linarith only[h.cz,h.limit,bx0t0,h.q.hL,pp0,lev,h.q.hX,h.bi,h.q.hi,y,pp3,ut,t,re,h.q.hc,erz,h.pay.common63]
    ·linarith only[erz,h.q.hX,un,bx0t1,ezr,t,h.cz,h.q.he.1,y,h.q.hi,h.bi,h.q.hL,A,h.q.hc,pp3,bx0t0,lev]
   ·linarith only[un,A,h.q.hc,h.q.hv.2,h.q.hL,pp3,h.q.hX,h.bi,h.limit,h.cz,t,ezr,erz,h.q.hi,lev,ez,y]
  ·linarith only[h.q.hv.1,rb,qz,h.q.hr,h.q.hX,h.q.hL,y,h.q.hc,um,t,h.bi,h.pay.pos,h.q.hv.2,h.q.he.1,erz,lev]
  ·rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[y,h.q.he.1,h.q.hc,h.q.hL,h.q.hv.1,h.cz,erz,pp1,t,h.q.ha,um,lev,h.q.hr,h.pay.pos,h.bi,h.q.hX,h.q.hi]
   ·linarith only[y,h.q.hv.2,rb,h.q.hc,re,h.limit,h.q.hi,h.q.hX,pp0,h.bi,pp1,um,t,h.cz,h.q.he.2,lev,h.q.hL]
   ·linarith only[h.limit,h.q.hv.1,h.bi,h.q.hr,um,erz,h.q.hX,h.q.he.1,h.q.hc,t,y,h.cz,h.q.hL,A,pp3,lev,h.q.hi]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hX,h.bi,h.q.hv.2,h.q.hL,h.cz,A,erz,y,pp3,um,h.q.hc,h.limit,t,h.q.hr,lev]
   ·linarith only[h.cz,h.q.hX,h.q.he.1,h.bi,h.q.hL,pp0,h.q.ha,y,h.q.hv.2,h.q.hv.1,h.q.hc,t,az,pp3,ut,erz,lev]
   ·linarith only[um,h.limit,h.cz,h.q.hr,h.q.hX,A,h.bi,t,erz,h.q.hi,h.q.hL,h.q.he.2,h.q.hc,y,pp3,h.q.hv.2,lev]
   ·linarith only[h.q.he.2,h.q.hX,h.limit,h.q.hr,h.q.hc,h.q.hi,h.cz,erz,h.q.hv.2,pp3,um,h.bi,t,A,y,h.q.hL,lev]
  ·linarith only[A,h.cz,h.q.he.2,h.q.hc,um,kwz,t,h.q.hX,h.b0,y,h.q.hi,h.pay.pos,h.so,h.q.hv.2,h.q.hL,lev]
  ·linarith only[h.pay.pos,A,y,h.q.hL,h.q.he.2,h.b0,t,um,h.q.hX,h.so,qz,h.q.hi,h.q.hc,kwz,h.q.hv.2,lev]
  ·linarith only[h.b0,ut,kz,h.cz,y,h.so,h.q.hc,h.q.hX,uk,h.pay.pos,h.q.hi,kwz,h.q.hL,ez,t,lev]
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
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[h.pay.pos,h.q.hi,h.q.hL,h.b0,h.q.hv.2,h.q.hX,h.so,A,h.q.he.2,hg,um,y,s0,h.q.hK,h.q.hc,lev,h.cz]
   ·linarith only[h.q.ha,h.pay.pos,h.q.hX,h.b0,h.cz,t,hg,h.so,h.q.hc,h.q.hi,y,um,s0,A,h.q.hv.1,h.q.hL,h.q.he.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,h.q.hc,h.pay.pos,h.cz,um,h.q.he.2,h.so,h.q.hL,hw,h.q.hX,A,hg,h.b0,y,h.q.hv.2,s0,lev]
   ·linarith only[s0,h.q.hc,A,h.q.hv.1,um,hg,h.cz,h.so,h.b0,h.q.hL,h.pay.pos,h.q.he.2,h.q.ha,y,h.q.hX,h.q.hi,j,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.pay.pos,h.q.hv.2,h.q.hc,l,hg,A,h.cz,s0,um,h.q.he.2,h.q.hX,y,t,h.b0,h.so,h.q.hi,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·linarith only[hg,h.q.hi,ef,h.cz,t,lev,bx0t0,her,y,h.pay.pos,h.b0,h.q.ha,h.q.hc,av,s0,h.q.hX,l,ut]
    ·linarith only[h.b0,y,l,hg,h.cz,h.pay.pos,h.q.hX,h.q.hc,h.so,bx0t1,t,h.q.hi,h.q.he.2,s0,lev,bx0t0,A,bx0t5]
  ·rcases hf with s0|s0
   ·linarith only[h.b0,h.q.hv.2,h.q.hX,h.q.hi,um,h.q.he.2,A,h.q.hc,h.so,h.pay.pos,s0,h.q.hL,hg,hw,h.cz,y,lev]
   ·linarith only[h.q.hL,A,h.q.he.2,um,h.q.hv.2,gr,h.bi,h.q.hi,h.q.hc,h.q.ha,y,t,h.cz,hg,h.pay.floor,hw,lev,h.q.hX]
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
    ·linarith only[hk,hg,h.b0,h.q.hc,t,h.q.hi,s0,h.q.he.2,h.q.ha,h.cz,um,h.pay.pos,h.q.hv.1,h.so,y,lmu,A,xmu,lev]
    ·linarith only[s0,h.q.hi,um,h.q.hc,h.pay.pos,h.q.hv.2,y,h.b0,xmu,h.cz,hg,hk,A,h.so,t,h.q.he.2,lmu,lev]
   ·rcases nu with s0|s0
    ·linarith only[y,xmu,hg,h.cz,hk,h.q.hv.1,h.q.he.2,s0,l,t,h.q.hc,h.b0,h.q.ha,h.q.hi,um,A,h.pay.pos,h.so,lev]
    ·linarith only[h.cz,hg,um,h.q.hc,hk,h.q.he.2,A,l,y,h.b0,t,h.q.hi,h.q.hv.2,xmu,h.pay.pos,h.so,s0,lev]
   ·rcases nu with s0|s0
    ·linarith only[hk,h.q.he.2,hg,um,h.so,A,h.q.hc,h.b0,y,t,h.q.hv.1,h.cz,lmu,h.q.hi,s0,xmu,h.q.ha,h.pay.pos,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.b0,hg,s1,y,h.q.hc,um,h.cz,h.q.he.2,h.pay.pos,hk,s0,h.so,t,lmu,xmu,A,h.q.hi,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[s1,h.cz,hg,h.so,A,s15,h.q.hi,t,lmu,y,h.q.he.2,h.b0,s0,xmu,hk,h.pay.pos,h.q.hc,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.pay.pos,h.q.hr,h.so,h.q.hc,s0,hk,h.q.hi,ut,h.b0,x,re,h.cz,y,uk,g,l,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s05,h.cz,s0,y,s07,h.q.hc,h.pay.pos,hk,A,h.q.he.2,x,g,h.so,l,h.b0,h.q.hi,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[cm,h.so,h.cz,xmu,s0,ut,h.b0,av,h.pay.pos,g,h.q.hX,h.q.ha,hk,h.q.hv.1,y,h.q.hi,hL,h.q.he.2,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.q.hv.2,um,s0,h.so,h.cz,A,h.b0,cm,h.q.hi,h.q.he.2,y,g,hk,s1,lmu,xmu,h.pay.pos,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[s0,h.so,h.pay.pos,s1,h.q.hr,re,g,A,h.cz,y,um,h.q.hi,h.q.hv.2,h.b0,hk,s21,xmu,lev]
     ·linarith only[A,h.q.hv.2,s2,h.so,h.cz,s0,h.q.hr,re,h.b0,xmu,h.pay.pos,hk,h.q.hi,um,s1,y,cm,lev]
     ·linarith only[y,s2,h.pay.pos,s1,h.cz,um,h.q.hr,h.b0,h.q.hv.2,h.so,s0,s21,hk,h.q.hi,xmu,A,re,lev]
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
   ·linarith only[hg,h.q.hv.1,high.eq,hw,h.so,h.q.ha,h.q.hv.2,h.b0,t,lev]
   ·linarith only[t,h.q.hv.1,h.b0,h.q.hv.2,hw,h.q.ha,high.eq,hg,h.so,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[t,h.q.hX,h.b0,h.q.ha,av,high.eq,h.so,hw,y,pp0,h.pay.pos,l,h.q.hv.1,h.q.he.2,h.cz,h.q.hc,lev,hg]
    ·linarith only[ut,h.q.hc,pp0,y,high.eq,hw,la,hg,h.b0,h.q.hv.1,l,h.q.hX,h.pay.pos,t,h.cz,h.q.he.2,h.q.ha,lev]
    ·linarith only[hw,high.eq,t,h.q.ha,hg,pp1,h.so,h.q.he.2,h.q.hv.1,h.b0]
    ·linarith only[h.q.he.2,hw,h.b0,t,hg,pp1,h.so,high.eq,ie,h.q.hv.1,lev]
    ·linarith only[h.q.he.2,h.b0,ie,hg,h.so,pp1,t,h.q.hv.1,high.eq,lev,hw]
   ·linarith only[h.cz,y,h.q.hX,h.q.he.2,hg,h.q.hi,h.q.hc,t,um,h.so,A,h.q.ha,h.b0,h.pay.pos,high.eq,h.q.hL,h.q.hv.1,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[x,h.pay.pos,h.q.he.2,y,av,pp0,h.q.hc,h.b0,h.q.hv.1,lev,la,h.so,high.eq,t,hg,h.q.hi,h.cz,l]
    ·rcases splitGap53 h.q.hp (by decide) (25) with bx0t0|bx0t0
     ·linarith only[l,lev,h.cz,la,h.q.hv.1,h.q.ha,h.q.hc,y,ut,pp0,x,h.b0,bx0t0,hg,h.pay.pos,high.eq,h.q.he.2,t]
     ·linarith only[h.so,ut,pp0,ie,x,y,h.q.he.2,h.pay.pos,h.b0,bx0t0,h.q.hc,t,h.cz,lev,g,h.q.hi,l]
    ·linarith only[A,h.cz,high.eq,l,h.q.he.2,pp2,um,h.b0,t,y,h.q.hc,h.so,x,hg,h.q.hv.1,h.pay.pos,h.q.hi,lev]
    ·linarith only[hg,h.b0,h.q.hc,ie,h.so,t,pp3,l,h.q.hv.1,h.cz,pp1,um,y,h.q.he.2,high.eq,lev,A,h.q.hX]
    ·linarith only[h.q.hc,h.q.hX,ie,pp1,y,high.eq,t,h.cz,pp3,um,h.q.hv.1,l,h.b0,A,h.q.he.2,h.so,hg,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.b0,hg,h.q.hL,h.q.hi,h.pay.pos,la,h.q.hc,h.q.he.2,h.so,av,lev,high.eq,t,y,x,pp0,h.cz,h.q.hv.1]
    ·linarith only[h.q.he.2,x,h.pay.pos,la,h.b0,high.eq,h.q.hi,h.q.ha,h.q.hv.1,pp0,ut,h.cz,y,hg,h.q.hc,h.q.hL,lev,t]
    ·linarith only[h.q.hL,h.q.hi,h.so,um,hg,h.q.he.2,A,h.q.hc,y,h.cz,h.pay.pos,high.eq,h.q.hv.1,t,x,h.b0,lev,pp2]
    ·linarith only[high.eq,t,um,h.q.hv.2,h.q.hL,pp3,h.q.he.1,h.q.hv.1,h.q.hc,h.so,hg,h.b0,x,pp1,A,y,h.cz,lev]
    ·linarith only[pp3,h.q.hv.2,A,high.eq,h.so,x,t,h.q.he.1,y,h.cz,pp1,h.b0,h.q.hc,um,h.q.hL,h.q.hv.1,hg,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hv.1,high.w2,h.cz,h.q.he.2,h.q.hv.2,l,y,um,h.bi,ut,high.eq,high.w5,t,g,h.q.hX,h.pay.floor,h.q.hc,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[l,s0,h.pay.floor,s01,h.q.he.2,h.q.hc,h.q.hi,h.cz,h.q.hX,s05,A,g,high.w2,h.bi,y,high.eq,lev,t]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·have tv0:=h.pay.pole.2.2.1 (by clear * - pp0;omega)
      rcases splitGap53 h.q.hp (by decide) (20) with bx0t0|bx0t0
      ·linarith only[hg,h.q.ha,h.q.hv.2,bx0t0,h.q.he.2,high.w2,lev,h.q.hv.1,high.eq]
      ·linarith only[bx0t0,h.q.hc,h.q.hL,pp1,h.q.he.2,lm,h.bi,h.q.hX,ie,high.eq,h.cz,y,t,av,h.pay.floor,lev,g,tv0]
     ·linarith only[h.bi,h.q.he.2,ut,pp3,pp0,pp2,h.q.hL,high.eq,h.q.ha,t,h.cz,high.w2,g,y,lm,h.q.hc,h.q.hX,lev]
     ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
      ·linarith only[lev,h.cz,high.eq,ut,h.bi,h.q.hL,h.q.he.2,g,h.q.hi,y,lm,pp0,h.q.hX,t,h.q.ha,bx0t0,h.q.hc,pp3]
      ·linarith only[h.q.hi,high.w2,bx0t1,bx0t0,h.q.he.2,pp2]
     ·linarith only[h.cz,h.q.hc,h.q.hL,h.q.hX,h.q.hi,pp3,t,A,g,high.eq,um,h.bi,h.q.he.1,lm,pp1,h.q.hv.2,y,lev]
     ·linarith only[h.cz,A,pp1,y,h.q.hc,lm,g,h.q.hv.2,h.q.hL,pp3,um,h.q.hX,h.q.hi,lev,h.bi,high.eq,t,h.q.he.1]
    ·linarith only[h.q.hv.1,g,h.q.hv.2,h.pay.floor,high.eq,high.w2,ge8,um,h.cz,ut,h.q.hc,h.q.he.2,h.bi,y,h.q.hL,h.q.hX,lev,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[high.w2,h.b0,h.q.hL,h.q.hX,h.q.hi,A,high.eq,h.so,um,h.cz,h.q.ha,y,h.pay.pos,h.q.hv.1,cg,h.q.he.2,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[high.eq,h.cz,la,h.b0,h.q.hL,y,h.q.hi,high.w2,g,ut,h.pay.pos,lm,h.q.hX,av,cm,A,h.q.he.2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,h.so,h.b0,h.q.hX,h.q.he.2,high.w2,high.eq,h.q.ha,ut,h.pay.pos,h.q.hv.1,cm,cg,h.q.hi,h.cz,h.q.hL,y,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
