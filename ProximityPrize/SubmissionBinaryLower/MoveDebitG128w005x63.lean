import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG128w005x:Rules53 .g 128 ⟨771455144765,741163301478,-737505767563,168277456245,441047539054,-609324994198,-128271252140,0,30342383886,0,11085632623,84144443165,-227214756148,0,20801315483,3521412402,14998864637⟩:=by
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
   linarith only[h.bi,y,h.q.hc,erz,x,h.pay.pos,h.q.hv.1,l,h.q.hi,ezr,t,h.so,re,ut]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[erz,h.pay.pos,h.q.hL,h.q.hv.1,h.q.he.2,h.q.hr,h.q.hX,t,h.bi,pp1,h.limit,lev,h.q.hc,h.q.hi,av,y]
   ·linarith only[h.q.hc,h.limit,t,h.bi,h.q.hX,rb,pp1,h.q.hv.2,h.q.hL,h.q.hi,re,h.q.he.2,y,lev,um,pp0]
   ·linarith only[um,h.q.hL,y,h.q.hr,h.q.he.1,pp3,h.q.hX,h.q.hv.1,h.q.hc,h.bi,t,A,h.q.hi,h.limit,erz,lev]
   ·linarith only[h.q.hi,h.q.he.2,y,re,ut,h.q.hL,h.limit,h.bi,erz,pp0,h.q.hc,h.q.hv.2,pp3,h.q.hX,t,lev]
   ·linarith only[h.q.he.2,y,h.q.ha,h.q.hX,h.q.hv.1,h.q.hc,h.q.hv.2,pp3,h.bi,az,pp0,erz,h.q.hL,ut,t,lev]
   ·linarith only[h.bi,A,y,t,h.limit,h.q.he.2,ez,h.q.hc,rb,un,ezr,pp3,h.q.hi,h.q.hX,lev,h.q.hL]
   ·linarith only[erz,h.bi,h.q.hi,t,h.limit,pp0,pp3,h.q.hL,re,y,h.q.hc,h.q.hX,h.q.hv.2,ez,ut,lev]
  ·linarith only[h.bi,az,h.pay.floor,h.q.hv.1,y,h.q.hX,ezr,h.q.hL,erz,h.q.hc,t,um,h.q.hv.2,h.q.he.1,rb,lev]
  ·linarith only[rb,erz,h.q.he.2,h.bi,y,h.q.hv.1,h.q.hL,h.q.hX,t,h.q.hc,h.q.hv.2,h.q.hr,um,h.pay.pos,lev]
  ·linarith only[h.q.hc,h.so,h.b0,h.q.hX,um,h.q.hv.2,h.q.hL,h.q.he.2,y,h.pay.pos,kwz,t,h.q.hi,A,lev]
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
   ·linarith only[h.q.he.2,lf,h.bi,av,hg,ut,h.q.hL,y,h.q.hK,s0,h.b0,h.pay.floor,h.q.hc,h.q.hX,h.q.hv.2,uk,lev]
   ·linarith only[h.so,s0,um,h.q.ha,h.q.hc,h.b0,h.q.hL,y,h.q.he.2,h.q.hv.2,h.q.hi,h.pay.pos,A,h.q.hX,t,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[um,h.q.hL,s0,y,h.b0,A,t,hg,h.pay.pos,h.q.hi,h.q.hc,h.q.hX,h.q.hv.2,h.so,h.q.he.2,lev]
   ·linarith only[A,h.q.hi,h.q.ha,h.so,um,h.q.hL,y,t,h.b0,h.pay.pos,h.q.he.2,h.q.hv.2,s0,h.q.hc,h.q.hX,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[s0,A,h.q.hX,h.so,h.q.hL,y,h.q.hc,um,h.b0,h.pay.pos,h.q.hv.2,t,h.q.hi,h.q.he.2,hg,lev]
   ·linarith only[h.q.hv.2,h.q.hX,hg,y,h.q.hi,s0,ut,h.b0,h.q.hc,h.q.he.2,h.q.ha,h.q.hL,um,gr,h.pay.pos,h.so,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hX,y,h.bi,hw,h.q.hv.2,um,t,h.q.hi,h.q.hc,h.q.hL,hg,s0,h.q.he.2,A,h.pay.floor,h.q.ha,lev]
   ·linarith only[h.q.hX,h.q.ha,h.bi,h.q.hL,hw,t,hg,h.pay.floor,um,gr,A,h.q.hc,h.q.he.2,h.q.hi,y,h.q.hv.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.bi,s0,h.pay.floor,um,h.q.hL,hw,h.q.hv.2,y,h.q.he.2,h.q.hX,h.q.ha,hg,t,h.q.hi,h.q.hc,A,lev]
   ·linarith only[h.pay.floor,h.q.hc,gr,h.q.ha,t,h.q.he.2,h.q.hX,h.q.hi,hg,y,h.q.hv.2,h.bi,h.q.hL,hw,A,um,lev]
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
    ·linarith only[xmu,h.so,h.q.hv.2,h.q.ha,h.q.hc,A,t,s0,hk,lmu,h.q.hi,y,um,h.q.he.2,h.pay.pos,hg,h.b0,lev]
    ·linarith only[h.so,lmu,um,hg,h.pay.pos,t,hk,xmu,y,s0,h.q.hv.2,h.q.hc,A,h.q.hi,h.b0,h.q.he.2,lev]
   ·rcases nu with s0|s0
    ·linarith only[l,h.q.hv.2,hg,h.so,um,h.q.hc,A,t,y,h.q.he.2,h.q.ha,xmu,hk,h.pay.pos,h.b0,s0,h.q.hi,lev]
    ·linarith only[h.pay.pos,h.so,h.q.he.2,t,xmu,h.q.hi,hg,h.b0,y,hk,h.q.hc,l,h.q.hv.2,A,um,s0,lev]
   ·rcases nu with s0|s0
    ·linarith only[A,h.q.hv.2,h.so,h.q.hc,hg,h.q.hi,h.pay.pos,h.b0,um,lmu,xmu,s0,h.q.he.2,h.q.ha,y,t,hk,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[y,hg,um,s0,h.q.hc,h.b0,xmu,t,A,h.q.hi,h.so,hk,h.pay.pos,h.q.he.2,lmu,s1,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[lmu,A,xmu,h.b0,y,h.q.he.2,h.pay.pos,s0,t,hk,h.so,h.q.hc,h.q.hi,s1,s15,hg,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[hk,g,h.so,A,h.q.hc,s0,x,re,h.q.hi,l,h.b0,ue,h.pay.pos,y,h.q.he.2,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.pay.pos,h.so,A,s07,h.q.hi,g,hk,l,x,s05,y,s0,h.q.hc,h.q.he.2,h.b0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hk,h.b0,av,hL,ut,xmu,h.pay.pos,h.q.hv.1,h.q.he.2,h.so,h.q.hi,g,lmu,y,h.q.ha,s0,cm,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[s1,h.b0,A,lmu,h.q.hi,h.pay.pos,h.q.hv.2,cm,um,hk,g,h.so,y,xmu,s0,h.q.he.2,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[h.b0,h.q.hi,y,A,h.q.hv.2,s0,g,hk,xmu,h.q.he.2,s1,h.pay.pos,um,h.so,re,s21,lev]
     ·linarith only[h.q.hi,um,h.q.hv.2,h.so,cm,s0,xmu,s1,hk,h.pay.pos,s2,re,h.b0,h.q.he.2,A,y,lev]
     ·linarith only[h.q.he.2,h.pay.pos,xmu,s21,y,h.so,h.q.hi,um,s0,re,s2,s1,h.b0,hk,h.q.hv.2,A,lev]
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
   ·linarith only[h.b0,h.q.hv.2,h.q.ha,t,h.q.hv.1,h.so,high.eq,hw,hg,lev]
   ·linarith only[h.so,h.q.hv.2,h.q.hv.1,hg,h.b0,high.eq,hw,t,h.q.ha,lev]
   ·linarith only[hw,h.q.hc,h.pay.pos,h.q.hv.1,um,l,h.b0,hg,high.eq,h.q.ha,t,h.q.he.2,h.so,A,y,h.q.hX,lev]
   ·linarith only[h.q.hv.1,ut,h.q.he.2,h.q.hi,y,h.q.hc,av,t,h.q.ha,la,h.q.hX,h.b0,h.q.hL,high.eq,h.pay.pos,hg,lev]
   ·linarith only[t,h.q.hc,hg,high.eq,h.q.hi,A,um,h.q.hv.2,l,y,h.q.hX,h.q.he.2,h.b0,h.pay.pos,h.q.ha,h.so,lev]
   ·linarith only[high.eq,y,h.b0,ut,av,h.q.hv.1,h.q.hi,h.q.ha,x,la,h.pay.pos,h.q.hc,hg,h.q.hL,h.q.he.2,t,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[av,l,h.bi,t,h.q.hv.2,s0,h.q.ha,lev,y,high.eq,h.q.hX,pp1,g,h.q.he.2,lm,h.q.hc,h.pay.floor]
     ·linarith only[h.q.he.2,lm,y,h.bi,pp3,s0,h.q.hc,high.eq,l,h.q.hv.2,t,ut,pp0,h.q.ha,g,lev,h.q.hX]
     ·linarith only[h.q.hX,t,h.q.hi,h.bi,high.eq,s0,g,h.q.hc,h.q.ha,l,pp3,h.q.he.2,ut,lm,pp0,y,lev]
     ·linarith only[g,h.q.he.1,y,t,pp3,h.q.hv.2,h.q.hX,h.bi,um,lm,l,h.q.hc,A,s0,h.q.ha,high.eq,lev]
     ·linarith only[h.q.hv.2,A,t,h.q.hc,pp3,y,h.bi,h.q.ha,s0,lm,h.q.he.1,um,h.q.hX,l,high.eq,g,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[h.bi,h.q.hc,s01,y,pp3,s05,high.w2,h.q.hX,high.eq,lev,t,s0,A,h.q.he.2,l,g,h.q.hi]
     ·linarith only[pp2,h.q.hi,s01,h.q.he.2,high.w2,s0]
     ·linarith only[high.w2,pp1,h.q.hv.2,s0,s01,s06]
     ·linarith only[s06,h.q.hv.2,s0,s01,pp1,high.w2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[high.w2,h.b0,h.bi,h.q.hc,g,av,h.q.he.2,h.q.hX,high.eq,y7,h.q.hv.2,t,pp1,h.q.hL,lm,lev,h.pay.pos]
     ·linarith only[h.bi,high.eq,h.q.hv.1,high.w5,pp3,h.q.hL,h.q.he.2,pp0,high.w2,h.q.hi,g,ut,y7,h.q.hc,h.q.hX,t,lev]
     ·linarith only[h.q.hL,lm,h.q.he.2,t,um,g,A,h.q.hv.2,h.q.hX,h.q.hc,h.q.ha,high.eq,h.q.hi,y7,pp3,h.bi,lev]
     ·linarith only[pp3,high.eq,h.q.hc,h.bi,y,t,h.q.hv.1,h.q.hX,A,g,h.q.he.1,h.q.hv.2,lm,h.q.hL,um,pp1,lev]
     ·linarith only[high.eq,h.q.hc,um,pp1,h.q.hL,h.q.hv.2,h.q.hX,h.bi,lm,h.q.hv.1,y,g,h.q.he.1,pp3,t,A,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hc,high.w5,h.q.hi,ge8,h.bi,y,h.q.hv.1,high.w2,high.eq,h.q.hX,h.q.hL,um,lev,g,pp1,h.q.he.2,h.pay.pos]
     ·linarith only[h.bi,g,y,ge8,pp0,h.q.hL,h.q.hv.1,h.q.hi,high.w5,h.q.hc,ut,h.q.hX,h.q.he.2,high.eq,high.w2,pp3,lev]
     ·linarith only[A,h.q.hX,h.q.he.2,y,h.q.hv.2,h.q.hi,g,pp3,h.q.hc,h.bi,um,lm,h.q.hL,ge8,high.eq,lev,h.q.ha]
     ·linarith only[lm,h.bi,A,h.q.hL,high.eq,h.q.hX,g,um,h.q.hc,pp3,pp1,h.q.hv.1,ge8,y,h.q.he.1,lev,h.q.hv.2]
     ·linarith only[pp3,lm,h.q.hL,A,y,high.eq,um,h.q.hX,h.bi,h.q.hc,h.q.hv.1,ge8,h.q.he.1,pp1,h.q.hv.2,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[la,h.q.hL,high.eq,h.q.hi,ut,h.q.he.2,lm,h.pay.pos,h.b0,cg,h.q.hX,av,y,A,high.w2,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.ha,g,h.q.hX,high.w2,h.q.he.2,y,h.q.hi,h.q.hL,A,h.pay.pos,cm,h.b0,h.so,high.eq,um,h.q.hv.1,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.so,high.eq,h.pay.pos,h.q.hi,h.q.hX,g,h.q.hv.1,A,h.q.ha,high.w2,cg,h.q.he.2,y,h.q.hL,h.b0,um,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
