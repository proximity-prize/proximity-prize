import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG128w015x:Rules53 .g 128 ⟨853294315200,757828439264,-711684439639,178038941495,410037906645,-588076847038,-125108328116,0,32587231810,0,10699302674,142464789314,-216643586071,0,20692474052,13396220525,10425693992⟩:=by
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
   linarith only[h.q.hr,h.q.hc,erz,t,re,ut,ezr,h.pay.pos,l,h.bi,A,h.q.hi,x,y]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[um,h.q.he.1,pp1,h.pay.pos,h.q.hL,h.q.hc,t,h.q.hX,y,lev,h.q.hr,h.q.hv.1,erz,h.so,h.q.ha,h.bi]
   ·linarith only[re,h.bi,h.limit,t,um,y,h.q.hc,h.q.hi,pp1,h.q.hX,h.q.hv.2,rb,h.q.hL,A,lev,h.q.he.2]
   ·linarith only[A,t,h.limit,pp3,h.q.hv.1,h.q.hX,um,h.q.he.1,h.q.hc,erz,h.q.hi,h.bi,y,h.q.hL,h.q.hr,lev]
   ·linarith only[pp3,h.q.he.2,re,ut,h.q.hL,t,h.q.hv.2,A,y,erz,h.q.hi,h.bi,h.q.hc,h.limit,h.q.hX,lev]
   ·linarith only[h.q.ha,h.q.hv.2,h.q.hX,h.bi,t,h.q.he.2,A,ut,y,h.q.hc,h.q.hv.1,h.q.hL,az,erz,pp3,lev]
   ·rcases step53 k (36) with cut0|cut0
    ·linarith only[h.q.hX,cut0,h.limit,h.q.hL,ezr,pp3,h.q.he.2,h.q.hi,un,ez,h.bi,y,h.q.hc,A,t,lev]
    ·linarith only[h.q.hX,h.q.hL,ut,rb,t,h.bi,ez,h.q.hi,h.q.hc,pp0,h.q.hv.2,y,cut0,re,lev]
   ·linarith only[h.limit,h.q.hL,y,h.q.hv.2,pp3,ez,A,h.q.hX,h.bi,h.q.hi,t,h.q.hc,ut,erz,re,lev]
  ·linarith only[h.q.hr,h.q.he.2,erz,h.q.hv.2,h.bi,y,h.q.hv.1,h.q.hX,t,h.q.hc,h.q.hL,um,rb,A,lev]
  ·linarith only[h.q.hL,erz,t,h.q.hv.1,h.q.hv.2,y,rb,h.bi,h.q.hc,h.q.he.2,A,um,h.q.hr,h.q.hX,lev]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,t,h.pay.pos,h.q.hi,A,kwz,y,h.q.hv.2,h.b0,h.so,um,lev]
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
   ·linarith only[h.q.hX,h.so,h.pay.pos,s0,hg,h.q.he.2,h.bi,h.q.hv.2,h.q.hc,y,um,h.q.hK,A,h.q.hi,h.q.hL,lev]
   ·linarith only[h.so,h.q.hi,y,h.q.hv.1,h.q.he.2,h.b0,hg,h.q.hc,um,h.q.hX,t,A,h.q.ha,s0,h.pay.pos,h.q.hL,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.pay.pos,hg,s0,um,h.q.hi,h.q.hL,h.so,h.b0,h.q.he.2,y,h.q.hc,A,h.q.hv.2,h.q.hX,t,lev]
   ·linarith only[h.q.hc,A,h.q.he.2,h.q.hX,t,y,um,h.b0,h.so,h.q.hL,h.pay.pos,h.q.hv.1,hg,h.q.ha,h.q.hi,s0,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hL,um,t,y,hg,h.q.hc,h.q.hX,h.so,s0,A,h.q.hi,h.pay.pos,h.b0,h.q.hv.2,h.q.he.2,lev]
   ·linarith only[h.q.ha,h.b0,um,h.pay.pos,h.q.hX,s0,hg,y,h.so,h.q.hi,A,gr,h.q.hv.2,h.q.hL,h.q.hc,h.q.he.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,s0,A,h.q.hL,h.q.hc,h.bi,y,h.q.he.2,hw,h.q.hi,t,hg,h.q.ha,h.pay.floor,um,h.q.hX,lev]
   ·linarith only[um,hw,h.q.hv.2,h.q.he.2,h.q.hL,h.q.ha,h.bi,h.pay.floor,h.q.hi,h.q.hc,h.q.hX,hg,gr,A,y,t,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,h.q.hc,h.q.hi,h.q.hX,h.q.hL,hg,um,h.pay.floor,A,h.q.ha,h.q.he.2,hw,t,y,s0,h.bi,lev]
   ·linarith only[h.q.hX,hg,h.q.hc,h.q.hv.2,y,h.q.he.2,um,h.q.hi,h.q.ha,h.q.hL,h.bi,t,A,h.pay.floor,gr,hw,lev]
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
    ·linarith only[y,h.q.hi,h.pay.pos,A,h.q.he.2,h.q.hc,h.so,h.b0,hk,lmu,um,h.q.ha,hg,t,h.q.hv.1,xmu,s0,lev]
    ·linarith only[A,h.pay.pos,s0,h.q.he.2,hk,h.q.hi,h.q.hc,t,hg,h.b0,h.so,y,um,xmu,lmu,h.q.hv.2,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.ha,hg,xmu,y,s0,A,h.q.hv.1,um,h.q.he.2,t,h.so,h.q.hi,h.pay.pos,h.b0,hk,l,h.q.hc,lev]
    ·linarith only[h.q.hv.2,y,h.b0,A,xmu,h.pay.pos,h.q.hc,l,h.q.hi,h.q.he.2,s0,hg,h.so,um,hk,t,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.so,um,hg,y,h.q.hi,lmu,hk,xmu,h.b0,t,A,h.q.ha,s0,h.pay.pos,h.q.hc,h.q.hv.1,h.q.he.2,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.b0,s1,h.pay.pos,h.so,h.q.he.2,h.q.hc,um,A,t,hg,s0,xmu,lmu,y,h.q.hi,hk,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[h.b0,hk,h.q.hi,lmu,A,s1,h.q.hc,y,h.q.he.2,s15,h.so,hg,h.pay.pos,t,s0,xmu,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 k (0) with cut0|cut0
     ·linarith only[g,hk,h.pay.pos,h.b0,lev,x,h.q.he.2,h.q.hv.1,h.so,l,cut0,A,ut,y,h.q.hc,re]
     ·linarith only[h.bi,A,ut,y,cut0,x,h.q.hi,h.q.he.2,g,h.q.hc,s0,h.pay.pos,re,l,hk,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with cut0|cut0
     ·linarith only[h.q.he.2,cut0,s07]
     ·linarith only[h.q.hc,s0,l,hk,h.b0,x,lev,s05,A,h.q.hi,g,h.q.he.2,y,h.so,cut0,h.pay.pos]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.hi,ut,g,A,hL,xmu,h.q.ha,cm,h.q.he.2,h.q.hv.1,h.so,h.b0,s0,hk,lmu,h.pay.pos,y,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.q.he.2,y,um,h.q.hv.2,xmu,h.so,s1,A,h.pay.pos,g,h.b0,h.q.hi,cm,lmu,hk,s0,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[s0,A,h.q.hv.2,y,hk,g,h.q.hi,s21,re,h.pay.pos,xmu,h.q.he.2,h.b0,um,h.so,lev,s1]
     ·linarith only[s1,h.so,h.b0,h.pay.pos,s2,um,A,s0,h.q.he.2,h.q.hv.2,re,h.q.hi,y,hk,cm,xmu,lev]
     ·linarith only[h.pay.pos,xmu,h.q.hv.2,h.q.he.2,s2,re,h.so,A,s1,s0,h.b0,hk,y,s21,um,h.q.hi,lev]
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
   ·linarith only[h.q.hv.1,h.q.ha,t,h.b0,h.so,h.q.hv.2,hw,hg,high.eq,lev]
   ·linarith only[h.so,h.q.hv.1,t,h.q.ha,high.eq,hw,h.b0,h.q.hv.2,hg,lev]
   ·linarith only[t,h.q.hX,h.so,l,A,h.pay.pos,hw,h.q.he.2,high.eq,hg,um,h.b0,h.q.ha,y,h.q.hv.1,h.q.hc,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.so,h.q.hL,h.q.hv.1,pp0,h.q.ha,hg,t,y,h.b0,h.q.hX,h.pay.pos,av,high.eq,h.q.hc,h.q.hi,h.q.he.2,lev]
    ·rcases splitGap53 h.q.hp (by decide) (57) with cut0|cut0
     ·linarith only[h.pay.pos,h.q.hv.1,A,h.q.hc,h.q.ha,h.q.hL,h.q.he.2,h.q.hX,la,high.eq,ut,t,hg,h.b0,cut0,y,lev]
     ·linarith only[h.q.hv.2,t,h.so,h.q.hi,y,A,ut,h.b0,g,h.pay.pos,h.q.he.2,h.q.hL,cut0,h.q.hX,lev,h.q.hc]
    ·linarith only[h.q.he.2,t,pp2,hg,high.eq,h.so,h.q.hv.2,h.b0,hw,h.q.hv.1,lev]
    ·linarith only[h.b0,high.eq,h.so,h.q.he.1,hg,pp1,hw,h.q.hv.1,t,h.q.hv.2,lev]
    ·linarith only[hw,h.so,pp1,hg,t,h.q.he.1,h.q.hv.2,h.q.hv.1,h.b0,high.eq,lev]
   ·linarith only[um,h.q.he.2,h.q.hX,h.q.ha,y,A,h.q.hv.1,h.so,h.q.hc,hg,h.pay.pos,high.eq,h.q.hi,h.b0,t,l,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[lev,h.pay.pos,h.q.hc,h.q.hv.1,h.q.hi,h.q.ha,av,y,h.q.he.2,h.so,h.b0,x,h.q.hL,high.eq,t,hg,pp0]
    ·rcases splitGap53 h.q.hp (by decide) (44) with cut0|cut0
     ·linarith only[cut0,h.b0,lev,hg,A,h.q.hc,h.q.ha,h.q.hL,h.q.hv.1,high.eq,t,x,h.so,h.pay.pos,ut,y,h.q.he.2]
     ·linarith only[h.q.hv.2,t,cut0,h.q.hL,ut,x,h.so,h.q.hi,y,h.b0,g,A,h.pay.pos,h.q.hc,lev,h.q.he.2]
    ·linarith only[t,h.pay.floor,x,pp2,h.q.he.2,y,hg,h.q.hv.1,A,h.q.hL,h.q.hi,h.so,h.b0,high.eq,h.q.hc,lev,um]
    ·linarith only[h.q.hL,y,h.q.hv.2,um,pp3,h.q.he.1,h.q.hc,h.b0,hg,high.eq,pp1,A,x,t,h.q.hv.1,h.so,lev]
    ·linarith only[h.q.he.1,pp1,um,h.q.hc,hg,x,high.eq,h.q.hL,pp3,h.q.hv.2,A,h.so,h.q.hv.1,t,h.b0,y,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[y,h.q.hi,h.bi,t,h.pay.pos,h.q.hc,g,h.q.he.2,h.q.hv.1,h.q.hX,l,um,high.eq,high.w5,high.w2,pp1,lev]
     ·linarith only[h.q.hc,pp3,l,A,h.bi,lm,g,t,ut,s0,h.q.hX,h.q.hv.2,h.q.he.2,high.eq,h.q.ha,y,lev]
     ·rcases splitGap53 h.q.hp (by decide) (42) with cut0|cut0
      ·linarith only[h.q.ha,lev,pp1,h.q.hv.1,high.w2,cut0,h.q.he.2,high.eq,hg]
      ·linarith only[high.w5,h.bi,h.q.hc,g,h.q.hi,cut0,high.eq,y,l,h.q.hX,h.q.he.2,pp3,ut,s0,A,t,lev]
     ·linarith only[um,h.q.hc,h.q.hv.2,h.q.ha,h.bi,y,high.eq,t,h.q.hX,l,s0,pp3,h.q.he.1,g,lm,A,lev]
     ·linarith only[h.q.hv.2,h.bi,lm,h.q.ha,s0,A,um,h.q.hX,high.eq,pp3,l,y,h.q.hc,t,g,h.q.he.1,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[s01,high.eq,t,h.q.hi,h.q.hc,g,A,lev,high.w2,y,h.q.he.2,l,s0,h.bi,s05,pp3,h.q.hX]
     ·linarith only[pp2,h.q.he.2,h.q.hi,high.w2,s0,s01]
     ·linarith only[s01,pp1,s0,s06,high.w2,h.q.hv.2]
     ·linarith only[pp1,high.w2,s01,h.q.hv.2,s0,s06]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[lev,high.w5,h.bi,high.w2,h.q.hc,pp1,high.eq,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hL,y7,h.q.hX,t,g,um,h.pay.pos]
     ·linarith only[high.w5,y7,g,pp3,h.q.hi,high.eq,t,h.bi,ut,h.q.he.2,high.w2,h.q.hX,h.q.hv.1,A,lev,h.q.hL,h.q.hc]
     ·linarith only[h.q.he.2,h.bi,h.q.hi,g,t,y7,h.q.ha,high.eq,h.q.hv.2,um,pp3,h.q.hL,A,lm,h.q.hX,h.q.hc,lev]
     ·linarith only[h.bi,high.eq,pp3,A,h.q.hX,g,lm,pp1,um,h.q.hv.2,h.q.hv.1,h.q.hL,y,h.q.he.1,h.q.hc,lev,t]
     ·linarith only[t,h.q.hX,h.q.hv.2,h.q.he.1,um,y,h.q.hc,pp1,pp3,high.eq,h.bi,g,A,lm,h.q.hv.1,lev,h.q.hL]
    ·linarith only[h.pay.floor,high.w2,h.q.hi,h.q.he.2,A,h.q.hc,ut,high.eq,ge8,h.q.hX,high.w5,g,h.q.hL,h.q.hv.1,h.bi,y,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[high.w2,high.eq,av,lm,ut,h.b0,h.q.he.2,h.q.hL,A,cg,h.pay.pos,h.q.hX,h.bi,la,y,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[y,high.w2,h.q.hX,h.so,h.q.he.2,g,h.q.hv.1,um,h.q.ha,high.eq,A,cm,h.pay.pos,h.bi,h.q.hi,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[cg,h.so,h.q.hv.1,h.pay.pos,um,A,h.q.hX,h.q.he.2,y,high.eq,h.bi,h.q.ha,high.w2,g,h.q.hL,h.q.hi,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
