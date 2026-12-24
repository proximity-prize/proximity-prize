import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitF64w005x:Rules53 .f 64 ⟨799477995705,711200826762,-728664191828,181739316789,420310022399,-602049338086,-69038900418,0,126436990135,0,10953347966,87626783755,-278035033793,0,16524281559,530892718,7098583424⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·have rk:b-i≤k:=by
    have h1:=h.q.hv
    have h2:=h.q.hr
    have h3:=h.bi
    have h4:=h.so
    clear * - t h1 h2 h3 h4
    omega
   linarith only[h.bi,l,h.q.hr,h.q.hc,ut,x,h.pay.pos,erz,t,y,A,h.q.hi,ezr,re]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.he.2,h.q.hc,h.q.hX,erz,h.q.hL,h.pay.pos,t,h.q.hr,h.bi,lev,h.q.hv.1,h.q.ha,pp1,um,h.q.hi,y]
   ·linarith only[h.q.he.2,h.q.hc,A,t,pp1,h.q.hv.2,rb,y,h.q.hX,re,h.limit,h.q.hL,um,h.q.hi,h.bi,lev]
   ·linarith only[pp3,h.q.hi,A,h.q.hv.1,h.q.he.1,um,h.q.hX,h.limit,erz,h.q.hr,h.bi,y,h.q.hc,h.q.hL,lev,t]
   ·linarith only[h.q.hX,pp3,h.limit,erz,h.q.hv.2,h.q.hi,ut,y,t,h.q.hL,pp0,h.q.hc,h.q.he.2,re,h.bi,lev]
   ·linarith only[az,h.q.hc,h.q.hv.2,h.q.ha,h.q.he.2,h.q.hL,pp0,t,y,h.q.hX,ut,h.q.hv.1,h.bi,pp3,erz,lev]
   ·linarith only[h.q.hc,y,h.q.hX,ez,h.q.he.2,un,ezr,h.limit,t,h.q.hL,pp3,A,rb,h.bi,h.q.hi,lev]
   ·linarith only[t,h.q.hL,h.q.hX,re,erz,ezr,h.q.hc,y,A,h.bi,h.limit,h.q.hv.2,h.q.hi,h.q.he.2,pp3,lev]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[h.q.hc,h.q.hi,h.q.hX,h.bi,h.pay.pos,ut,h.q.hL,kz,ez,low,y,uk,kwz,lev,h.so]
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
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[hg,A,h.q.hc,h.q.ha,h.pay.pos,y,h.q.hv.2,h.q.hX,h.q.hi,h.b0,t,um,x,h.so,h.q.hL,h.q.he.2,lev]
   ·linarith only[h.q.hL,h.q.hX,x,h.q.hv.2,h.bi,A,h.so,h.q.hi,um,hg,h.pay.pos,y,h.q.hc,t,h.q.he.2,lev]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·linarith only[y,h.bi,h.so,h.b0,um,h.q.hX,t,hg,s0,h.q.he.2,h.pay.pos,h.q.hv.2,h.q.hc,A,h.q.hL,lev]
    ·linarith only[h.q.hi,h.q.hv.2,h.so,h.q.hX,h.b0,h.pay.pos,h.q.hL,y,h.q.he.2,hg,h.q.hc,a1,h.q.ha,um,A,s0,lev]
   ·rcases hf with s0|s0
    ·linarith only[A,h.q.hX,h.q.he.2,um,y,h.so,l,h.q.hv.2,h.b0,h.bi,hg,s0,h.pay.pos,h.q.hc,a1,lev]
    ·linarith only[l,h.q.hc,h.pay.pos,gr,h.b0,h.q.ha,h.so,h.q.he.2,y,A,h.q.hv.2,h.q.hX,h.q.hi,hg,s0,um,lev]
   ·rcases hf with s0|s0
    ·linarith only[h.q.hc,h.q.hv.2,h.q.hL,um,A,h.q.he.2,hg,s0,h.so,a1,y,h.bi,h.q.hi,h.pay.pos,h.q.hX,lev]
    ·linarith only[A,h.q.hc,h.q.hX,h.q.hL,h.bi,h.pay.floor,h.q.ha,h.q.hv.2,um,h.q.hi,gr,a1,y,h.q.he.2,hw,hg,lev]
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
    ·linarith only[y,t,h.q.hi,lmu,A,h.so,h.q.hv.2,hg,h.b0,um,h.q.he.2,h.q.hc,xmu,s0,h.q.ha,hk,h.pay.pos,lev]
    ·linarith only[h.q.hv.2,s0,h.q.hc,hk,h.pay.pos,A,xmu,h.bi,t,h.q.hi,h.q.he.2,hg,um,lmu,y,h.so,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hi,h.q.he.2,xmu,h.pay.pos,h.b0,h.q.hv.2,h.q.ha,A,s0,um,hk,h.q.hc,y,h.so,l,hg,t,lev]
    ·linarith only[A,h.q.hc,t,um,y,h.so,s0,h.q.hv.2,h.bi,h.q.he.2,h.q.hi,h.pay.pos,hg,xmu,l,hk,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hi,h.b0,hk,s0,um,h.q.ha,lmu,h.pay.pos,hg,y,t,h.q.hc,xmu,A,h.q.he.2,h.q.hv.2,h.so,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hi,s1,um,s0,h.q.hc,h.bi,hg,h.so,y,h.q.he.2,hk,t,xmu,h.pay.pos,lmu,A,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[hk,h.q.hc,h.q.he.2,t,h.so,h.pay.pos,s1,hg,xmu,lmu,h.bi,h.b0,A,y,s0,s15,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[hk,s0,x,ue,h.so,re,g,h.pay.pos,h.q.hc,y,h.q.hi,A,h.q.he.2,h.bi,l,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.bi,s07,h.so,h.q.he.2,s05,y,h.q.hi,x,g,h.q.hc,l,hk,A,h.pay.pos,s0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hk,cm,lmu,h.so,av,xmu,h.b0,h.pay.pos,ut,g,h.q.ha,h.q.he.2,h.q.hi,y,s0,h.q.hv.2,re,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[xmu,h.bi,y,h.pay.pos,h.q.hi,s1,h.so,h.q.he.2,A,lmu,g,s0,h.q.hv.2,hk,cm,um,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[A,h.bi,h.pay.pos,h.so,h.q.hK,um,h.q.hv.2,h.q.hi,h.q.he.2,s1,re,xmu,s21,y,s0,g,lev]
     ·linarith only[A,cm,s2,ue,y,ut,s11,h.q.he.2,h.q.hi,s1,xmu,h.so,h.pay.pos,hk,rv,h.bi,lev]
     ·linarith only[y,h.q.he.2,s1,xmu,h.so,h.pay.pos,h.q.hK,s0,s21,ut,uv,h.q.hi,re,h.q.hv.2,cm,h.bi,lev]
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
   ·linarith only[h.q.ha,h.q.hv.1,hg,hw,high.eq,h.so,h.q.hv.2,t,h.b0,lev]
   ·linarith only[high.eq,hg,t,hw,h.so,h.q.ha,h.q.hv.1,h.b0,h.q.hv.2,lev]
   ·linarith only[h.q.hc,h.q.he.2,A,h.q.hX,h.b0,t,um,l,h.q.ha,hw,h.so,high.eq,h.q.hv.1,hg,h.pay.pos,y,lev]
   ·linarith only[h.q.hv.2,h.pay.pos,h.q.ha,h.q.hX,h.q.he.2,hg,h.so,ut,h.b0,h.q.hL,y,um,t,high.eq,h.q.hc,h.q.hi,lev]
   ·linarith only[t,hg,um,l,h.q.hi,h.q.ha,y,h.b0,h.q.hv.2,h.so,h.q.hc,high.eq,h.pay.pos,h.q.hX,h.q.he.2,A,lev]
   ·linarith only[hg,x,h.b0,h.q.hc,h.q.hL,t,h.q.he.2,h.q.hi,h.pay.pos,h.q.ha,h.q.hv.1,ut,y,la,high.eq,av,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hi,h.q.hX,av,h.bi,lev,h.pay.pos,h.q.he.2,h.q.hc,s0,high.eq,t,lm,l,y,pp1,h.q.ha,g]
     ·linarith only[pp3,lm,h.q.hX,high.eq,t,g,h.q.ha,y,l,pp0,h.q.hv.2,ut,h.q.hc,h.bi,h.q.he.2,s0,lev]
     ·linarith only[h.q.ha,y,h.q.hX,g,pp0,l,t,h.q.hi,ut,h.bi,h.q.hc,pp3,s0,lm,h.q.he.2,high.eq,lev]
     ·linarith only[lm,high.eq,t,s0,h.q.he.1,g,l,h.bi,h.q.hc,um,A,h.q.hX,h.q.hv.2,y,pp3,h.q.ha,lev]
     ·linarith only[pp3,um,lm,h.q.ha,l,s0,h.bi,h.q.he.1,t,A,h.q.hc,high.eq,h.q.hv.2,h.q.hX,g,lev,y]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[g,s01,h.q.hX,s05,pp3,y,h.q.he.2,l,h.bi,t,high.eq,s0,A,h.q.hi,lev,high.w2,h.q.hc]
     ·linarith only[h.q.he.2,pp2,s01,h.q.hi,high.w2,s0]
     ·linarith only[s0,s01,high.w2,s06,h.q.hv.2,pp1]
     ·linarith only[s0,pp1,s01,s06,high.w2,h.q.hv.2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hv.1,h.q.hX,h.q.hc,h.q.he.2,h.pay.floor,um,t,high.eq,g,high.w5,high.w2,h.q.hL,y,lev,ut,h.bi,h.q.hi]
    ·linarith only[h.q.hi,h.q.hv.1,high.eq,g,h.bi,h.so,um,h.q.hL,h.pay.floor,h.q.hX,y,h.q.he.2,A,high.w2,lev,ge8,h.q.hc]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[cg,h.q.hv.1,h.q.hX,h.pay.pos,h.q.hL,A,h.q.ha,h.q.he.2,h.so,g,um,y,h.q.hi,h.b0,high.eq,lev,high.w2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.hv.1,h.pay.pos,h.q.hi,h.so,h.q.ha,g,y,A,h.q.hX,high.eq,cm,h.q.he.2,h.b0,high.w2,um,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,um,h.b0,high.eq,h.q.hi,h.q.ha,h.pay.pos,h.q.hL,y,high.w2,A,h.q.hv.1,h.q.he.2,h.so,g,cg,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
