import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitF64w002x:Rules53 .f 64 ⟨901237139105,723808774258,-696557852077,179594321306,396034988911,-82808860800,-60561290105,0,125055548856,168261077939,10472983803,124304600532,-280303623401,0,17969427213,0,6947530492⟩:=by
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
   linarith only[h.q.hr,h.so,h.bi,h.q.hi,h.q.he.1,h.q.hc,h.pay.pos,l,y,ezr,A,un,h.q.hK]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.bi,lev,h.q.he.1,pp1,t,h.q.hv.1,um,h.q.ha,h.q.hr,h.q.hL,erz,h.q.hc,h.pay.pos,h.q.hi,y]
   ·linarith only[h.bi,h.limit,um,h.q.hr,h.q.hv.2,rb,re,A,t,pp1,y,h.q.hL,h.q.hc,lev,h.q.hi]
   ·linarith only[h.limit,h.q.hr,t,um,erz,h.q.he.1,h.q.hi,h.q.hc,y,pp3,h.q.hL,h.bi,h.q.hv.1,A,lev]
   ·linarith only[y,h.q.hr,h.q.hL,pp3,pp0,h.bi,erz,h.limit,t,ut,h.q.hv.2,h.q.he.1,h.q.hi,h.q.hc,lev]
   ·linarith only[h.q.hc,h.q.hv.1,ut,h.q.he.1,erz,t,y,pp0,h.bi,h.q.hv.2,h.q.ha,pp3,h.q.hL,az,lev]
   ·linarith only[un,rb,h.q.hv.2,A,h.q.hc,y,ezr,h.q.he.1,t,h.bi,pp3,h.limit,h.q.hL,h.q.hi,lev]
   ·linarith only[y,h.q.he.1,h.q.hv.2,pp3,h.q.hr,h.q.hL,erz,ezr,h.limit,h.bi,t,h.q.hi,A,h.q.hc,lev]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[h.bi,y,h.q.hi,h.q.hc,ut,kz,h.q.hL,ez,low,h.q.he.1,uv,kwz,h.pay.pos,lev]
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
   ·linarith only[h.q.hL,t,um,hg,h.q.hc,h.so,h.q.hi,h.q.ha,h.q.he.1,y,h.bi,A,h.q.hv.2,x,h.pay.pos,lev]
   ·linarith only[um,h.q.hi,h.pay.pos,h.q.hv.2,A,t,x,h.bi,y,h.q.hc,h.q.he.1,hg,h.q.hL,h.so,lev]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·linarith only[h.b0,hg,t,h.so,A,y,h.bi,ie,um,h.q.hv.2,s0,h.q.hc,h.pay.pos,h.q.hL,lev]
    ·linarith only[h.bi,h.so,h.pay.pos,a1,h.q.hL,y,ie,h.q.hc,A,h.q.ha,h.q.hv.1,um,h.b0,s0,hg,lev]
   ·rcases hf with s0|s0
    ·linarith only[h.q.hc,um,A,hg,h.b0,a1,h.bi,h.so,ie,s0,h.pay.pos,l,y,h.q.he.2,lev]
    ·linarith only[h.pay.pos,h.q.hi,y,A,um,h.q.hc,hg,h.so,h.bi,h.q.he.1,l,gr,h.q.hv.2,s0,h.q.ha,lev]
   ·rcases hf with s0|s0
    ·linarith only[h.pay.pos,y,A,um,h.bi,h.q.hL,h.q.hv.2,h.q.hi,h.q.he.1,h.q.hc,a1,hg,s0,h.so,lev]
    ·linarith only[hg,h.q.hv.2,y,h.q.hL,h.q.hi,gr,h.pay.floor,h.q.he.1,um,A,h.q.ha,hw,h.q.hc,h.bi,a1,lev]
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
    ·linarith only[t,lmu,hg,h.q.hi,h.so,s0,h.q.hv.2,hk,h.q.hc,h.q.ha,h.q.he.1,h.bi,y,A,h.pay.pos,um,lev]
    ·linarith only[t,h.q.hv.2,lmu,y,h.so,A,h.pay.pos,h.q.hc,um,h.bi,hk,hg,s0,h.q.hi,h.q.he.1,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hv.2,h.pay.pos,h.q.he.1,l,h.q.hi,s0,hg,hk,um,y,t,h.bi,h.q.hc,h.q.ha,h.so,A,lev]
    ·linarith only[A,h.q.hi,y,l,h.q.he.1,h.q.hc,um,s0,t,hk,h.bi,h.pay.pos,hg,h.q.hv.2,lev,h.so]
   ·rcases nu with s0|s0
    ·linarith only[lmu,h.q.he.1,s0,y,h.q.hc,h.so,h.pay.pos,hg,hk,um,h.bi,A,t,h.q.ha,h.q.hi,h.q.hv.2,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lmu,s0,t,h.q.hc,h.q.he.1,h.so,um,ut,h.bi,hk,s1,y,h.q.hi,h.pay.pos,hg,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[A,s1,h.so,h.b0,s15,lmu,t,h.pay.pos,y,hg,s0,s16,h.q.hc,h.bi,hk,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.he.1,s0,g,h.so,h.q.hc,h.bi,uk,y,h.pay.pos,l,h.q.hr,ut,h.q.hi,ur,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.so,A,s05,hk,h.q.hc,l,h.pay.pos,h.q.hi,h.bi,s06,y,g,s0,s07,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[g,ie,h.q.ha,av,re,lmu,h.q.hv.1,h.bi,y,cm,ut,hk,h.pay.pos,s0,h.so,h.q.hi,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lmu,h.q.hv.2,h.q.he.1,g,h.q.hi,s0,h.so,y,s1,A,hk,h.bi,h.pay.pos,cm,um,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[h.q.hv.2,um,h.q.he.1,h.q.hi,h.pay.pos,h.q.hr,h.q.hK,g,s0,s1,h.so,A,y,h.bi,s21,lev]
     ·linarith only[ie,s2,ut,h.q.hi,y,h.pay.pos,re,s1,h.so,hk,uk,cm,ue,s0,h.bi,lev]
     ·linarith only[cm,h.q.hr,s1,h.q.hi,uv,ut,s21,h.bi,y,h.q.hv.2,h.so,h.pay.pos,h.q.hK,s0,h.q.he.1,lev]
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
   ·linarith only[h.b0,h.q.hv.2,h.q.hv.1,hw,high.eq,h.so,h.q.ha,t,hg,lev]
   ·linarith only[h.q.hv.2,h.so,high.eq,hw,h.b0,h.q.hv.1,h.q.ha,t,hg,lev]
   ·linarith only[h.q.ha,hw,h.pay.pos,A,t,um,h.q.hc,l,ie,h.so,hg,h.b0,h.q.hv.1,y,high.eq,lev]
   ·linarith only[high.eq,av,h.so,h.q.hc,A,h.q.he.1,ut,hg,h.pay.pos,h.bi,y,t,h.q.hL,h.q.ha,h.q.hi,lev]
   ·linarith only[hg,h.so,t,l,y,h.q.hv.2,A,um,h.q.ha,h.pay.pos,h.q.hi,h.q.hc,h.q.he.1,high.eq,h.bi,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.q.ha,pp0,high.eq,h.q.hv.1,t,hg,h.q.he.1,h.q.hi,y,av,h.bi,h.q.hL,lev,h.so,h.pay.pos,h.q.hc]
    ·rcases splitGap53 h.q.hp (by decide) (22) with cut0|cut0
     ·linarith only[high.eq,h.q.ha,h.q.hc,h.q.hi,h.q.hv.1,t,pp0,y,ut,h.q.hL,hg,la,h.b0,h.pay.pos,lev,cut0]
     ·linarith only[pp0,h.q.hv.1,h.q.hc,ie,y,h.bi,cut0,h.q.hL,h.q.hi,t,h.so,h.pay.pos,ut,lev,g]
    ·linarith only[hg,pp2,h.q.he.2,h.q.hc,high.eq,h.pay.pos,h.q.hL,t,y,h.q.hv.1,A,h.b0,um,h.q.hi,h.so,lev]
    ·linarith only[t,A,h.so,high.eq,pp3,h.q.hL,h.b0,h.q.hc,h.q.hv.2,hg,h.q.he.1,y,h.q.hv.1,pp1,lev,um]
    ·linarith only[t,A,pp3,h.q.he.1,h.q.hL,hg,h.b0,high.eq,y,um,h.q.hv.1,h.so,h.q.hc,pp1,h.q.hv.2,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[lev,t,g,high.w5,h.q.hv.1,h.q.hc,high.w2,h.q.hi,high.eq,pp1,um,h.pay.pos,y,h.bi,h.q.he.1,l]
     ·linarith only[high.w2,ut,pp3,h.q.hi,g,h.bi,h.q.hv.1,high.eq,t,h.q.hc,h.q.he.1,pp0,lm,y,l,lev]
     ·linarith only[high.eq,l,h.q.hc,ut,h.q.hi,g,y,t,pp3,h.q.ha,h.bi,lm,pp0,pp1,lev,s0]
     ·linarith only[h.bi,h.q.he.1,high.eq,A,h.q.hc,lm,h.q.ha,g,l,t,um,h.q.hv.2,s0,y,pp3,lev]
     ·linarith only[pp3,g,um,A,h.q.hc,lm,s0,h.q.ha,l,y,h.q.he.1,high.eq,h.q.hv.2,t,lev,h.bi]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[s0,g,high.eq,A,high.w2,pp3,h.q.hi,s06,h.q.hc,y,s01,t,l,s05,h.bi,lev]
     ·linarith only[h.q.he.2,s01,pp2,h.q.hi,s0,high.w2]
     ·linarith only[s0,s01,pp1,high.w2,s06,h.q.hv.2]
     ·linarith only[s06,s0,pp1,high.w2,s01,h.q.hv.2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[high.w5,h.q.hv.1,ut,h.q.hi,high.w2,h.q.he.1,h.q.hc,h.bi,h.pay.floor,um,y,high.eq,g,t,lev,h.q.hL]
    ·linarith only[h.q.hc,high.eq,h.q.he.1,h.pay.floor,h.bi,h.q.hv.1,high.w2,um,h.so,y,A,g,h.q.hi,ge8,lev,h.q.hL]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[g,A,h.q.hL,h.so,high.eq,h.q.he.1,h.pay.pos,h.q.ha,h.q.hi,h.bi,high.w2,um,cg,h.q.hv.1,y,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.so,h.q.he.1,h.q.hL,h.q.hi,A,h.pay.pos,high.w2,h.bi,cm,h.q.hv.1,y,h.q.ha,high.eq,g,lev,um]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.he.1,h.q.ha,high.w2,h.so,h.q.hv.1,g,h.q.hL,high.eq,h.pay.pos,y,h.q.hi,A,um,cg,h.bi,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
