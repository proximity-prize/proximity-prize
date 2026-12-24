import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG64w004x:Rules53 .g 64 ⟨788396709948,775834611113,-732160482319,174878514998,430047891359,-604926405256,-144725502222,0,34138147429,501285010771,11005658278,85372696679,-211318380279,0,16512785684,336757685,16028551633⟩:=by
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
   linarith only[h.bi,h.q.hc,A,y,ezr,l,ue,erz,re,h.q.hi,x,h.q.hr,h.pay.pos,t]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[lev,h.q.hc,pp1,h.q.ha,h.q.hr,h.q.hi,um,y,h.q.hX,t,h.pay.pos,h.bi,h.q.hL,h.q.hv.1,h.q.he.1,erz]
   ·linarith only[y,um,h.q.hv.2,pp1,pp0,h.q.hL,h.q.hX,h.q.hi,rb,h.q.hc,re,t,h.limit,h.q.he.2,lev,h.bi]
   ·linarith only[y,A,h.bi,um,h.q.hX,h.limit,h.q.hv.1,h.q.he.1,h.q.hr,erz,h.q.hL,pp3,h.q.hc,h.q.hi,t,lev]
   ·linarith only[h.q.hi,erz,h.q.hX,h.q.hc,h.q.hL,t,h.q.hv.2,pp0,h.bi,h.q.he.2,ut,pp3,h.limit,y,re,lev]
   ·linarith only[h.q.he.2,h.q.hc,h.q.hL,h.q.hX,pp0,h.q.ha,erz,y,h.bi,az,ut,t,h.q.hv.1,pp3,h.q.hv.2,lev]
   ·rcases step53 k (18) with cut0|cut0
    ·linarith only[t,ez,h.q.hc,h.q.hL,y,A,h.bi,lev,cut0,h.limit,ezr,pp3,h.q.hX,h.q.he.2,un,h.q.hi]
    ·linarith only[re,y,ut,t,h.q.hi,pp0,h.q.hc,h.q.hL,h.q.hv.2,cut0,lev,h.q.hX,rb,ez,h.bi]
   ·linarith only[ut,re,h.q.hc,h.q.hi,h.q.hv.2,h.limit,erz,y,pp0,h.q.hX,ez,pp3,h.q.hL,h.bi,lev,t]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[lev,y,h.q.ha,h.pay.pos,h.q.hi,h.q.hL,h.q.hX,h.q.he.1,h.q.hc,um,h.bi,h.q.hr,pp1,erz,t,h.q.hv.1]
   ·linarith only[re,h.q.hv.2,y,h.q.hX,pp0,h.q.he.2,h.limit,pp1,h.q.hL,h.q.hc,t,um,h.q.hi,rb,h.bi,lev]
   ·linarith only[h.q.hv.1,h.q.hX,pp3,A,t,h.q.hi,h.q.he.1,h.q.hc,h.limit,h.q.hr,um,erz,y,lev,h.bi,h.q.hL]
   ·linarith only[t,h.q.hc,um,y,h.q.hr,h.q.hv.2,h.q.hi,A,h.limit,pp3,h.q.hL,erz,h.bi,h.q.hX,h.q.he.2,lev]
   ·linarith only[h.q.hv.1,t,ut,h.q.hL,pp3,pp0,erz,y,h.bi,h.q.he.2,h.q.ha,h.q.hc,h.q.hX,az,h.q.hv.2,lev]
   ·linarith only[h.pay.pos,t,h.q.he.2,h.q.hX,h.q.hv.2,y,h.bi,h.q.hr,pp0,h.q.hc,h.q.hi,h.limit,ut,pp3,h.q.hL,lev]
   ·linarith only[h.bi,h.q.he.2,A,t,y,h.q.hi,h.q.hX,h.q.hc,h.limit,h.q.hr,um,h.q.hv.2,pp3,h.q.hL,erz,lev]
  ·linarith only[erz,h.q.hv.1,h.q.hv.2,um,h.q.hL,h.pay.pos,h.q.hc,h.q.he.2,h.q.hX,h.q.hr,t,y,rb,h.bi,lev]
  ·linarith only[kwz,h.q.hi,h.q.hX,y,h.b0,t,h.q.hL,um,h.so,h.q.hc,h.q.hv.2,h.pay.pos,A,h.q.he.2,lev]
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
   ·linarith only[h.q.hL,h.b0,av,h.pay.floor,ut,h.q.he.2,uk,hg,y,h.q.hv.2,h.q.hX,s0,h.q.hK,h.bi,lf,h.q.hc,lev]
   ·linarith only[h.q.hc,um,h.q.hi,h.q.hX,h.pay.pos,h.b0,h.q.hv.1,A,s0,h.so,t,h.q.hL,h.q.he.2,y,h.q.ha,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,A,h.so,h.q.hi,um,h.q.hc,h.q.hv.2,hg,t,h.q.hX,h.q.he.2,s0,h.q.hL,h.b0,h.pay.pos,lev]
   ·rcases splitGap53 h.q.hp (by decide) (34) with cut0|cut0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,cut0,hg,h.so,t,s0,lev,h.b0,h.q.hv.2]
    ·linarith only[h.q.hc,A,h.q.ha,ut,hg,h.q.hL,h.pay.pos,s0,h.so,h.q.hi,h.q.hX,av,t,y,h.b0,lev,cut0]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,h.b0,h.so,t,um,y,h.pay.pos,h.q.hv.2,h.q.hL,h.q.hX,s0,h.q.hc,h.q.he.2,hg,A,lev]
   ·linarith only[A,h.so,ut,hg,h.q.ha,h.q.hi,y,av,s0,h.q.hX,t,h.pay.pos,her,h.q.hc,h.q.hL,lev,h.b0]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hL,hg,h.q.hi,h.pay.floor,s0,h.q.ha,h.q.hv.2,hw,A,t,um,h.q.hc,y,h.bi,h.q.hX,h.q.he.2,lev]
   ·linarith only[y,h.q.he.2,t,um,hg,h.q.hX,h.bi,A,h.q.hc,h.q.hL,hw,h.pay.floor,h.q.hi,gr,h.q.ha,h.q.hv.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[t,h.q.he.2,h.bi,h.q.ha,h.q.hX,h.pay.floor,h.q.hc,um,A,h.q.hL,h.q.hi,hw,y,hg,h.q.hv.2,s0,lev]
   ·linarith only[h.q.hv.2,hw,h.q.he.2,hg,gr,h.pay.floor,um,t,h.q.hi,y,h.q.hL,h.q.hc,A,h.q.hX,h.bi,h.q.ha,lev]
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
    ·linarith only[lmu,A,h.so,y,h.pay.pos,um,xmu,hg,s0,h.q.hc,t,h.q.hi,h.b0,hk,lev,h.q.ha,h.q.he.2,h.q.hv.1]
    ·linarith only[y,h.q.hv.2,um,xmu,hg,t,h.pay.pos,hk,h.so,h.q.hi,h.q.he.2,lmu,A,h.q.hc,h.b0,s0,lev]
   ·rcases nu with s0|s0
    ·linarith only[hk,A,h.pay.pos,t,h.q.ha,h.q.hc,h.q.he.2,hg,h.so,l,y,um,h.b0,h.q.hi,xmu,s0,h.q.hv.1,lev]
    ·linarith only[A,h.so,y,t,l,hg,h.q.hv.2,h.q.he.2,h.q.hc,hk,um,h.pay.pos,xmu,s0,h.b0,h.q.hi,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hc,xmu,y,h.q.hv.1,h.pay.pos,um,hk,s0,h.so,A,hg,h.b0,h.q.hi,t,lmu,h.q.ha,h.q.he.2,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[hg,s0,xmu,um,h.pay.pos,h.q.he.2,h.q.hi,s1,y,h.so,hk,A,t,h.q.hc,h.b0,lmu,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[y,lmu,s0,A,hk,h.b0,hg,s15,h.q.hc,t,h.so,h.q.he.2,h.q.hi,h.pay.pos,xmu,s1,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[y,s0,ut,h.q.hr,x,h.q.hc,re,h.pay.pos,h.so,hk,h.q.hi,g,h.b0,uk,l,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.so,s07,y,x,h.b0,s05,s0,h.q.hi,h.q.he.2,A,h.q.hc,h.pay.pos,g,hk,l,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.hi,y,h.q.he.2,h.q.hv.1,xmu,hL,s0,g,lmu,h.b0,cm,av,ut,hk,h.so,h.q.ha,lev,h.pay.pos]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[s1,xmu,hk,h.b0,cm,s0,lmu,A,h.q.hi,y,um,g,h.so,h.pay.pos,h.q.hv.2,h.q.he.2,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[re,h.pay.pos,um,h.q.hi,g,hk,y,A,h.q.hr,xmu,h.q.hv.2,s21,h.b0,h.so,s1,s0,lev]
     ·linarith only[um,h.so,y,re,s0,h.q.hr,h.pay.pos,h.b0,A,h.q.hv.2,xmu,hk,s2,h.q.hi,s1,cm,lev]
     ·linarith only[h.pay.pos,h.q.hr,s0,s2,s1,s21,h.q.hv.2,h.q.hi,xmu,A,h.b0,h.so,y,re,um,hk,lev]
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
   ·linarith only[h.b0,high.eq,h.q.hv.1,t,hw,h.q.hv.2,hg,h.q.ha,h.so,lev]
   ·linarith only[h.so,hw,h.q.hv.2,hg,high.eq,t,h.q.hv.1,h.q.ha,h.b0,lev]
   ·linarith only[h.q.hc,h.pay.pos,l,h.q.ha,y,h.so,um,h.q.he.2,h.q.hv.1,h.b0,h.q.hX,A,hw,high.eq,hg,t,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[av,h.pay.pos,y,high.eq,hg,h.so,h.q.he.2,h.q.ha,h.q.hc,h.q.hv.1,h.b0,h.q.hL,h.q.hX,lev,pp0,h.q.hi,t]
    ·rcases splitGap53 h.q.hp (by decide) (28) with cut0|cut0
     ·linarith only[h.pay.pos,h.q.ha,h.q.hX,h.q.hv.1,lev,y,h.so,h.b0,high.eq,hg,cut0,ut,h.q.hc,pp0,h.q.hL,t,h.q.he.2]
     ·linarith only[h.q.he.1,h.q.hL,h.pay.pos,hg,t,h.so,A,y,high.eq,h.q.hc,un,av,h.b0,cut0,h.q.hi,h.q.hX,lev]
    ·linarith only[h.q.he.2,t,hw,h.b0,h.q.hv.2,h.q.hv.1,h.so,hg,high.eq,lev,pp2]
    ·linarith only[h.q.hv.2,h.so,hg,h.b0,high.eq,hw,h.q.he.1,pp1,t,h.q.hv.1,lev]
    ·linarith only[hw,h.q.hv.1,t,h.so,h.q.he.1,h.b0,hg,pp1,h.q.hv.2,high.eq,lev]
   ·linarith only[A,h.q.he.2,h.so,hg,l,h.pay.pos,h.q.ha,t,h.q.hX,h.q.hc,h.q.hv.1,y,um,h.q.hi,high.eq,h.b0,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[x,high.eq,y,h.b0,lev,h.q.hc,h.q.hv.1,h.q.hL,h.pay.pos,pp0,h.q.hi,h.so,av,la,h.q.ha,hg,t]
    ·rcases splitGap53 h.q.hp (by decide) (22) with cut0|cut0
     ·rcases step53 e (0) with cut1|cut1
      ·linarith only[h.q.ha,high.eq,cut1,t,h.q.hv.1,h.so,cut0,h.b0,lev,h.q.hv.2,hg]
      ·linarith only[x,y,t,h.q.ha,pp0,cut1,hg,h.q.hv.1,ut,h.q.hL,h.q.hc,h.q.hi,h.pay.pos,lev,h.b0,la,high.eq]
     ·linarith only[g,y,x,cut0,t,pp0,ut,h.q.hc,h.b0,h.q.hi,h.so,h.q.hL,h.q.hv.2,lev,h.pay.pos,h.q.he.1]
    ·linarith only[um,h.q.he.2,x,h.q.hv.1,hg,h.q.hi,h.pay.pos,high.eq,h.b0,h.q.hc,h.q.hL,pp2,y,t,A,lev,h.so]
    ·linarith only[hg,h.q.he.1,pp3,t,h.so,high.eq,h.q.hc,x,um,h.q.hv.2,y,h.q.hv.1,h.b0,pp1,A,h.q.hL,lev]
    ·linarith only[h.q.hc,high.eq,pp3,h.so,um,A,h.q.hv.1,pp1,h.q.hv.2,hg,y,h.b0,t,h.q.he.1,x,h.q.hL,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hX,lm,h.bi,ie,h.q.he.1,h.q.hc,t,y,high.eq,g,pp1,s0,av,lev,high.w2,l,h.pay.floor]
     ·rcases splitGap53 h.q.hp (by decide) (20) with cut0|cut0
      ·linarith only[h.q.ha,hg,high.eq,h.q.he.2,lev,h.q.hv.2,high.w2,h.q.hv.1,cut0]
      ·rcases step53 e (0) with cut1|cut1
       ·rcases splitGap53 h.q.hp (by decide) (21) with cut2|cut2
        ·linarith only[hg,h.q.ha,high.eq,cut1,h.q.hv.2,h.q.hv.1,cut2,lev,high.w2]
        ·linarith only[h.q.hX,s0,t,g,h.q.he.1,y,pp1,h.bi,h.q.hi,h.q.hc,pp3,l,cut2,high.eq,ut,lev,pp0]
       ·linarith only[h.q.hi,h.bi,g,t,l,cut0,pp3,pp2,h.q.hc,pp0,h.q.hX,cut1,ut,high.eq,y,s0,lev]
     ·rcases splitGap53 h.q.hp (by decide) (20) with cut0|cut0
      ·linarith only[high.w2,high.eq,lev,h.q.hv.1,cut0,h.q.he.2,h.q.ha,h.q.hv.2,hg]
      ·rcases step53 k (53) with cut1|cut1
       ·linarith only[high.eq,cut1,h.q.he.2,pp1,g,lev,lm,s0,t]
       ·linarith only[h.q.ha,h.q.hi,h.q.hc,ut,high.eq,h.bi,l,pp0,h.q.hX,g,s0,h.q.he.2,y,pp3,cut1,lev,t]
     ·linarith only[high.eq,g,lm,h.bi,h.q.hc,pp3,h.q.hv.2,y,l,A,h.q.hX,s0,h.q.ha,um,h.q.he.1,t,lev]
     ·linarith only[g,A,h.q.ha,y,h.q.he.1,h.q.hv.2,um,lm,pp3,s0,l,h.bi,h.q.hc,high.eq,h.q.hX,t,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[s0,h.q.hX,pp3,y,h.q.hi,s05,g,high.w2,t,h.q.he.2,h.bi,h.q.hc,s01,lev,A,high.eq,l]
     ·linarith only[h.q.hi,s01,h.q.he.2,s0,pp2,high.w2]
     ·linarith only[s01,s06,h.q.hv.2,s0,pp1,high.w2]
     ·linarith only[s01,pp1,high.w2,s0,s06,h.q.hv.2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[y7,h.q.hL,h.q.hc,high.eq,h.q.hX,ie,av,t,h.pay.pos,h.b0,high.w5,h.q.hv.1,g,high.w2,h.bi,pp1,lev]
     ·linarith only[pp0,h.q.he.2,high.w2,g,y7,h.q.hv.1,t,h.q.hi,h.q.hc,h.bi,ut,pp3,high.w5,h.q.hL,high.eq,h.q.hX,lev]
     ·linarith only[ut,h.q.ha,t,h.bi,h.q.hX,lm,h.q.hv.2,pp0,h.q.hi,high.eq,h.q.he.2,g,h.q.hL,pp3,h.q.hc,lev,y7]
     ·linarith only[high.eq,y,t,um,pp3,A,h.bi,h.q.hX,h.q.hi,lm,h.q.hc,h.q.hv.2,pp1,h.q.hL,h.q.he.1,g,lev]
     ·linarith only[A,h.bi,high.eq,h.q.hL,h.q.he.1,pp3,h.q.hX,h.q.hc,um,y,t,lm,pp1,h.q.hv.2,h.q.hi,g,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.he.1,ge8,h.q.hc,h.bi,h.q.hv.1,h.q.hL,g,high.eq,h.q.hX,high.w2,h.q.hi,y,lev,um,high.w5,pp1,h.pay.pos]
     ·linarith only[h.q.hv.1,y,h.q.hL,h.q.hi,ge8,ut,g,high.w5,high.w2,h.q.hX,h.bi,pp3,pp0,h.q.he.2,h.q.hc,high.eq,lev]
     ·linarith only[high.eq,h.q.hL,pp3,A,ge8,h.q.he.2,h.q.hi,y,um,h.q.hc,h.q.hv.2,lm,h.q.hX,h.bi,g,lev,h.q.ha]
     ·linarith only[h.q.hc,pp1,high.eq,h.q.hL,h.bi,A,h.q.hv.2,h.q.hX,ge8,g,y,h.q.he.1,h.q.hi,lm,um,lev,pp3]
     ·linarith only[A,h.q.he.1,g,h.q.hX,h.q.hv.2,ge8,h.q.hL,h.q.hc,lm,h.q.hi,high.eq,h.bi,y,pp1,pp3,um,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.hX,h.b0,cg,un,av,h.q.he.2,lm,h.so,h.pay.pos,g,y,high.w2,h.q.hi,A,lev,high.eq,h.q.hL]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lm,y,g,h.q.hi,h.b0,av,h.pay.pos,ut,la,high.w2,h.q.hL,cm,A,h.so,h.q.hX,high.eq,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.ha,h.q.hi,y,h.q.hL,cg,h.q.hX,h.so,h.b0,high.eq,h.q.he.2,av,h.q.hv.1,cm,h.pay.pos,ut,high.w2,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
