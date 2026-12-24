import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitP32w003x:Rules53 .p 32 ⟨184935123240,111391951271,-255666196638,65697593585,67414029788,-133111622271,-41308156260,0,10648494597,184329030843,106980488,32630777921,-36182798679,297007914,2768669315,2601169779,2884102049⟩:=by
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
   linarith only[h.bi,t,ezr,h.q.hr,erz,l,y,un,h.pay.pos,h.cz,h.q.hi,x,re,h.q.hc,A]
  ·linarith only[h.pay.pos,A,t,y,ezr,qz,x,h.q.hr,re,erz,h.q.hc,l,un,h.q.hi,lev,h.bi]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[lev,h.q.hc,h.q.hi,pp0,h.q.hv.2,h.q.hr,h.q.he.2,pp1,h.q.hL,erz,h.q.ha,t,h.cz,h.bi,um,h.q.hX,y]
   ·linarith only[h.q.hL,h.cz,h.q.he.2,h.q.hX,h.bi,re,um,A,h.q.hi,h.limit,t,h.q.hc,rb,pp1,h.q.hv.2,lev,y]
   ·linarith only[h.cz,pp3,t,h.q.hL,un,y,A,h.q.hX,h.limit,h.q.hc,re,ezr,h.q.hr,h.bi,h.q.hi,erz,lev]
   ·linarith only[h.q.hi,h.bi,h.cz,erz,re,ezr,t,h.q.he.2,h.q.hX,A,h.q.hc,h.q.hL,un,pp3,y,h.limit,lev]
   ·linarith only[h.q.hv.1,un,ezr,h.q.he.2,t,h.cz,h.q.hL,h.q.ha,h.q.hv.2,h.bi,A,h.q.hX,erz,pp3,h.q.hc,lev,y]
   ·linarith only[h.cz,ezr,re,h.bi,un,h.q.hX,h.q.hi,h.limit,pp3,h.q.he.2,h.q.hc,A,h.q.hL,erz,t,y,lev]
   ·linarith only[A,h.q.he.2,h.limit,h.q.hL,h.q.hi,un,h.q.hc,h.q.hX,h.bi,h.cz,t,erz,ezr,y,re,lev,pp3]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.q.hr,h.q.he.2,rb,um,y,qz,h.q.hc,h.bi,h.q.hX,erz,A,t,lev]
  ·linarith only[h.q.hX,erz,t,um,h.q.hL,h.q.hc,h.q.he.2,h.q.hv.2,y,h.q.hr,h.cz,rb,h.bi,A,h.q.hi,lev]
  ·linarith only[x,h.q.hc,y,ut,A,t,h.so,h.cz,kwz,ez,h.pay.pos,h.bi,h.q.hi,h.q.he.2,h.q.hL,lev]
  ·linarith only[h.q.hi,A,h.q.he.2,h.q.hX,h.q.hL,t,h.so,um,h.bi,qz,kwz,h.q.hc,y,h.pay.pos,h.q.hv.2,lev]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[lev,uk,t,y,pp0,h.pay.pos,h.bi,h.q.hL,ez,h.cz,h.q.hi,h.q.hc,h.q.hX,h.q.he.1,kwz,h.so]
   ·rcases splitGap53 h.q.hp (by decide) (7) with cut0|cut0
    ·linarith only[h.q.hv.1,t,kwz,cut0,ez,lev]
    ·linarith only[h.q.hc,t,A,ut,h.q.hX,cut0,h.q.hi,kz,h.bi,h.pay.pos,ez,h.so,h.cz,lev,y,h.q.hL]
   ·linarith only[h.so,h.q.hi,h.q.hv.2,pp2,h.bi,h.q.he.2,h.q.hc,h.cz,t,pp1,y,h.q.hX,A,h.q.hL,h.pay.pos,um,lev]
   ·linarith only[t,A,h.cz,h.q.hX,h.q.hv.2,h.q.he.2,pp2,h.q.hL,h.bi,pp1,h.q.hi,um,h.pay.pos,h.so,y,lev,h.q.hc]
   ·linarith only[h.q.hL,h.q.hX,pp2,h.q.hi,pp1,um,A,h.q.he.2,h.bi,h.q.hv.2,h.cz,h.q.hc,h.pay.pos,t,y,h.so,lev]
   ·linarith only[pp1,um,pp2,h.q.he.2,A,h.bi,h.so,t,h.q.hc,h.q.hv.2,pp3,h.q.hi,h.q.hX,y,h.cz,h.q.hL,lev]
   ·linarith only[pp1,h.q.hi,pp3,h.cz,h.q.he.2,h.so,y,pp2,t,h.q.hL,um,h.q.hX,h.q.hc,A,h.q.hv.2,h.bi,lev]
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
   ·linarith only[h.cz,h.q.hv.2,h.bi,hg,h.q.hL,h.q.hi,h.q.he.1,A,h.q.hc,y,h.so,um,h.q.hX,h.pay.pos,s0,h.q.hK,lev]
   ·linarith only[A,hg,h.q.hL,h.q.hc,s0,h.q.ha,h.q.hX,t,ie,h.pay.pos,y,h.so,h.q.he.2,h.bi,h.cz,um,h.b0,lev]
  ·rcases hf with s0|s0
   ·linarith only[um,h.q.hL,h.so,s0,hg,A,h.bi,h.q.hc,y,hw,h.b0,h.q.hX,h.pay.pos,ie,h.cz,h.q.hv.2,lev]
   ·linarith only[h.q.hL,A,h.pay.pos,h.q.ha,h.bi,h.so,s0,h.b0,hg,y,h.q.hX,h.q.hc,h.q.he.2,um,j,h.cz,ie,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.pay.pos,h.q.hc,um,hg,s0,h.b0,y,A,l,h.bi,h.so,h.cz,h.q.hv.2,ie,h.q.hX,t,lev]
   ·linarith only[A,av,h.cz,t,cm,y,s0,h.q.hi,gr,h.so,h.q.ha,her,h.bi,h.q.hX,h.pay.pos,ie,l,lev]
  ·rcases hf with s0|s0
   ·linarith only[hg,h.cz,h.q.hc,hw,h.so,y,s0,h.q.hv.2,h.q.hL,h.q.hX,h.pay.pos,A,h.q.hi,h.q.he.1,h.bi,um,lev]
   ·linarith only[h.bi,A,h.q.hv.2,t,h.q.ha,h.cz,h.q.hc,h.q.he.1,h.so,hw,um,y,h.q.hi,h.q.hX,gr,h.pay.floor,h.q.hL,lev]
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
    ·linarith only[h.q.ha,h.pay.pos,A,h.q.hc,s0,h.so,xmu,h.q.he.1,um,lmu,hk,h.q.hi,hg,h.bi,h.q.hv.2,h.cz,t,y,lev]
    ·linarith only[y,h.q.hv.2,h.q.hc,hg,xmu,um,h.pay.pos,t,s0,h.bi,lmu,h.q.hi,A,hk,h.cz,h.so,h.q.he.1,lev]
   ·rcases nu with s0|s0
    ·linarith only[hg,h.cz,h.q.hv.2,xmu,h.pay.pos,h.q.hc,h.q.hi,h.q.ha,s0,hk,um,A,h.q.he.1,t,h.so,h.bi,y,l,lev]
    ·linarith only[h.q.hc,h.cz,h.q.hv.2,l,xmu,h.pay.pos,t,hk,h.q.hi,A,h.so,um,h.q.he.1,s0,hg,h.bi,y,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.pay.pos,y,h.q.hc,A,hg,um,hk,h.q.hi,h.so,t,xmu,h.q.he.1,s0,h.bi,h.q.hv.2,lmu,h.q.ha,h.cz,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[A,t,lmu,h.q.hc,um,h.q.he.1,xmu,hk,h.cz,s0,s1,h.so,h.pay.pos,y,h.bi,h.q.hr,hg,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[s15,y,h.q.hc,h.bi,t,h.pay.pos,xmu,h.cz,h.so,A,s0,s1,hk,hg,lmu,s17,s16,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hr,h.pay.pos,h.so,h.q.he.1,l,h.cz,h.q.hi,ut,hk,y,A,g,h.q.hc,x,h.bi,s0,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s0,h.cz,y,h.bi,hk,s05,A,s07,h.pay.pos,g,h.so,s06,l,x,h.q.hc,h.q.hi,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.hi,h.bi,s0,ut,ie,hk,g,h.q.hv.2,h.pay.pos,h.so,hL,A,xmu,h.q.ha,h.cz,lmu,y,cm,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[hk,cm,s1,g,h.pay.pos,y,um,h.q.hv.2,h.so,h.q.he.1,h.q.hi,lmu,h.bi,h.cz,A,s0,xmu,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[h.q.he.1,h.q.hr,y,h.q.hv.2,h.bi,s1,A,h.q.hi,h.pay.pos,h.so,um,g,h.cz,s0,xmu,s21,hk,lev]
     ·linarith only[h.bi,h.q.hv.2,um,cm,xmu,h.q.he.1,hk,s2,h.pay.pos,h.q.hr,y,s0,h.q.hi,h.so,A,h.cz,s1,lev]
     ·linarith only[s2,xmu,h.q.hr,y,h.so,hk,h.pay.pos,h.bi,h.q.hv.2,um,A,h.cz,h.q.he.1,h.q.hi,s0,s21,s1,lev]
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
   ·linarith only[h.q.hv.1,hg,h.so,h.q.hv.2,h.q.ha,high.eq,h.b0,hw,t,lev]
   ·linarith only[h.so,h.q.hv.1,hg,h.b0,h.q.hv.2,hw,high.eq,t,h.q.ha,lev]
   ·linarith only[um,high.eq,l,A,h.b0,h.q.hv.1,h.q.ha,h.so,h.pay.pos,y,h.cz,t,ie,hg,h.q.hc,hw,h.q.hX,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[high.eq,h.q.hc,h.bi,pp0,h.q.he.1,y,h.q.hi,t,h.q.hL,ie,h.q.hX,un,h.cz,lev,av,h.pay.pos,hg,h.so]
    ·rcases splitGap53 h.q.hp (by decide) (14) with cut0|cut0
     ·linarith only[A,y,h.q.hc,h.so,ut,h.q.hL,la,h.q.hX,h.pay.pos,h.cz,h.q.ha,lev,hg,t,h.b0,ie,high.eq,cut0]
     ·linarith only[y,g,um,h.q.hL,h.so,h.cz,h.q.hX,h.pay.pos,A,h.q.hc,h.q.he.1,h.bi,cut0,t,lev,ie,h.q.hi]
    ·linarith only[h.b0,hg,h.q.hv.2,t,h.so,pp2,h.q.hv.1,hw,h.q.he.2,high.eq,lev]
    ·linarith only[h.q.hv.2,hg,hw,h.b0,h.q.hv.1,pp1,high.eq,h.so,h.q.he.1,t,lev]
    ·linarith only[h.q.hv.2,high.eq,t,h.so,hw,pp1,h.q.he.1,hg,h.q.hv.1,lev,h.b0]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[un,t,high.eq,lev,h.pay.pos,x,pp0,l,h.bi,av,h.cz,h.q.hi,h.q.hv.2,hg,h.q.hc,h.so,h.q.he.1,y]
    ·rcases splitGap53 h.q.hp (by decide) (12) with cut0|cut0
     ·linarith only[h.q.ha,h.q.hc,x,h.cz,h.bi,cut0,A,h.so,lev,l,um,t,high.eq,h.pay.pos,h.q.hv.2,y,hg,h.q.he.2]
     ·linarith only[h.q.hc,ie,h.bi,h.q.hi,h.q.he.1,ut,y,g,t,cut0,h.so,x,l,h.pay.pos,lev,A,h.cz]
    ·linarith only[h.pay.floor,um,high.eq,h.q.hi,h.q.hX,t,A,h.q.hv.1,h.q.hc,pp2,hg,h.q.he.2,h.b0,y,h.cz,lev,h.so,l]
    ·linarith only[h.q.hr,y,pp1,ie,l,t,h.so,h.cz,h.q.hv.1,h.b0,hg,pp3,um,high.eq,h.q.hX,h.q.hc,A,lev]
    ·linarith only[A,ie,high.eq,y,hg,um,pp3,h.so,h.q.hX,t,h.b0,h.q.hc,h.cz,pp1,h.q.hv.1,l,h.q.hr,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with cut0|cut0
     ·linarith only[h.cz,y,h.q.hv.1,lev,t,h.q.hL,ie,av,x,h.q.hc,la,h.so,hg,un,h.pay.pos,pp0,cut0,high.eq]
     ·linarith only[h.q.hL,cut0,x,high.eq,t,h.so,y,pp0,uv,g,h.bi,ie,h.q.hc,h.cz,h.q.hi,h.q.he.1,pp1,lev]
    ·rcases splitGap53 h.q.hp (by decide) (11) with cut0|cut0
     ·rcases splitGap53 h.q.hp (by decide) (10) with cut1|cut1
      ·linarith only[lev,h.so,h.q.hv.1,t,hg,cut1,h.q.he.2,h.b0,h.q.ha,h.q.hv.2,high.eq]
      ·rcases step53 e (0) with cut2|cut2
       ·linarith only[h.q.ha,t,h.so,cut0,ie,cut2,lev,high.eq,h.q.hv.1,h.b0,hg]
       ·rcases step53 v (0) with cut3|cut3
        ·linarith only[g,h.bi,h.cz,ut,y,x,cut3,cut2,h.q.hc,h.so,cut1,A,h.pay.pos,h.q.hi,t,h.q.hL,lev]
        ·linarith only[av,h.q.hv.2,h.b0,cut3,high.eq,un,t,h.so,hg,h.q.he.2,lev,cut0]
     ·linarith only[h.q.hi,A,h.q.hL,h.pay.pos,g,h.so,ie,h.q.hv.1,cut0,h.cz,h.q.hc,x,ut,h.bi,t,y,lev]
    ·linarith only[hg,h.b0,A,h.so,y,h.q.he.2,h.q.hc,h.q.hv.1,h.q.hi,h.pay.pos,pp2,high.eq,t,h.cz,um,x,lev,h.q.hL]
    ·linarith only[h.q.he.1,h.b0,pp3,high.eq,h.q.hL,h.so,h.q.hc,h.cz,x,t,pp1,h.q.hv.1,um,A,hg,y,h.q.hv.2,lev]
    ·linarith only[h.so,h.cz,um,h.q.hc,h.q.he.1,x,h.b0,pp3,y,h.q.hL,high.eq,h.q.hv.2,t,A,hg,pp1,lev,h.q.hv.1]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.bi,l,high.w2,h.cz,s0,high.w5,A,g,y,t,h.q.hX,h.pay.floor,h.q.hc,h.q.he.1,ut,h.so,lev,high.eq]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[t,s06,h.cz,h.q.hi,s0,high.eq,h.q.hX,l,g,high.w2,s05,s01,y,h.pay.floor,A,h.q.hc,h.bi,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[av,t,uv,high.w5,h.q.hi,high.w2,y,pp0,h.cz,ie,h.pay.pos,lev,h.q.hX,h.bi,high.eq,g,h.q.hL,h.q.hc]
     ·linarith only[t,g,h.q.hc,h.q.hX,y,h.q.hL,high.eq,pp1,h.cz,ut,h.q.hi,pp3,pp2,A,ie,h.bi,high.w2,lev]
     ·rcases splitGap53 h.q.hp (by decide) (11) with cut0|cut0
      ·linarith only[pp1,h.q.hX,lm,h.q.hc,h.q.hi,y,g,high.eq,lev,t,h.bi,pp3,ut,A,high.w2,h.q.hL,h.cz,cut0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with cut1|cut1
       ·linarith only[t,h.bi,pp3,h.q.hX,h.q.hL,y,h.q.hv.1,h.cz,g,cut1,high.eq,um,cut0,h.q.hc,A,h.q.hi,lev,ie,ay]
       ·rcases step53 k (35) with cut2|cut2
        ·linarith only[A,h.bi,g,pp3,h.cz,ut,t,h.q.hc,h.q.hX,cut0,ie,high.eq,cut2,h.b0,lev,high.w5,h.q.hL,y]
        ·linarith only[ie,ya,h.q.hv.2,y,A,g,eq7,h.cz,cut1,h.q.hi,h.q.hL,cut2,um,high.eq,lev,pp3,h.q.hX,h.bi,h.q.hc]
     ·linarith only[pp2,h.q.hX,high.w2,ie,high.eq,h.q.hi,high.w5,h.bi,h.q.hL,h.q.hc,t,ut,y,pp3,h.cz,A,g,lev]
     ·linarith only[h.q.hi,g,t,h.q.hc,ie,ut,high.w5,A,high.eq,h.cz,h.q.hX,high.w2,h.q.hL,pp3,h.bi,y,pp2,lev]
    ·linarith only[ut,high.w2,h.b0,h.q.hX,high.w5,ie,h.q.hL,h.q.hv.2,ge8,h.cz,y,g,high.eq,h.pay.floor,A,h.bi,h.q.hc,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[A,h.cz,h.q.hv.2,h.q.hi,high.w2,g,um,h.q.hX,h.q.ha,y,high.eq,h.q.he.1,cg,h.bi,h.q.hL,h.pay.pos,h.so,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[av,h.q.he.1,h.bi,h.so,h.q.hX,cm,h.q.hi,high.eq,h.q.hL,high.w2,un,h.pay.pos,ie,g,h.cz,A,y,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.w2,h.so,y,h.q.ha,h.pay.pos,h.q.he.1,h.q.hi,h.cz,ut,h.bi,A,cm,h.q.hL,h.q.hv.2,cg,high.eq,h.q.hX,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
