import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitF32w003x:Rules53 .f 32 ⟨703385178617,627811768380,-690066196722,215078097199,355209286038,-570287382135,-89047192618,0,118651037239,782535302784,10375857858,193565227430,-252698193168,0,13736616162,0,6591724291⟩:=by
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
   linarith only[h.bi,h.q.hc,h.pay.pos,h.q.hr,t,erz,ezr,l,h.q.hi,y,A,re,ut]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[pp0,h.bi,h.q.hv.2,lev,h.q.hL,erz,h.q.hv.1,um,pp1,h.q.hr,h.q.ha,h.q.hc,y,t,h.q.he.1]
   ·linarith only[rb,y,A,um,h.q.hi,re,pp1,h.q.hL,h.q.hc,h.bi,t,h.q.hv.2,h.limit,lev,h.q.he.2]
   ·linarith only[h.q.hr,t,pp3,h.q.hv.2,um,h.bi,y,erz,h.q.he.1,h.q.hc,lev,h.q.hL,h.limit,h.q.hv.1,A]
   ·linarith only[t,h.q.hL,h.q.he.2,h.q.hc,re,erz,h.bi,pp3,h.limit,y,h.q.hv.2,ut,h.q.hi,lev,A]
   ·linarith only[erz,az,t,ut,h.q.hc,h.q.he.2,h.q.hv.2,h.q.hL,h.q.ha,pp3,h.bi,h.q.hv.1,y,A,lev]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with cut0|cut0
    ·linarith only[A,cut0,ezr,un,h.pay.pos,h.q.hL,h.q.hi,ay,re,t,h.q.hc,y,h.bi,lev,pp3,h.limit]
    ·rcases step53 k (9) with cut1|cut1
     ·linarith only[h.limit,y,un,ez,lev,h.q.hL,pp3,h.q.hc,cut1,A,h.bi,ezr,cut0,h.oddLimit,t,h.q.hi]
     ·linarith only[h.limit,pp3,h.q.hc,ut,erz,h.q.hv.1,h.q.hL,h.bi,y,ezr,cut1,rb,ez,A,lev]
   ·linarith only[erz,y,pp3,h.bi,h.b0,t,h.q.hL,h.q.he.2,h.q.hc,A,ezr,h.limit,h.q.hv.2,un,lev]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with cut0|cut0
    ·linarith only[lev,kwz,low,ez,cut0,h.q.hv.1]
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with cut1|cut1
     ·linarith only[h.so,h.q.hv.2,uv,y,h.q.hL,h.q.he.2,h.pay.pos,h.q.hc,lev,h.b0,h.q.hi,kwz,cut1,pp0]
     ·linarith only[y,h.q.hc,h.q.hi,h.q.hL,h.b0,ez,uv,pp0,h.so,cut1,cut0,h.q.he.2,h.pay.pos,lev]
   ·rcases splitGap53 h.q.hp (by decide) (3) with cut0|cut0
    ·linarith only[ez,h.q.hv.1,cut0,low,lev,kwz]
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with cut1|cut1
     ·linarith only[A,ez,y,cut1,h.q.hL,h.q.he.2,h.pay.pos,kwz,ut,h.q.hi,h.b0,h.q.hc,lev,h.so]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with cut2|cut2
      ·rcases step53 e (0) with cut3|cut3
       ·linarith only[ut,kwz,cut3,h.q.hc,A,cut0,h.q.hv.2,h.q.hL,h.pay.pos,h.bi,lev,h.q.hi,y,kz]
       ·rcases step53 k (0) with cut4|cut4
        ·linarith only[cut3,h.q.hv.1,lev,cut4,ez,cut1,h.b0,h.so,cut0]
        ·linarith only[cut4,ut,h.q.hL,h.q.hi,h.pay.pos,cut1,ez,cut3,y,h.q.hc,h.bi,cut0,A,lev]
      ·rcases step53 k (0) with cut3|cut3
       ·linarith only[lev,cut0,h.pay.pos,h.so,h.b0,A,cut3,h.q.hc,h.q.hL,ut,h.q.he.2,cut1,y,h.q.hv.1]
       ·linarith only[kz,h.bi,ez,A,cut2,h.q.hL,y,ut,h.oddLimit,lev,h.q.hi,cut1,h.q.hc,h.pay.pos,cut3]
   ·linarith only[y,h.pay.pos,h.q.hv.2,pp2,h.q.hL,h.q.he.2,um,A,h.q.hi,low,h.b0,h.so,h.q.hc,lev,pp1]
   ·linarith only[pp1,h.b0,pp2,h.q.he.2,h.so,low,h.q.hc,h.q.hL,y,um,h.q.hv.2,A,h.q.hi,h.pay.pos,lev]
   ·linarith only[h.so,h.pay.pos,h.q.hv.2,h.q.hi,low,A,h.q.hL,y,h.q.he.2,h.b0,pp2,pp1,um,lev,h.q.hc]
   ·linarith only[h.so,pp1,pp3,h.q.hv.2,h.q.hL,low,pp2,A,h.q.hc,h.b0,h.q.he.2,h.q.ha,y,lev,um]
   ·linarith only[h.q.ha,h.q.hc,pp3,A,um,pp1,y,h.q.he.2,h.q.hv.2,h.q.hL,low,h.b0,h.so,pp2,lev]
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
   ·linarith only[h.b0,y,x,h.q.ha,h.pay.pos,hg,h.q.hi,h.q.hv.1,um,h.q.hc,A,t,h.q.he.1,h.so,h.q.hL,lev]
   ·linarith only[x,h.q.hc,hg,um,h.b0,t,h.q.hL,A,y,h.q.hi,h.so,h.q.he.1,h.q.hv.2,h.pay.pos,lev]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·linarith only[h.q.hL,t,s0,y,h.q.hc,h.b0,h.q.hi,h.q.hv.2,A,ie,h.pay.pos,um,h.so,hg,lev]
    ·linarith only[y,A,um,h.q.hL,h.so,h.q.hc,h.b0,h.pay.pos,hg,s0,h.q.hi,a1,h.q.ha,h.q.hv.1,ie,lev]
   ·rcases hf with s0|s0
    ·linarith only[s0,a1,h.so,h.pay.pos,hg,h.q.hi,y,l,h.b0,um,h.q.hc,h.q.hv.2,A,ie,lev]
    ·linarith only[s0,l,A,h.pay.pos,h.q.hc,h.so,h.q.he.1,y,um,hg,h.q.hv.2,h.q.hi,h.q.ha,gr,h.b0,lev]
   ·rcases hf with s0|s0
    ·linarith only[y,h.pay.pos,h.so,h.q.hi,h.q.he.1,s0,um,hg,h.q.hv.2,h.q.hL,h.b0,a1,h.q.hc,A,lev]
    ·linarith only[h.bi,h.q.hL,h.q.ha,h.q.hc,gr,h.so,h.q.he.1,um,y,hw,h.q.hv.2,a1,h.q.hi,h.pay.floor,A,lev]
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
    ·linarith only[h.pay.pos,h.so,lmu,h.q.hi,um,hk,hg,h.q.he.1,s0,A,h.b0,h.q.ha,h.q.hv.1,t,y,h.q.hc,lev]
    ·linarith only[s0,h.b0,hg,h.q.hv.2,h.q.hc,lmu,A,y,h.pay.pos,h.q.hi,um,t,hk,h.so,h.q.he.1,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.so,h.q.hi,h.q.he.1,h.pay.pos,l,A,t,h.q.ha,um,s0,h.q.hv.1,h.b0,h.q.hc,hk,hg,y,lev]
    ·linarith only[t,h.q.hi,h.b0,s0,um,hk,y,A,h.so,h.q.he.1,h.q.hv.2,h.q.hc,l,h.pay.pos,hg,lev]
   ·rcases nu with s0|s0
    ·linarith only[um,h.so,hg,hk,t,y,h.q.he.1,lmu,h.q.hi,h.q.hv.1,h.q.hc,s0,h.q.ha,A,h.b0,h.pay.pos,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 k (5) with cut0|cut0
      ·linarith only[cut0,t,h.q.hv.1,hk,ut,lev,h.q.hc,lmu,y,s0,h.so,h.pay.pos,A,h.b0,ie,hg]
      ·linarith only[h.q.hi,s1,cut0,t,hg,hk,ut,h.pay.pos,y,h.q.he.1,lmu,h.bi,s0,h.q.hc,lev,A]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      rcases splitGap53 h.q.hp (by decide) (7) with cut0|cut0
      ·linarith only[t,s0,s1,cut0,lev,h.q.hv.2,h.q.he.2,hg]
      ·linarith only[l,A,h.pay.pos,h.q.hi,hk,h.b0,h.so,y,lev,s15,cut0,g,s1,s16,h.q.hc]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hr,s0,A,h.q.hi,l,y,ut,h.so,g,h.pay.pos,h.b0,h.q.hK,lev,h.q.hc,h.q.he.1]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[g,h.pay.pos,A,hk,h.q.hc,l,s05,h.q.hi,s0,h.b0,y,h.so,s07,s06,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[y,g,h.q.ha,h.q.hi,ut,ie,lmu,hk,cm,re,A,h.so,h.pay.pos,h.q.hv.1,h.b0,s0,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.so,lmu,hk,s1,s0,h.q.hi,A,cm,h.b0,g,h.pay.pos,h.q.hv.2,h.q.he.1,y,um,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,lev,g]
     ·linarith only[um,s0,h.q.hr,h.so,h.q.hv.2,A,h.q.hi,h.b0,h.q.hK,s1,h.pay.pos,s21,h.q.he.1,y,g,lev]
     ·linarith only[h.so,ie,s2,ut,cm,h.q.hr,h.b0,A,y,s1,re,h.q.hK,h.q.hi,h.pay.pos,s0,lev]
     ·linarith only[cm,h.q.hK,h.b0,h.so,y,s1,h.q.he.1,h.q.hi,s0,ut,s21,h.pay.pos,A,h.q.hr,h.q.hv.2,lev]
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
   ·linarith only[t,hg,h.q.hv.2,h.q.ha,hw,h.q.hv.1,high.eq,h.b0,h.so,lev]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.so,high.eq,t,hw,h.q.ha,h.b0,hg,lev]
   ·linarith only[high.eq,h.b0,h.q.hv.1,um,hw,l,hg,h.so,A,t,ie,h.q.hc,y,h.pay.pos,h.q.ha,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.q.hv.1,h.pay.pos,hg,h.so,h.b0,av,lev,h.q.ha,h.q.hc,pp0,t,h.q.he.1,y,high.eq,h.q.hi,h.q.hL]
    ·rcases splitGap53 h.q.hp (by decide) (14) with cut0|cut0
     ·rcases step53 e (0) with cut1|cut1
      ·linarith only[h.q.hv.1,cut0,h.q.hv.2,h.q.ha,cut1,high.eq,h.so,t,h.b0,lev,hg]
      ·linarith only[cut1,high.eq,ut,h.q.hv.1,la,y,h.q.hL,h.q.hc,h.q.ha,h.b0,hg,t,h.pay.pos,h.q.hi,A,lev]
     ·linarith only[h.so,ut,h.q.he.1,A,y,g,h.q.hL,t,h.pay.pos,h.q.hi,h.q.hc,ie,lev,h.b0,cut0]
    ·linarith only[h.b0,hg,h.q.hv.2,t,hw,high.eq,h.q.he.2,h.q.hv.1,h.so,pp2,lev]
    ·linarith only[h.q.hv.2,pp1,h.q.hv.1,h.q.he.1,t,h.b0,hw,hg,high.eq,h.so,lev]
    ·linarith only[hw,h.q.hv.1,h.q.he.1,h.b0,pp1,hg,high.eq,h.so,h.q.hv.2,lev,t]
   ·linarith only[h.q.he.1,h.q.hc,h.so,h.pay.pos,h.q.ha,t,A,l,hg,um,h.b0,high.eq,y,h.q.hi,h.q.hv.1,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with cut0|cut0
     ·linarith only[h.q.hc,y,h.q.ha,h.q.hL,h.pay.pos,high.eq,h.b0,h.q.hv.1,av,pp0,la,lev,cut0,hg,h.so,t]
     ·linarith only[ie,h.so,y,t,pp0,cut0,h.q.he.1,h.b0,h.q.hL,um,pp1,g,high.eq,h.q.hv.1,h.q.hc,lev]
    ·rcases splitGap53 h.q.hp (by decide) (10) with cut0|cut0
     ·linarith only[h.b0,hg,h.so,lev,high.eq,h.q.hv.2,h.q.ha,cut0,h.q.hv.1,t,h.q.he.2]
     ·rcases step53 e (0) with cut1|cut1
      ·rcases splitGap53 h.q.hp (by decide) (11) with cut2|cut2
       ·linarith only[hg,h.b0,ie,lev,h.q.ha,high.eq,h.so,h.q.hv.1,cut1,cut2,t]
       ·linarith only[h.b0,A,h.q.hc,ie,h.pay.pos,t,h.so,cut2,g,h.q.hL,ut,h.q.he.1,lev,h.q.hi,y]
      ·rcases step53 v (0) with cut2|cut2
       ·linarith only[lev,h.q.hi,h.b0,cut1,h.pay.pos,h.q.hL,g,cut0,y,h.so,h.q.hc,A,t,ut,cut2]
       ·linarith only[h.pay.pos,h.q.hc,h.so,cut2,h.q.hi,t,un,high.eq,A,hg,h.b0,cut1,h.q.hL,y,av,lev]
    ·linarith only[A,y,t,h.so,h.b0,h.q.hc,h.pay.pos,high.eq,h.q.he.2,h.q.hL,um,hg,pp2,h.q.hv.1,h.q.hi,lev]
    ·linarith only[h.q.hc,h.q.hL,hg,h.q.he.1,A,high.eq,um,h.q.hv.2,pp3,h.b0,h.so,y,t,h.q.hv.1,pp1,lev]
    ·linarith only[h.q.hc,um,h.q.hL,y,h.so,h.q.hv.2,pp1,h.b0,high.eq,hg,h.q.he.1,h.q.hv.1,t,A,pp3,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[l,h.q.hv.1,high.w5,pp1,high.w2,h.q.hv.2,t,y,um,pp0,h.bi,h.q.hc,g,high.eq,lev,h.q.he.1]
     ·rcases splitGap53 h.q.hp (by decide) (10) with cut0|cut0
      ·linarith only[y,high.w2,g,pp3,high.eq,t,h.q.hv.2,ut,h.q.hv.1,A,cut0,h.q.hc,h.bi,h.q.he.2,l,lev]
      ·linarith only[y,h.q.hi,ut,h.q.hc,A,t,pp1,pp3,g,l,high.eq,h.q.he.1,cut0,h.bi,lev,s0]
     ·linarith only[pp3,h.q.hc,h.q.hi,y,s0,A,ut,h.bi,pp1,h.q.ha,high.eq,l,g,t,lev,lm]
     ·linarith only[h.bi,l,h.q.ha,h.q.hc,y,A,t,pp3,h.q.he.1,g,lm,um,h.q.hv.2,high.eq,s0,lev]
     ·linarith only[t,y,lm,A,l,h.q.he.1,h.q.hc,s0,high.eq,h.bi,pp3,h.q.ha,h.q.hv.2,g,um,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[t,s0,pp3,g,l,high.w2,A,y,lev,h.bi,high.eq,s01,s06,h.q.hi,h.q.hc,s05]
     ·linarith only[s01,h.q.he.2,high.w2,s0,pp2,h.q.hi]
     ·linarith only[s01,s06,high.w2,s0,pp1,h.q.hv.2]
     ·linarith only[s06,s0,h.q.hv.2,s01,high.w2,pp1]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[ut,h.q.hc,t,high.w5,g,h.q.hv.2,y,h.q.hv.1,high.eq,h.bi,h.q.he.1,high.w2,A,h.q.hL,h.pay.floor,lev]
    ·linarith only[h.q.hL,h.q.hc,A,high.w2,h.bi,h.q.hv.1,y,h.q.he.1,um,high.eq,ge8,g,h.pay.floor,lev,h.so,h.q.hv.2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.hL,h.q.ha,h.q.he.1,high.w2,A,g,h.q.hi,y,cg,h.pay.pos,h.q.hv.1,um,h.b0,high.eq,h.so,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.so,h.q.ha,um,high.eq,h.q.he.1,h.pay.pos,g,y,h.q.hv.1,A,h.q.hi,h.b0,h.q.hL,cm,lev,high.w2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.so,h.q.hi,h.q.ha,h.b0,um,y,h.q.hv.1,high.eq,cg,h.q.he.1,A,h.pay.pos,g,high.w2,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
