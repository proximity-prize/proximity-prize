import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitF32w000x:Rules53 .f 32 ⟨768041104082,650392994665,-608611887966,173722745219,345973904491,-218041461824,-67345467254,0,104075962265,577025969572,9926167322,287187606212,-249216500304,0,18939140852,0,5781997904⟩:=by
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
   linarith only[h.q.hr,h.bi,h.q.hK,h.so,h.q.hi,h.q.hc,h.pay.pos,l,y,ezr,A,re,un]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[pp0,h.q.he.1,h.q.hc,pp1,h.q.hL,h.q.hr,h.q.ha,lev,erz,h.q.hv.1,h.bi,um,t,y,h.q.hv.2]
   ·linarith only[rb,A,h.q.hL,pp1,h.q.hv.2,h.q.hi,um,re,h.q.he.2,h.bi,y,t,h.limit,h.q.hc,lev]
   ·linarith only[um,pp3,h.q.hr,h.q.hL,t,h.q.he.1,A,h.q.hi,h.bi,erz,h.q.hv.1,h.q.hc,h.limit,lev,y]
   ·linarith only[t,erz,h.q.hr,h.limit,h.q.he.1,h.bi,pp3,A,h.q.hc,h.q.hi,y,ezr,h.q.hL,h.q.hv.2,lev]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,y,h.q.he.1,ut,h.q.ha,h.q.hL,t,az,erz,h.q.hc,pp3,A,lev]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with cut0|cut0
    ·linarith only[pp3,h.q.he.1,y,t,A,un,ezr,h.q.hL,h.q.hi,ay,rb,h.q.hc,cut0,h.limit,h.bi,lev]
    ·rcases step53 k (8) with cut1|cut1
     ·linarith only[h.limit,h.q.he.1,h.q.hc,h.bi,t,h.q.hL,lev,y,erz,h.q.hv.2,cut1,ezr,h.oddLimit,cut0,A,pp3]
     ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with cut2|cut2
      ·rcases splitGap53 h.q.hp (by decide) (0) with cut3|cut3
       ·linarith only[h.q.hL,pp3,ut,t,h.bi,cut0,lev,A,rb,y,h.oddLimit,h.limit,h.q.hi,h.q.hc,cut3,ez]
       ·linarith only[h.q.hc,A,erz,h.q.hL,cut1,h.q.he.1,pp3,h.bi,y,h.q.hi,h.pay.floor,ut,t,lev,cut3]
      ·linarith only[y,cut2,h.q.hc,ezr,h.limit,h.q.hL,pp3,h.pay.pos,h.bi,cut0,h.q.he.2,h.oddLimit,A,h.q.hi,h.q.hv.2,lev]
   ·linarith only[ezr,h.bi,h.q.hL,h.q.hc,h.q.he.1,t,h.q.hi,pp3,h.limit,y,un,h.q.hv.2,lev,erz,A]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[kwz,uv,low,pp0,h.q.hL,h.pay.pos,h.q.he.2,h.q.hv.2,y,h.bi,h.q.hi,h.so,h.q.hc,lev]
   ·rcases splitGap53 h.q.hp (by decide) (3) with cut0|cut0
    ·linarith only[lev,ez,kwz,low,h.q.hv.1,cut0]
    ·linarith only[ut,h.q.hc,A,y,kz,cut0,h.q.hi,h.q.hL,h.bi,h.pay.pos,ez,h.so,kwz,lev]
   ·linarith only[pp2,A,h.pay.pos,h.bi,h.q.hc,pp1,y,h.so,h.q.hL,h.q.hi,um,low,h.q.he.2,h.q.hv.2,lev]
   ·linarith only[low,h.bi,h.so,um,h.pay.pos,pp2,pp1,h.q.hi,h.q.hL,A,y,h.q.hc,h.q.hv.2,lev,h.q.he.2]
   ·linarith only[low,y,h.q.hc,A,h.q.hL,pp1,h.q.hi,h.q.hv.2,pp2,um,h.q.he.2,h.so,h.bi,h.pay.pos,lev]
   ·linarith only[pp1,pp3,um,h.q.ha,h.q.hc,y,low,h.so,h.q.hL,h.q.he.2,pp2,h.q.hi,h.b0,A,lev]
   ·linarith only[pp3,y,h.q.hL,um,h.q.hc,h.b0,h.q.he.2,low,h.so,pp2,pp1,h.q.hi,h.q.ha,A,lev]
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
   ·linarith only[h.b0,y,h.q.hL,x,h.q.he.1,hg,t,h.pay.pos,h.q.ha,h.q.hc,um,A,h.q.hv.1,h.so,h.q.hi,lev]
   ·linarith only[h.q.hL,y,h.q.hi,hg,x,h.q.hc,h.q.he.1,t,h.q.hv.2,h.bi,um,A,h.so,h.pay.pos,lev]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·linarith only[h.b0,s0,h.pay.pos,h.q.hv.1,h.so,um,h.q.hc,t,y,h.bi,A,ie,h.q.hL,hg,lev]
    ·linarith only[s0,a1,h.q.hL,hg,h.q.hc,um,A,h.pay.pos,h.q.hi,h.q.ha,h.b0,ie,h.so,y,h.q.hv.1,lev]
   ·rcases hf with s0|s0
    ·linarith only[a1,h.so,A,hg,h.q.hv.1,ie,h.bi,h.pay.pos,s0,y,h.b0,l,um,h.q.hc,lev]
    ·linarith only[l,s0,h.so,h.q.ha,h.q.hc,h.bi,h.q.he.1,A,gr,y,h.q.hv.2,h.q.hi,hg,um,h.pay.pos,lev]
   ·rcases hf with s0|s0
    ·linarith only[h.q.hc,h.q.hi,hg,a1,um,h.so,h.q.hv.2,y,h.q.hL,h.bi,s0,A,h.q.he.1,h.pay.pos,lev]
    ·linarith only[h.q.hL,gr,hw,h.q.hc,a1,h.q.he.1,h.bi,A,um,h.so,y,h.q.hv.2,h.q.hi,h.pay.floor,h.q.ha,lev]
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
    ·linarith only[h.pay.pos,lmu,um,h.so,hg,t,A,hk,h.q.hc,h.q.he.1,h.b0,y,h.q.hi,s0,h.q.ha,h.q.hv.1,lev]
    ·linarith only[h.pay.pos,h.q.hv.2,y,hg,lmu,h.so,h.bi,h.q.he.1,t,s0,um,A,h.q.hi,hk,h.q.hc,lev]
   ·rcases nu with s0|s0
    ·linarith only[t,h.q.hi,hk,s0,h.q.he.1,h.pay.pos,h.so,h.q.hc,hg,h.q.hv.1,y,A,l,um,h.b0,h.q.ha,lev]
    ·linarith only[h.q.hc,s0,y,h.pay.pos,h.so,h.q.hi,t,hk,hg,h.q.he.1,l,h.bi,um,A,h.q.hv.2,lev]
   ·rcases nu with s0|s0
    ·linarith only[um,h.q.hc,h.b0,h.pay.pos,h.q.ha,h.q.hv.1,y,t,h.q.hi,h.so,hk,lmu,h.q.he.1,s0,A,hg,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[s1,hk,hg,lmu,A,h.q.he.1,y,h.bi,s0,h.so,h.q.hc,ut,t,h.pay.pos,h.q.hi,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[h.q.hc,A,s0,s16,t,h.q.hi,s15,hk,h.pay.pos,h.so,hg,lmu,h.bi,y,s1,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hc,s0,h.so,l,h.q.hK,h.q.he.1,ut,h.q.hr,h.bi,A,y,h.q.hi,g,h.pay.pos,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.q.hi,y,h.pay.pos,h.so,l,g,s05,hk,s0,A,h.bi,s07,h.q.hc,s06,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.ha,y,ie,s0,lmu,h.so,g,h.pay.pos,re,h.b0,cm,ut,h.q.hv.1,hk,h.q.hi,A,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.q.he.1,h.so,y,um,s0,A,h.pay.pos,h.bi,hk,h.q.hv.2,s1,cm,g,h.q.hi,lmu,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[s21,um,h.q.hr,g,h.pay.pos,h.q.hi,s0,s1,y,A,h.bi,h.q.he.1,h.q.hK,h.so,h.q.hv.2,lev]
     ·linarith only[h.so,h.q.hr,s2,h.q.he.1,ie,s1,s0,h.pay.pos,h.q.hK,cm,ut,h.q.hi,y,h.bi,A,lev]
     ·linarith only[h.q.hi,ut,h.q.hr,h.q.hK,cm,h.q.he.1,A,h.so,h.bi,y,s1,s0,s21,h.q.hv.2,h.pay.pos,lev]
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
   ·linarith only[h.q.hv.2,high.eq,t,h.q.ha,h.q.hv.1,hg,h.so,hw,h.b0,lev]
   ·linarith only[h.so,h.b0,hg,h.q.ha,h.q.hv.2,high.eq,hw,h.q.hv.1,t,lev]
   ·linarith only[h.pay.pos,y,h.b0,hg,um,t,h.q.hc,high.eq,h.q.ha,h.so,ie,A,hw,h.q.hv.1,l,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.q.ha,h.so,hg,h.q.hi,h.pay.pos,h.q.hv.1,h.q.hc,av,high.eq,h.b0,pp0,h.q.hL,h.q.he.1,y,lev,t]
    ·rcases splitGap53 h.q.hp (by decide) (14) with cut0|cut0
     ·linarith only[h.q.hL,high.eq,h.q.hv.1,hg,la,t,h.so,h.q.ha,lev,h.pay.pos,ut,cut0,h.q.hc,A,h.b0,y]
     ·linarith only[h.q.hL,g,ie,t,A,ut,h.q.hi,cut0,h.so,h.q.he.1,h.q.hc,y,h.pay.pos,h.bi,lev]
    ·linarith only[h.b0,h.q.hv.2,pp2,h.q.hv.1,h.q.he.2,high.eq,h.so,hw,t,hg,lev]
    ·linarith only[h.q.hv.1,h.q.he.1,h.q.hv.2,h.so,h.b0,pp1,hw,t,hg,lev,high.eq]
    ·linarith only[t,h.q.hv.1,hg,h.q.hv.2,h.q.he.1,high.eq,h.b0,hw,h.so,pp1,lev]
   ·linarith only[h.q.ha,h.q.hc,high.eq,y,h.so,t,l,h.pay.pos,hg,h.q.hv.1,h.q.hi,A,um,h.b0,h.q.he.1,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[y,h.pay.pos,t,h.b0,hg,lev,h.q.hv.1,high.eq,pp0,h.q.ha,h.so,av,h.q.he.1,h.q.hL,h.q.hi,h.q.hc]
    ·rcases splitGap53 h.q.hp (by decide) (10) with cut0|cut0
     ·linarith only[h.q.ha,h.b0,h.q.hv.1,t,h.q.hv.2,lev,h.q.he.2,h.so,hg,high.eq,cut0]
     ·rcases step53 e (0) with cut1|cut1
      ·rcases splitGap53 h.q.hp (by decide) (11) with cut2|cut2
       ·linarith only[high.eq,t,hg,h.so,lev,cut2,h.q.ha,h.q.hv.1,cut1,h.b0,ie]
       ·linarith only[g,h.so,t,A,cut2,h.pay.pos,y,h.q.hL,h.bi,ie,h.q.hi,ut,h.q.he.1,lev,h.q.hc]
      ·rcases step53 i (0) with cut2|cut2
       ·rcases step53 v (0) with cut3|cut3
        ·linarith only[lev,g,h.bi,A,h.q.hi,t,ut,cut1,h.q.hL,h.q.hc,h.pay.pos,cut0,h.so,y,cut3]
        ·linarith only[A,av,h.q.hc,h.so,h.pay.pos,cut3,cut1,h.q.hL,y,t,high.eq,h.b0,un,lev,h.q.hi,hg]
       ·linarith only[g,A,cut0,h.pay.pos,h.q.hc,t,um,h.bi,cut1,y,h.q.hv.2,h.q.hL,h.so,cut2,lev]
    ·linarith only[hg,h.b0,pp2,h.q.hc,h.so,h.q.hL,h.q.he.2,h.q.hi,t,um,A,h.q.hv.1,h.pay.pos,lev,y,high.eq]
    ·linarith only[h.q.hc,h.q.hv.1,h.so,pp3,um,hg,A,h.q.hv.2,high.eq,h.q.he.1,h.b0,t,h.q.hL,pp1,y,lev]
    ·linarith only[high.eq,um,h.q.he.1,pp1,hg,h.b0,h.q.hL,h.so,h.q.hv.2,h.q.hc,h.q.hv.1,pp3,t,y,lev,A]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[high.eq,pp1,lev,t,um,y,high.w2,h.q.hc,g,h.q.hv.2,high.w5,pp0,l,h.bi,h.q.hv.1,h.q.he.1]
     ·rcases splitGap53 h.q.hp (by decide) (10) with cut0|cut0
      ·linarith only[high.w2,y,g,high.eq,pp3,l,h.q.hc,h.bi,h.q.hv.1,lev,t,A,cut0,h.q.ha,h.q.he.2,ut]
      ·linarith only[h.bi,pp3,h.q.hc,g,s0,l,y,h.q.hi,ut,cut0,h.q.he.1,t,lev,pp1,high.eq,A]
     ·linarith only[ut,A,y,h.q.hi,g,h.bi,l,s0,pp1,h.q.hc,h.q.ha,lm,high.eq,t,pp3,lev]
     ·linarith only[l,g,y,h.q.he.1,h.q.hv.2,t,h.bi,pp3,h.q.hc,s0,A,um,h.q.ha,lm,high.eq,lev]
     ·linarith only[t,h.q.hc,h.q.hv.2,pp3,lm,high.eq,s0,A,l,h.q.he.1,h.q.ha,y,g,um,h.bi,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[h.bi,high.w2,s0,A,s01,g,h.q.hc,s06,y,high.eq,l,t,h.q.hi,s05,h.pay.floor,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.so,g,h.bi,h.q.hv.1,h.q.hL,h.q.hi,t,h.pay.floor,high.w2,um,h.q.he.1,h.q.hc,A,y7,lev,high.eq]
    ·linarith only[h.q.hi,g,h.so,A,h.pay.floor,ge8,h.q.hv.1,y,h.bi,high.eq,h.q.hL,h.q.hc,um,h.q.he.1,high.w2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[y,h.so,h.pay.pos,high.eq,h.q.hL,high.w2,h.q.hv.1,h.bi,um,h.q.hi,cg,g,A,h.q.he.1,h.q.ha,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[high.eq,um,y,h.q.hv.1,h.so,h.q.he.1,h.pay.pos,cm,h.q.hi,h.q.hL,high.w2,A,h.bi,h.q.ha,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.w2,high.eq,h.q.hL,h.q.ha,h.q.he.1,y,cg,g,h.pay.pos,h.bi,h.so,um,h.q.hv.1,h.q.hi,A,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
