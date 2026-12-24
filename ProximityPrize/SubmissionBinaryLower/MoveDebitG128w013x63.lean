import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG128w013x:Rules53 .g 128 ⟨773038463869,745656069349,-714588366842,177595855609,412870609081,-590466463588,-129098046465,0,36278125230,714588366863,10742750248,133761585088,-218514481304,0,20908416307,12685760532,10758170521⟩:=by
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
   linarith only[h.bi,A,h.q.hr,h.q.hi,h.q.hc,x,y,h.pay.pos,l,t,ezr,erz,ue,re]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.he.1,lev,um,t,h.q.ha,h.so,pp1,h.q.hX,h.q.hr,erz,h.q.hL,h.bi,y,h.pay.pos,h.q.hc,h.q.hv.1]
   ·linarith only[h.limit,pp1,y,A,h.q.he.2,um,h.q.hv.2,h.q.hX,rb,re,h.bi,h.q.hi,h.q.hc,lev,t,h.q.hL]
   ·linarith only[h.q.hv.1,pp3,h.q.hr,t,h.q.hL,h.bi,h.q.he.1,erz,um,h.q.hX,h.q.hc,h.limit,y,h.q.hi,A,lev]
   ·linarith only[h.q.hL,h.limit,h.bi,A,h.q.hr,t,h.q.hi,h.q.he.2,h.q.hc,h.q.hv.2,y,ezr,pp3,h.q.hX,erz,lev]
   ·linarith only[pp3,h.q.hL,y,h.bi,az,t,ut,h.q.hv.2,h.q.hc,A,h.q.hv.1,h.q.hX,erz,ez,av,lev]
   ·rcases step53 k (36) with cut0|cut0
    ·linarith only[h.q.hi,re,lev,h.q.hL,A,cut0,ez,pp3,h.limit,y,t,un,ezr,h.q.hX,h.q.hc,h.bi]
    ·linarith only[y,ut,h.q.hv.2,cut0,h.q.hc,rb,re,pp0,t,h.q.hL,h.bi,h.q.hi,h.q.hX,ez,lev]
   ·linarith only[h.q.hc,ezr,h.limit,h.bi,h.q.he.2,h.q.hX,erz,t,h.q.hv.2,h.q.hi,A,pp3,re,y,h.q.hL,lev]
  ·linarith only[rb,A,h.q.hr,h.bi,h.q.he.2,h.q.hc,h.q.hv.2,h.q.hX,um,t,h.q.hv.1,h.q.hL,y,erz,lev]
  ·linarith only[h.q.hr,um,h.q.he.2,rb,A,h.bi,h.q.hv.2,h.q.hc,erz,h.q.hX,y,h.q.hv.1,h.q.hL,t,lev]
  ·linarith only[h.q.hL,t,h.q.hc,um,h.b0,h.q.hv.2,h.q.he.2,A,h.so,h.q.hX,y,h.pay.pos,kwz,h.q.hi,lev]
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
   ·linarith only[hg,h.bi,h.q.hi,h.q.hL,A,s0,h.so,h.pay.pos,um,h.q.hc,h.q.hv.2,h.q.hX,h.q.he.1,h.q.hK,y,lev]
   ·linarith only[h.q.hi,y,h.q.hX,ie,h.so,A,h.pay.pos,h.q.hL,hg,h.q.hv.1,t,s0,h.q.ha,um,lev,h.q.hc,h.b0]
  ·rcases hf with s0|s0
   ·linarith only[h.so,h.pay.pos,h.q.he.1,h.q.hL,t,h.q.hv.2,um,h.b0,A,hg,h.q.hi,h.q.hX,s0,y,h.q.hc,lev]
   ·linarith only[s0,h.q.ha,y,h.q.hi,h.q.hL,um,h.q.hc,h.so,A,t,h.q.hv.1,h.q.hX,hg,h.b0,ie,h.pay.pos,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,h.b0,h.so,t,h.q.hX,hg,s0,h.pay.pos,h.q.he.1,h.q.hc,y,h.q.hv.2,um,h.q.hL,A,lev]
   ·linarith only[h.so,A,h.q.ha,y,s0,h.q.hc,h.q.he.1,hg,h.q.hv.2,h.b0,gr,h.q.hL,h.q.hX,h.pay.pos,h.q.hi,um,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.pay.floor,y,h.bi,h.q.hX,h.q.he.1,t,s0,h.q.hi,hw,h.q.hv.2,um,A,hg,h.q.hc,h.q.ha,h.q.hL,lev]
   ·linarith only[h.q.hi,hw,h.q.hv.2,h.bi,h.q.ha,t,y,h.q.he.1,um,h.q.hc,h.pay.floor,A,h.q.hX,gr,h.q.hL,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.ha,hw,h.pay.floor,s0,A,h.q.hi,hg,h.q.he.1,h.q.hc,t,h.bi,y,um,h.q.hX,h.q.hL,h.q.hv.2,lev]
   ·linarith only[h.q.he.1,h.q.hc,h.pay.floor,y,h.q.hX,gr,um,h.q.hi,h.bi,t,h.q.hv.2,hw,h.q.ha,h.q.hL,hg,A,lev]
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
    ·linarith only[A,xmu,h.pay.pos,h.q.hc,t,h.so,um,h.q.hi,s0,hk,y,h.q.ha,hg,h.b0,lmu,h.q.hv.1,h.q.he.1,lev]
    ·linarith only[A,y,h.q.hc,um,h.q.he.1,h.so,h.pay.pos,hg,h.q.hi,h.b0,s0,xmu,hk,t,h.q.hv.2,lmu,lev]
   ·rcases nu with s0|s0
    ·linarith only[l,h.q.hc,um,h.q.hv.1,y,hg,h.b0,A,s0,h.q.he.1,t,xmu,h.q.hi,h.so,hk,h.q.ha,h.pay.pos,lev]
    ·linarith only[A,l,um,s0,hk,h.q.hv.2,h.so,h.b0,hg,h.pay.pos,h.q.hi,xmu,t,h.q.he.1,h.q.hc,y,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hi,xmu,hg,h.q.ha,A,h.q.hc,h.q.he.1,s0,h.q.hv.1,t,h.b0,h.so,h.pay.pos,hk,um,lmu,y,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hi,lmu,h.b0,h.q.he.1,h.pay.pos,h.so,t,s0,hg,s1,A,xmu,y,um,hk,h.q.hc,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[h.b0,s16,hg,s15,s0,h.q.hi,h.q.hc,h.pay.pos,lmu,s1,y,xmu,t,h.so,A,hk,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hi,hk,h.pay.pos,y,l,g,uk,x,h.q.he.1,h.q.hc,h.so,ut,s0,h.b0,h.q.hr,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s06,h.q.hi,g,s05,h.pay.pos,hk,y,h.q.hc,l,A,x,s0,h.so,s07,h.b0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lmu,ie,y,cm,s0,hk,h.q.hi,hL,h.b0,h.q.hv.1,av,h.so,g,xmu,h.pay.pos,h.q.ha,ut,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.q.hv.2,h.b0,hk,h.pay.pos,y,h.q.he.1,h.q.hi,s1,A,g,xmu,um,s0,h.so,lmu,cm,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[s0,h.q.he.1,h.q.hv.2,h.so,h.pay.pos,um,h.b0,hk,h.q.hi,y,A,s1,xmu,h.q.hr,g,s21,lev]
     ·linarith only[h.b0,s1,h.q.he.1,xmu,h.q.hv.2,h.pay.pos,s2,cm,h.q.hr,y,h.q.hi,A,s0,um,h.so,hk,lev]
     ·linarith only[hk,h.q.hi,A,s21,s0,h.b0,xmu,h.q.hv.2,y,h.q.he.1,h.pay.pos,h.q.hr,s2,s1,h.so,um,lev]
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
   ·linarith only[hw,h.so,h.q.hv.1,h.b0,t,high.eq,h.q.ha,h.q.hv.2,hg,lev]
   ·linarith only[h.q.ha,hw,t,h.b0,h.q.hv.1,high.eq,h.q.hv.2,hg,h.so,lev]
   ·linarith only[l,high.eq,um,h.q.hc,t,y,hg,h.q.hv.1,h.q.ha,h.pay.pos,ie,h.so,A,h.b0,hw,h.q.hX,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.so,pp0,lev,h.q.hX,y,h.pay.pos,high.eq,av,t,h.q.hi,hg,h.q.hv.1,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.q.hc]
    ·rcases splitGap53 h.q.hp (by decide) (57) with cut0|cut0
     ·linarith only[h.pay.pos,la,h.q.hv.1,h.so,high.eq,lev,h.q.ha,h.q.hc,cut0,hg,ut,h.q.hL,pp0,h.q.hX,h.b0,t,y]
     ·linarith only[ut,pp0,y,t,cut0,h.q.hX,h.so,h.b0,h.pay.pos,g,ie,h.q.hL,h.q.hc,h.q.hi,lev,h.q.he.1]
    ·linarith only[h.b0,h.q.hv.2,h.q.he.2,h.q.hv.1,pp2,h.so,high.eq,t,hw,hg,lev]
    ·linarith only[h.so,h.q.he.1,h.q.hv.2,pp1,t,hw,h.b0,high.eq,hg,h.q.hv.1,lev]
    ·linarith only[h.q.hv.2,h.q.he.1,hg,h.q.hv.1,high.eq,pp1,hw,t,lev,h.so,h.b0]
   ·linarith only[hg,h.q.hX,A,h.q.hi,h.q.he.1,y,h.q.ha,l,h.b0,um,t,h.q.hc,h.so,h.q.hv.1,h.pay.pos,high.eq,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with cut0|cut0
     ·linarith only[pp0,hg,h.q.hL,h.so,h.b0,h.pay.pos,lev,high.eq,y,h.q.hv.1,cut0,x,h.q.hc,h.q.ha,h.q.he.2,av,t]
     ·linarith only[av,cut0,h.pay.pos,h.q.hL,high.eq,pp0,h.b0,x,g,y,h.q.he.1,h.q.hc,ie,h.so,lev,t,h.q.hi]
    ·rcases splitGap53 h.q.hp (by decide) (44) with cut0|cut0
     ·linarith only[high.eq,h.q.hc,pp0,h.pay.pos,h.q.ha,h.so,hg,y,h.b0,h.q.hL,t,ut,h.q.hv.1,cut0,x,lev,h.q.he.2]
     ·rcases step53 e (0) with cut1|cut1
      ·rcases step53 k (83) with cut2|cut2
       ·linarith only[lev,ie,cut1,cut2,h.q.hv.1,h.so,t,h.b0,cut0]
       ·linarith only[t,ie,ut,h.bi,h.q.hc,cut1,y,h.pay.pos,cut2,h.q.hi,x,cut0,lev,pp0,h.q.hL,g]
      ·linarith only[h.q.hL,h.q.hi,g,h.q.hv.2,cut1,h.so,pp0,y,cut0,h.pay.pos,h.b0,x,t,ut,h.q.hc,lev]
    ·linarith only[x,um,y,t,A,high.eq,h.q.hL,h.q.hv.1,h.pay.floor,h.q.he.2,h.q.hi,pp2,h.b0,hg,h.q.hc,h.so,lev]
    ·linarith only[h.so,h.q.hv.2,A,h.q.he.1,pp1,h.q.hc,h.q.hL,h.b0,um,x,t,high.eq,y,hg,lev,pp3,h.q.hv.1]
    ·linarith only[h.q.hL,h.q.hv.1,pp3,high.eq,h.q.he.1,y,h.q.hc,t,hg,x,h.q.hv.2,A,pp1,um,h.so,h.b0,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hX,y,h.q.hc,h.q.hi,g,h.q.hv.1,l,h.q.he.1,h.bi,high.eq,pp1,lev,high.w2,t,high.w5,h.pay.pos,um]
     ·rcases splitGap53 h.q.hp (by decide) (42) with cut0|cut0
      ·linarith only[pp3,h.bi,lev,high.eq,pp0,g,h.q.he.2,t,y,h.q.ha,high.w2,ut,h.q.hc,l,h.q.hv.1,cut0,h.q.hX]
      ·linarith only[h.q.he.1,high.eq,s0,y,g,h.bi,h.q.hi,pp1,h.q.hc,h.q.hX,pp3,ut,cut0,pp0,lev,t,l]
     ·rcases splitGap53 h.q.hp (by decide) (42) with cut0|cut0
      ·linarith only[pp1,cut0,high.eq,lev,hg,h.q.hv.1,h.q.ha,high.w2,h.q.he.2]
      ·linarith only[lm,g,pp0,y,h.bi,h.q.hc,high.eq,t,ut,pp3,cut0,l,h.q.hi,h.q.hX,lev,pp1,s0]
     ·linarith only[g,h.q.ha,lm,h.q.he.1,A,l,y,h.q.hX,high.eq,h.bi,h.q.hv.2,h.q.hc,um,pp3,s0,t,lev]
     ·linarith only[h.q.he.1,h.q.hc,high.eq,t,A,um,y,l,h.q.hX,h.q.ha,pp3,h.q.hv.2,lm,s0,h.bi,g,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[h.q.hX,A,s01,g,pp3,s05,s0,s06,high.eq,h.bi,y,lev,h.q.hc,high.w2,t,l,h.q.hi]
     ·linarith only[pp2,s01,high.w2,h.q.he.2,h.q.hi,s0]
     ·linarith only[s06,pp1,s0,h.q.hv.2,high.w2,s01]
     ·linarith only[s01,pp1,h.q.hv.2,high.w2,s0,s06]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hv.1,h.bi,h.pay.pos,lev,high.w5,high.w2,um,h.q.hX,h.q.hi,high.eq,h.q.hc,t,h.q.he.1,pp1,h.q.hL,y7,g]
     ·linarith only[pp3,g,h.q.he.1,t,ut,high.w5,y7,high.eq,h.q.hX,h.q.hL,h.bi,h.q.hi,high.w2,h.q.hc,h.q.hv.1,lev,pp0]
     ·linarith only[h.q.hL,h.q.ha,h.q.hv.2,high.eq,h.q.hi,y7,um,t,h.q.he.1,pp3,A,g,h.q.hc,h.q.hX,h.bi,lm,lev]
     ·linarith only[t,pp1,high.eq,h.q.he.1,y,lm,h.q.hv.2,h.q.hL,A,g,h.q.hc,h.q.hv.1,h.bi,pp3,h.q.hX,um,lev]
     ·linarith only[h.bi,g,lm,h.q.hX,h.q.hv.2,t,y,A,um,pp3,pp1,h.q.he.1,h.q.hv.1,h.q.hc,h.q.hL,high.eq,lev]
    ·linarith only[lm,high.eq,high.w2,h.q.hL,y,ge8,h.q.he.2,h.q.hX,av,h.q.hi,ie,h.q.hc,A,h.pay.floor,g,lev,h.bi]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.hi,g,high.w2,h.q.hX,h.so,high.eq,av,h.q.he.1,h.q.hv.1,h.pay.pos,y,h.b0,ut,cg,h.q.ha,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[y,h.pay.pos,h.b0,h.q.he.1,h.q.hi,h.q.hX,um,h.q.ha,high.w2,high.eq,A,cm,h.q.hv.1,h.q.hL,h.so,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[um,h.q.hv.1,h.q.hL,h.so,high.eq,h.q.hi,y,h.pay.pos,g,A,h.q.he.1,h.q.ha,h.b0,h.q.hX,high.w2,cg,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
