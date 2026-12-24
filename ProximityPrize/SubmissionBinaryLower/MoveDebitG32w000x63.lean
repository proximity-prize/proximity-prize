import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG32w000x:Rules53 .g 32 ⟨112061577725,73472173762,-102069927175,31834143609,38925252138,-27136392192,-19200821109,0,2815364341,7411961145,0,3905559556,-20985102370,0,2066112539,358199764,1294005904⟩:=by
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
   linarith only[y,l,h.bi,x,erz,ezr,A,re,un,h.q.hr,h.q.hi,h.so,h.q.hc]
  ·linarith only[ut,h.q.he.1,ur,h.q.hc,h.q.hr,h.q.hL,h.bi,erz,h.q.hX,t,y,h.q.hi,h.q.hv.1,lev]
  ·linarith only[erz,h.bi,h.q.hv.1,h.q.hc,h.q.hi,y,h.q.hX,h.q.hr,t,um,h.q.he.1,A,lev,h.q.hL]
  ·linarith only[erz,h.q.he.1,um,h.bi,h.q.hc,h.q.hv.1,h.q.hi,h.q.hX,y,h.q.hL,t,A,h.q.hr,lev]
  ·linarith only[um,y,h.q.hc,h.q.hL,h.so,t,h.bi,h.q.hX,kwz,h.q.hv.2,h.q.he.2,h.q.hi,A,lev]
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
   ·linarith only[h.so,s0,h.q.hi,h.q.hL,h.q.hv.2,h.bi,h.q.hc,um,h.q.hX,h.q.hK,A,h.q.he.2,hg,y,lev]
   ·linarith only[t,h.bi,y,hg,h.q.ha,s0,A,um,h.q.he.2,h.q.hc,h.q.hX,h.q.hv.2,h.so,h.q.hL,h.b0,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,um,s0,h.q.hc,h.q.hv.2,t,h.q.he.2,h.so,y,hg,A,h.bi,h.q.hX,h.q.hL,lev]
   ·rcases splitGap53 h.q.hp (by decide) (17) with cut0|cut0
    ·linarith only[cut0,ut,h.q.hc,t,hg,h.q.hX,s0,av,h.q.he.2,h.bi,y,h.so,lev,h.q.hv.1,h.q.hL,h.q.ha]
    ·linarith only[h.q.hc,h.so,h.q.hX,um,h.q.hv.2,h.q.he.2,h.q.ha,h.q.hL,s0,h.q.hi,t,y,lev,h.bi,cut0,ut]
  ·rcases hf with s0|s0
   ·linarith only[A,hg,t,h.q.hX,y,h.bi,s0,h.q.he.2,um,h.so,h.q.hL,h.q.hv.2,h.q.hi,h.q.hc,lev]
   ·linarith only[h.q.hX,h.q.hc,un,av,h.so,h.q.he.2,A,h.q.hi,h.q.hL,s0,t,y,her,h.bi,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.he.2,h.bi,h.q.hv.2,h.q.hL,hg,s0,h.q.hi,A,um,y,h.q.hc,h.q.hX,t,hw,lev]
   ·linarith only[A,h.q.hL,t,um,h.q.hv.2,h.q.he.2,h.q.hX,h.q.hc,y,h.bi,gr,h.q.hi,hw,h.so,lev]
  ·rcases hf with s0|s0
   ·linarith only[hw,h.q.hv.2,t,h.q.hc,um,h.q.hL,hg,h.bi,A,h.q.hX,h.q.hi,h.q.he.2,y,s0,lev]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hL,h.so,h.q.hX,A,gr,hw,um,t,h.q.hv.2,h.q.hi,h.bi,lev,y]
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
    ·linarith only[h.q.ha,y,h.q.hi,h.bi,h.so,A,um,hg,s0,lmu,hk,h.q.hc,xmu,h.q.hv.2,t,h.q.he.2,lev]
    ·linarith only[xmu,h.q.hc,hk,lmu,um,h.q.hi,h.bi,h.q.hv.2,hg,A,h.q.he.2,h.so,y,t,s0,lev]
   ·rcases nu with s0|s0
    ·linarith only[A,h.q.hi,hk,h.q.hv.2,hg,h.bi,s0,xmu,l,h.so,h.q.he.2,h.q.ha,um,h.q.hc,t,y,lev]
    ·linarith only[s0,h.so,y,t,hk,A,h.q.he.2,h.q.hv.2,h.bi,l,xmu,um,h.q.hc,hg,h.q.hi,lev]
   ·rcases nu with s0|s0
    ·linarith only[A,y,t,hk,h.q.hc,h.bi,s0,h.q.hi,h.so,h.q.he.2,um,h.q.ha,lmu,xmu,h.q.hv.2,hg,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hi,s0,lmu,h.bi,h.q.he.2,hg,t,hk,xmu,h.q.hc,um,A,y,s1,h.so,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[s0,h.q.hi,y,h.bi,s15,h.so,xmu,t,h.q.he.2,h.q.hc,hk,hg,lmu,s1,A,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[y,re,h.bi,h.q.hi,g,l,h.q.hc,uk,s0,x,hk,h.so,ut,h.q.hr,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[A,g,l,s07,h.bi,h.so,s05,s0,y,hk,x,h.q.hi,h.q.hc,lev,h.q.he.2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.bi,h.so,h.q.he.2,lmu,av,xmu,s0,hL,h.q.hv.2,cm,h.q.hi,h.q.ha,ut,hk,y,lev,g]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lmu,um,h.q.hv.2,h.q.he.2,cm,h.so,xmu,h.q.hi,s0,s1,h.bi,hk,A,y,g,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[h.q.hi,h.so,um,xmu,A,y,s0,h.bi,s1,g,hk,re,h.q.hr,s21,h.q.hv.2,lev]
     ·linarith only[h.q.hr,h.bi,xmu,s2,h.so,A,h.q.hv.2,hk,h.q.hi,s1,re,s0,y,cm,um,lev]
     ·linarith only[s2,xmu,h.q.hi,h.q.hr,A,h.q.hv.2,um,y,s21,s0,h.bi,h.so,re,hk,s1,lev]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,high.eq,h.so,hw,hg,h.b0,t,h.q.ha,lev]
   ·linarith only[h.b0,h.q.hv.1,h.q.hv.2,high.eq,hw,h.q.ha,t,h.so,hg,lev]
   ·linarith only[h.q.hX,h.q.hc,h.q.ha,hg,um,h.bi,l,hw,high.eq,h.so,y,h.q.he.2,A,t,h.q.hv.1,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.b0,h.q.hc,h.q.hX,y,h.q.hv.1,high.eq,h.q.hL,pp0,h.q.he.2,h.so,t,hg,av,lev,la,h.q.hi]
    ·rcases splitGap53 h.q.hp (by decide) (14) with cut0|cut0
     ·linarith only[h.b0,hg,h.q.hL,high.eq,h.q.hX,h.q.hc,t,h.q.hi,la,cut0,ut,h.so,pp0,lev,h.q.hv.1,y]
     ·linarith only[t,h.q.hX,h.q.he.1,h.so,cut0,g,h.q.hL,h.q.hi,h.q.hv.2,ut,h.q.hc,y,h.bi,lev,pp0]
    ·linarith only[h.b0,h.q.hv.1,hw,h.q.he.2,hg,h.q.hv.2,pp2,high.eq,t,h.so,lev]
    ·linarith only[hw,high.eq,hg,h.b0,pp1,h.q.hv.1,h.so,t,h.q.he.1,h.q.hv.2,lev]
    ·linarith only[h.q.hv.2,high.eq,hg,h.b0,h.so,t,h.q.he.1,h.q.hv.1,hw,pp1,lev]
   ·linarith only[h.bi,h.q.hi,A,high.eq,h.q.he.2,t,hg,h.q.hX,h.so,h.q.ha,h.q.hv.2,um,h.q.hc,l,y,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[t,y,hg,la,h.q.hc,h.q.he.2,h.q.hi,lev,h.q.hv.1,h.q.hL,h.so,pp0,high.eq,av,h.b0,x]
    ·rcases splitGap53 h.q.hp (by decide) (11) with cut0|cut0
     ·linarith only[h.q.hL,h.q.hi,pp0,cut0,ut,x,y,la,h.b0,lev,h.q.hv.1,high.eq,hg,h.so,t,h.q.hc]
     ·linarith only[A,h.q.hv.2,h.q.he.1,cut0,h.q.hL,h.so,x,h.bi,t,h.q.hi,um,g,y,h.q.hc,lev]
    ·linarith only[pp2,um,h.q.hv.1,h.q.he.2,h.b0,y,A,x,h.so,h.q.hL,t,hg,h.q.hi,h.q.hc,high.eq,lev]
    ·linarith only[h.q.he.1,high.eq,h.bi,pp1,h.q.hv.1,y,h.q.hc,t,h.q.hL,h.so,hg,h.q.ha,A,x,um,lev]
    ·linarith only[h.q.hv.1,h.q.hc,pp1,h.q.he.1,A,t,um,y,h.bi,h.so,hg,h.q.hL,h.q.ha,x,high.eq,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[high.w2,s0,y,av,h.q.ha,high.eq,lm,ut,h.q.hc,h.bi,l,h.q.hX,g,h.q.hi,t,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[h.q.hc,l,h.q.he.2,s0,high.eq,A,s05,h.q.hi,t,high.w2,h.q.hX,y,h.bi,s01,lev,g]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[g,high.w5,h.q.hi,y7,uv,high.w2,t,pp0,lev,high.eq,lm,h.q.hL,h.q.he.2,h.q.hc,h.q.hX,h.bi]
     ·linarith only[h.q.hX,h.q.hi,g,h.q.hc,ut,h.bi,h.q.he.2,h.q.hL,high.w5,t,y7,high.w2,h.q.hv.2,pp0,lev]
     ·linarith only[h.q.hi,h.bi,pp0,ut,g,h.q.he.2,h.q.hc,ie,h.q.hX,t,high.w2,y7,high.w5,lev,h.q.hL]
     ·linarith only[h.q.hL,g,pp0,h.q.hv.2,y7,high.w2,high.w5,ut,h.bi,h.q.he.2,h.q.hc,h.q.hi,t,h.q.hX,lev]
     ·linarith only[h.q.he.2,h.q.hL,y7,h.bi,high.w2,h.q.hX,h.q.hc,h.q.hi,pp0,h.q.hv.2,ut,t,high.w5,g,lev]
    ·linarith only[h.q.hc,h.q.he.2,ge8,h.bi,high.w2,y,ut,g,high.w5,h.q.hL,h.so,h.q.hX,um,h.q.hi,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
   ·linarith only[high.w2,av,h.q.he.2,h.bi,y,g,h.q.hL,h.so,lev,cg,pp0,h.q.hi,la,lm,high.eq,h.q.hX]
   ·linarith only[h.bi,h.q.hL,h.q.hX,high.w2,y,la,h.q.hi,g,ut,h.so,h.q.he.2,high.eq,pp0,lm,cg,lev]
   ·linarith only[h.q.hi,pp0,h.q.he.2,h.q.hX,la,high.w2,lm,h.bi,ut,y,high.eq,h.q.hL,cg,g,h.so,lev]
   ·linarith only[h.q.hv.2,lm,ut,pp0,cg,h.so,pp1,g,h.q.hi,y,h.q.hL,h.q.hX,high.eq,h.q.he.1,h.bi,lev]
   ·linarith only[cg,g,h.q.hi,ut,h.bi,h.q.hX,high.eq,pp0,lm,h.q.he.1,y,h.q.hL,h.so,h.q.hv.2,pp1,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[ut,h.q.hi,cm,h.q.he.2,h.q.ha,h.q.hX,high.w2,h.bi,h.so,y,h.q.hv.1,av,g,h.q.hL,high.eq,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,g,A,h.q.hi,high.w2,um,cg,y,h.q.hX,h.q.he.2,h.bi,h.q.ha,h.q.hv.1,h.q.hL,h.so,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
