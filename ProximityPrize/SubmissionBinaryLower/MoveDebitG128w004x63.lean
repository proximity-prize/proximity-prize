import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG128w004x:Rules53 .g 128 ⟨770688347347,741983173386,-737747702170,168443152976,441080928217,-609524080092,-129357986668,0,32011306788,428059036385,11089252366,81909390976,-229236492980,0,20842822912,3382158237,15079858537⟩:=by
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
   linarith only[h.bi,h.pay.pos,erz,h.q.hr,ezr,h.q.hi,x,y,h.q.hc,l,ue,t,ut,re]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.bi,lev,t,um,erz,h.q.he.1,h.q.hr,h.q.hX,h.q.ha,h.pay.floor,y,h.q.hc,h.q.hv.1,h.q.hL,pp1,h.q.hv.2]
   ·linarith only[h.q.hi,h.q.hc,h.q.hX,pp1,re,h.bi,h.q.he.2,h.limit,rb,y,t,pp0,um,lev,h.q.hv.2,h.q.hL]
   ·linarith only[h.q.hX,h.q.hc,h.q.hi,h.limit,h.q.hv.1,um,erz,h.bi,h.q.he.1,A,t,h.q.hL,h.q.hr,y,lev,pp3]
   ·linarith only[h.q.hv.2,h.q.hL,t,h.q.hc,y,h.limit,h.q.hX,h.q.he.2,ut,h.q.hi,pp0,re,h.bi,lev,pp3,erz]
   ·linarith only[h.q.hv.2,h.q.he.2,h.q.hX,erz,pp3,h.q.hc,h.q.ha,t,h.q.hL,az,pp0,y,h.bi,ut,h.q.hv.1,lev]
   ·linarith only[ezr,un,t,h.q.hX,h.q.hL,y,pp3,rb,h.bi,h.q.hi,ez,h.limit,A,h.q.hc,lev,h.q.he.2]
   ·linarith only[y,ut,h.q.hX,pp3,h.bi,t,pp0,h.q.hi,h.q.hv.2,erz,h.q.hL,h.q.hc,ez,re,h.limit,lev]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.he.2,pp1,h.q.ha,lev,h.pay.pos,h.q.hL,t,um,h.q.hv.1,erz,h.q.hr,h.q.hi,h.bi,y,h.q.hX,h.q.hc]
   ·linarith only[h.q.hi,um,y,h.bi,t,h.q.hL,pp0,h.limit,re,rb,h.q.hc,h.q.he.2,pp1,h.q.hv.2,lev,h.q.hX]
   ·linarith only[h.q.hv.1,h.limit,h.q.hL,um,A,y,h.q.he.1,t,erz,h.q.hr,h.bi,h.q.hi,h.q.hc,pp3,h.q.hX,lev]
   ·linarith only[y,pp3,h.q.hL,A,h.q.hv.2,h.q.hr,h.limit,h.q.hi,erz,t,h.bi,h.q.hc,um,h.q.hX,h.q.he.2,lev]
   ·linarith only[h.q.ha,t,h.q.hX,h.bi,y,az,h.q.hL,pp0,ut,erz,h.q.hv.2,pp3,h.q.hv.1,h.q.he.2,h.q.hc,lev]
   ·linarith only[h.q.hc,y,h.q.hr,h.q.hi,pp0,h.q.hv.2,h.q.hL,h.q.he.2,pp3,ut,h.limit,h.bi,h.pay.pos,t,h.q.hX,lev]
   ·linarith only[h.limit,t,h.q.hc,h.q.hr,h.q.hX,h.q.hv.2,h.q.hL,pp3,erz,A,um,h.q.hi,h.q.he.2,h.bi,y,lev]
  ·linarith only[h.pay.pos,rb,h.q.hv.2,h.q.hv.1,h.q.hc,h.q.hL,h.bi,h.q.hr,h.q.hX,erz,um,t,h.q.he.2,y,lev]
  ·linarith only[h.b0,t,kwz,h.q.hX,A,h.q.hv.2,h.q.hc,h.q.hi,h.q.hL,h.pay.pos,h.so,um,h.q.he.2,y,lev]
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
   ·linarith only[h.q.hK,uk,h.pay.floor,h.q.hv.2,h.q.hX,h.bi,av,lf,h.q.hc,y,h.q.hL,hg,h.q.he.2,h.b0,ut,lev,s0]
   ·linarith only[h.q.hc,s0,t,h.q.hv.2,A,h.pay.pos,h.q.he.2,hg,h.so,um,h.q.hL,h.q.ha,h.q.hX,h.b0,y,h.q.hi,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,um,A,h.so,h.q.hX,y,h.q.hL,h.b0,hg,h.q.hi,t,h.pay.pos,h.q.he.2,h.q.hc,s0,lev]
   ·linarith only[hg,t,h.q.hv.2,y,h.b0,h.q.ha,h.q.hi,h.q.he.2,um,h.pay.pos,h.so,h.q.hL,s0,A,h.q.hc,h.q.hX,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.pay.pos,h.q.hv.2,s0,A,h.b0,h.q.hc,h.q.he.2,t,y,h.so,h.q.hX,hg,h.q.hi,h.q.hL,um,lev]
   ·linarith only[um,h.b0,h.q.hi,y,h.q.ha,hg,s0,h.q.hv.2,h.q.hL,h.pay.pos,gr,h.q.hc,ut,h.q.hX,h.so,h.q.he.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[hw,y,hg,h.q.hL,h.q.hi,A,um,h.q.he.2,h.bi,h.q.hv.2,t,s0,h.q.hX,h.pay.floor,h.q.ha,lev,h.q.hc]
   ·linarith only[h.pay.floor,h.q.hc,h.q.ha,h.q.he.2,y,gr,h.q.hX,h.q.hL,A,hg,t,h.q.hi,hw,h.bi,um,h.q.hv.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[A,h.q.hv.2,h.q.ha,h.q.hX,h.bi,h.pay.floor,hg,h.q.hi,y,um,s0,h.q.hc,h.q.he.2,h.q.hL,hw,t,lev]
   ·linarith only[h.bi,h.q.hX,h.q.he.2,h.q.hc,h.q.hi,h.q.hv.2,h.q.ha,hg,t,gr,hw,um,A,y,h.pay.floor,h.q.hL,lev]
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
    ·linarith only[h.pay.pos,h.so,h.b0,xmu,h.q.he.2,t,A,hk,y,h.q.hi,um,hg,h.q.hv.2,h.q.ha,s0,h.q.hc,lmu,lev]
    ·linarith only[h.q.he.2,h.b0,h.q.hc,hg,t,h.q.hv.2,h.pay.pos,A,h.so,s0,h.q.hi,um,xmu,lmu,hk,lev,y]
   ·rcases nu with s0|s0
    ·linarith only[h.q.he.2,h.q.hv.2,um,h.q.hi,t,xmu,h.pay.pos,h.so,hg,hk,y,h.q.ha,h.q.hc,h.b0,A,s0,l,lev]
    ·linarith only[h.q.hv.2,h.b0,t,h.q.hc,h.so,um,A,hg,y,h.q.he.2,h.pay.pos,h.q.hi,xmu,l,s0,hk,lev]
   ·rcases nu with s0|s0
    ·linarith only[A,hg,t,h.q.hc,h.so,h.q.ha,h.pay.pos,h.b0,um,y,h.q.hv.2,h.q.he.2,hk,lmu,s0,h.q.hi,xmu,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hi,h.so,y,t,h.q.hc,hg,h.b0,um,A,lmu,h.pay.pos,xmu,s0,hk,s1,h.q.he.2,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[hk,s1,hg,A,t,lmu,h.q.hi,h.b0,s15,h.q.hc,h.pay.pos,xmu,y,h.so,s0,h.q.he.2,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.pay.pos,h.q.hr,x,s0,g,h.b0,h.q.hc,l,re,y,hk,uk,ut,h.q.hi,h.so,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[A,h.pay.pos,x,hk,h.so,l,y,s07,h.q.hi,h.q.hc,h.q.he.2,s0,s05,g,h.b0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[ut,h.q.hi,g,h.q.hv.1,hk,h.pay.pos,av,h.b0,xmu,y,hL,h.q.ha,s0,lmu,h.q.he.2,cm,h.so,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.so,y,h.pay.pos,xmu,g,um,A,s0,h.q.hi,s1,h.q.he.2,h.b0,h.q.hv.2,cm,hk,lmu,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[A,hk,h.q.hr,h.b0,s1,s0,y,g,h.pay.pos,h.so,h.q.hv.2,re,xmu,um,s21,h.q.hi,lev]
     ·linarith only[h.q.hr,s1,re,s2,A,h.q.hi,um,s0,h.b0,y,cm,h.so,h.q.hv.2,h.pay.pos,xmu,hk,lev]
     ·linarith only[h.q.hv.2,h.so,h.q.hr,h.q.hi,s0,s21,h.pay.pos,s1,h.b0,um,hk,xmu,s2,y,A,re,lev]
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
   ·linarith only[h.q.hv.1,hg,high.eq,hw,h.q.ha,h.so,t,h.q.hv.2,h.b0,lev]
   ·linarith only[h.so,hw,hg,h.q.hv.2,h.q.ha,h.q.hv.1,high.eq,t,h.b0,lev]
   ·linarith only[t,h.pay.pos,A,h.b0,um,h.so,h.q.hv.1,high.eq,l,h.q.ha,hg,h.q.he.2,h.q.hc,hw,h.q.hX,y,lev]
   ·linarith only[h.q.hX,ut,high.eq,h.q.hv.1,h.q.hi,h.q.hL,hg,h.so,h.b0,y,h.pay.pos,av,la,h.q.hc,h.q.ha,t,lev]
   ·linarith only[h.q.hc,um,h.so,t,h.q.hX,h.q.hv.2,A,hg,high.eq,y,h.pay.pos,h.q.he.2,h.q.ha,h.b0,h.q.hi,l,lev]
   ·linarith only[x,ut,av,h.b0,la,hg,y,high.eq,h.q.hL,h.q.hi,h.q.hc,t,h.pay.pos,h.q.hv.1,h.so,h.q.ha,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[ie,t,y,h.q.hv.1,l,av,g,high.eq,pp1,h.q.hc,lev,high.w2,high.w5,h.q.hX,h.q.he.2,h.bi,h.pay.floor]
     ·linarith only[ut,pp0,h.bi,g,l,s0,high.w2,h.q.he.2,h.q.ha,h.q.hX,lm,h.q.hc,t,y,high.eq,pp3,lev]
     ·linarith only[h.q.ha,high.eq,h.q.hX,ut,h.q.he.2,g,s0,h.bi,h.q.hi,y,pp0,l,h.q.hc,lev,t,pp3,lm]
     ·linarith only[pp3,um,A,y,s0,lm,h.q.hc,h.q.hv.2,h.q.ha,h.bi,h.q.he.1,t,h.q.hX,l,high.eq,g,lev]
     ·linarith only[y,pp3,g,A,l,high.eq,h.q.hv.2,s0,lm,um,h.q.hX,t,h.q.he.1,h.q.ha,h.bi,h.q.hc,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[high.eq,lev,A,pp3,l,high.w2,h.bi,h.q.hc,s05,s0,t,s01,y,h.q.hi,h.q.he.2,g,h.q.hX]
     ·linarith only[s01,h.q.he.2,high.w2,s0,h.q.hi,pp2]
     ·linarith only[s06,s01,pp1,h.q.hv.2,s0,high.w2]
     ·linarith only[s06,high.w2,pp1,h.q.hv.2,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[high.eq,h.q.hv.1,h.q.he.1,h.bi,h.q.hL,pp1,h.q.hX,lev,y7,av,h.q.hi,t,h.pay.pos,high.w5,g,h.q.hc,high.w2]
     ·linarith only[g,high.eq,pp3,high.w5,y7,t,h.q.hX,high.w2,h.q.hi,h.q.hc,h.q.he.2,h.bi,h.q.hL,ut,h.q.hv.1,pp0,lev]
     ·linarith only[high.eq,h.q.hv.2,y7,pp3,h.bi,h.q.ha,h.q.hc,h.q.hL,h.q.hX,A,um,t,g,lm,h.q.he.2,h.q.hi,lev]
     ·linarith only[h.q.hc,h.q.hL,A,h.q.hv.2,g,um,t,y,h.q.hv.1,h.q.hX,h.q.he.1,pp1,high.eq,pp3,lm,h.bi,lev]
     ·linarith only[h.q.hL,pp3,h.bi,pp1,lm,h.q.hv.1,high.eq,y,h.q.hX,h.q.hc,g,t,um,h.q.hv.2,h.q.he.1,A,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[ge8,lev,g,high.eq,h.q.hX,um,h.q.he.2,pp1,h.bi,y,h.q.hi,high.w5,h.pay.pos,h.q.hc,h.q.hv.1,h.q.hL,high.w2]
     ·linarith only[ut,y,g,h.bi,h.q.hX,high.eq,ge8,pp0,h.q.hL,h.q.hi,h.q.hc,h.q.hv.1,high.w2,h.q.he.2,lev,pp3,high.w5]
     ·linarith only[ge8,h.q.hv.2,h.q.hi,h.bi,h.q.hc,pp3,A,um,h.q.ha,h.q.he.2,lm,g,y,h.q.hX,h.q.hL,lev,high.eq]
     ·linarith only[h.q.hv.1,high.eq,h.q.hv.2,y,h.q.hL,pp3,g,h.q.hc,h.q.hX,h.q.he.1,um,h.bi,pp1,lm,ge8,A,lev]
     ·linarith only[y,h.q.hX,g,pp1,h.bi,h.q.he.1,ge8,h.q.hv.2,lm,pp3,um,h.q.hL,high.eq,A,h.q.hc,h.q.hv.1,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[high.eq,lm,h.q.he.2,la,h.q.hX,g,y,h.b0,h.q.hL,cg,high.w2,A,h.q.hi,h.pay.pos,av,ut,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.b0,um,A,g,h.q.hX,high.w2,y,high.eq,h.q.hv.1,h.q.hi,h.so,h.q.hL,h.pay.pos,h.q.ha,cm,h.q.he.2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.he.2,high.w2,h.b0,h.so,h.q.hv.1,high.eq,y,A,h.q.hi,h.q.hL,g,h.q.hX,cg,h.pay.pos,um,h.q.ha,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
