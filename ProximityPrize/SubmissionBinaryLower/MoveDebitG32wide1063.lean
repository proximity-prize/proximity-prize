import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG32wide10:Rules53 .g 32 ⟨102474924537,75993168413,-112628487672,36943623158,38729035943,-33949176844,-21395039732,0,5634301988,109621834884,0,24435197061,-23088215410,0,3276312154,2284078785,347858961⟩:=by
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
   linarith only[y,h.q.hc,h.bi,l,A,re,erz,ezr,h.q.hi,x,h.so,un,h.q.hr]
  ·linarith only[A,h.q.hX,h.q.he.1,h.q.hr,h.q.hc,h.q.hL,ut,y,h.q.hi,t,h.q.hv.1,h.bi,erz,lev]
  ·linarith only[h.q.hc,um,h.q.hL,h.q.hi,erz,t,A,h.q.hr,h.q.hX,h.q.hv.1,h.bi,h.q.he.1,y,lev]
  ·linarith only[um,t,h.q.hi,h.q.hc,h.q.hv.1,h.q.he.1,A,h.q.hX,y,erz,h.q.hL,h.bi,h.q.hr,lev]
  ·rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.hi,h.q.hL,h.q.hv.2,lev,h.q.hX,h.so,uv,pp0,h.bi,h.q.he.2,h.q.hc,y,kwz,t]
   ·rcases splitGap53 h.q.hp (by decide) (3) with bx0t0|bx0t0
    ·linarith only[lev,ez,bx0t0,h.q.hv.1,t,kwz]
    ·linarith only[h.q.he.2,h.bi,kz,A,ut,t,h.q.hc,y,bx0t0,h.q.hX,h.q.hi,h.so,h.q.hL,lev]
   ·linarith only[h.q.hc,h.q.hi,h.so,h.q.hX,A,h.q.hL,y,um,t,h.q.he.2,pp2,h.q.hv.2,h.bi,pp1,lev]
   ·linarith only[h.q.hX,h.bi,h.q.hc,pp1,h.q.he.2,h.q.hL,um,h.q.hv.2,h.so,t,y,pp2,A,h.q.hi,lev]
   ·linarith only[h.q.hi,h.bi,t,h.so,h.q.hX,h.q.hv.2,pp2,y,A,pp1,h.q.hc,um,h.q.he.2,h.q.hL,lev]
   ·linarith only[h.q.he.2,h.so,h.q.hc,h.q.hX,h.q.hi,h.q.hL,y,pp1,h.bi,t,um,h.q.hv.2,A,pp2,lev]
   ·linarith only[h.q.hX,y,um,h.q.hL,h.q.he.2,h.q.hi,h.so,pp1,A,h.bi,h.q.hv.2,t,h.q.hc,pp2,lev]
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
   ·linarith only[h.q.hL,h.q.hX,um,y,A,h.q.hK,h.so,h.q.hv.2,h.q.he.1,h.q.hi,h.q.hc,hg,h.bi,s0,lev]
   ·linarith only[h.b0,s0,h.q.hv.1,y,um,t,h.q.ha,hg,h.so,ie,A,h.q.hc,h.q.hL,h.q.hX,lev,h.q.hi]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hc,y,A,t,h.q.hi,h.q.hL,h.q.he.1,h.bi,s0,h.so,h.q.hv.2,hg,h.q.hX,um,lev]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,t,h.q.hX,um,h.b0,y,A,hg,s0,ie,h.q.hi,h.q.ha,h.so,lev]
  ·rcases hf with s0|s0
   ·linarith only[A,h.q.hc,h.q.hv.2,um,h.q.hi,y,h.so,hg,h.bi,h.q.he.1,h.q.hL,s0,t,h.q.hX,lev]
   ·linarith only[h.q.hi,gr,h.bi,h.q.ha,hg,h.so,h.q.hc,A,h.q.hL,h.q.he.1,s0,um,h.q.hv.2,h.q.hX,y,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,s0,h.bi,h.q.hX,h.q.hL,um,hw,h.q.hc,h.q.he.1,hg,t,h.q.hv.2,A,y,lev]
   ·linarith only[h.q.hL,h.so,h.q.he.1,h.q.hv.2,y,gr,t,h.q.hX,h.q.hi,um,A,hw,h.q.hc,h.bi,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,um,h.q.hc,s0,t,h.q.he.1,h.bi,A,y,hw,hg,h.q.hL,h.q.hi,h.q.hX,lev]
   ·linarith only[h.q.hL,um,h.q.hc,y,hw,h.so,h.q.hi,h.q.hX,h.q.he.1,t,gr,h.bi,h.q.hv.2,A,lev]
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
    ·linarith only[hk,h.q.hv.2,xmu,h.so,hL,lmu,A,um,s0,h.b0,h.q.ha,hg,h.q.hc,h.q.he.1,y,h.q.hi,lev]
    ·linarith only[h.q.hc,h.so,h.q.he.1,um,t,h.q.hv.2,h.q.hi,s0,hg,lmu,hk,A,xmu,h.bi,y,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hc,h.q.hv.2,s0,t,xmu,h.so,l,h.q.he.1,um,h.q.ha,h.b0,hg,y,hk,h.q.hi,A,lev]
    ·linarith only[h.q.hc,hk,h.q.hi,h.so,A,hg,h.bi,s0,um,l,y,h.q.hv.2,t,h.q.he.1,xmu,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hv.2,hL,h.so,xmu,hk,A,lmu,hg,h.q.ha,um,h.q.hc,s0,y,h.b0,h.q.hi,h.q.he.1,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[xmu,h.q.he.1,A,hg,s1,um,lmu,h.q.hc,h.bi,h.q.hi,s0,hk,h.so,y,t,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[hg,h.so,s15,h.b0,s16,t,xmu,hk,lmu,h.bi,h.q.hc,s0,s1,A,y,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hi,h.q.hc,h.q.hr,A,s0,g,l,h.so,hk,h.bi,h.q.he.1,ut,x,y,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.q.hc,h.bi,g,s0,A,s07,s05,y,h.q.hi,l,h.so,hk,x,s06,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[cm,s0,lmu,ut,xmu,h.q.hi,h.q.hv.2,h.so,y,g,h.q.ha,hL,hk,A,h.q.he.1,lev,h.b0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.q.hv.2,g,lmu,s0,xmu,h.so,h.bi,A,h.q.he.1,s1,um,hk,cm,h.q.hi,y,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[h.q.hr,h.so,xmu,y,h.bi,s21,A,h.q.hv.2,hk,h.q.hi,s0,s1,g,h.q.he.1,lev,um]
     ·linarith only[s0,cm,s1,h.q.he.1,h.so,h.q.hi,um,s2,h.bi,xmu,h.q.hv.2,h.q.hr,y,A,hk,lev]
     ·linarith only[h.q.hv.2,um,A,xmu,y,h.q.he.1,hk,h.so,s0,s2,h.q.hr,s1,s21,h.q.hi,h.bi,lev]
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
   ·linarith only[h.q.ha,hw,high.eq,h.b0,t,hg,h.so,h.q.hv.2,h.q.hv.1,lev]
   ·linarith only[hg,h.q.hv.2,h.q.ha,h.so,hw,t,h.q.hv.1,h.b0,high.eq,lev]
   ·linarith only[h.q.hc,h.q.ha,A,ie,y,h.q.hv.1,h.q.hX,h.b0,h.so,um,l,t,high.eq,hg,hw,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[high.eq,h.q.ha,h.q.hX,t,h.q.hc,y,h.so,av,lev,h.q.hi,hg,h.b0,h.q.hv.1,h.q.he.1,pp0,h.q.hL]
    ·rcases splitGap53 h.q.hp (by decide) (14) with bx0t0|bx0t0
     ·linarith only[lev,h.q.hX,h.q.ha,y,A,ut,ie,hg,h.q.hL,h.so,bx0t0,h.q.hv.1,high.eq,t,h.b0,h.q.hc]
     ·linarith only[A,y,ut,h.q.hi,h.so,bx0t0,ie,h.bi,h.q.hv.1,h.q.hL,g,t,h.q.hX,h.q.hc,lev]
    ·linarith only[high.eq,hw,h.q.he.2,hg,h.q.hv.2,h.so,t,h.q.hv.1,h.b0,pp2,lev]
    ·linarith only[hg,h.so,h.q.hv.2,h.q.hv.1,t,h.q.he.1,hw,high.eq,pp1,lev,h.b0]
    ·linarith only[h.so,h.q.hv.2,high.eq,pp1,h.b0,h.q.hv.1,t,hg,h.q.he.1,hw,lev]
   ·linarith only[h.q.he.1,x,h.b0,high.eq,um,t,h.q.hi,h.q.hv.2,hg,A,l,h.so,y,h.q.hc,h.q.ha,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·have tp4:4≤T+2*u:=by have pole:=h.pay.pole;clear * - pole pp0;omega
     linarith only[lev,tp4,hg,h.q.ha,t,h.q.hv.1,h.q.he.1,h.b0,y,av,x,h.q.hc,h.so,h.q.hL,high.eq,h.q.hi]
    ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with bx1t0|bx1t0
      ·rcases step53 e (0) with bx2t0|bx2t0
       ·linarith only[high.eq,ie,bx2t0,lev,bx1t0,h.so,h.q.hv.1,h.b0,h.q.ha,t,hg]
       ·linarith only[h.q.hc,y,x,hg,A,la,h.b0,bx0t0,h.q.hL,ut,h.q.hi,bx2t0,high.eq,h.so,t,lev]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with bx2t0|bx2t0
       ·linarith only[y,h.bi,x,t,h.q.hi,h.q.hc,g,bx0t0,lev,bx1t0,ay,A,high.eq,ut,bx2t0,h.q.hL,h.q.he.1]
       ·rcases step53 k (21) with bx3t0|bx3t0
        ·linarith only[g,lev,bx3t0,y,bx1t0,h.b0,h.q.hc,h.q.hL,A,um,h.q.hv.1,ie,t,h.so,x]
        ·linarith only[h.q.hL,ut,bx1t0,h.q.hi,h.q.hc,bx0t0,A,bx3t0,y,t,g,x,h.q.he.1,h.bi,lev]
     ·rcases splitGap53 h.q.hp (by decide) (11) with bx1t0|bx1t0
      ·linarith only[high.eq,hg,h.b0,t,bx0t1,bx1t0,h.so,bx0t0,ie,lev,h.q.he.2]
      ·linarith only[high.eq,bx0t5,y,bx0t1,h.bi,h.q.hL,A,g,ie,bx0t0,h.q.hc,bx1t0,t,h.q.hi,lev,x]
    ·linarith only[h.q.ha,high.eq,x,um,h.q.hi,h.q.hL,h.q.hv.1,hg,t,h.q.hc,A,h.so,h.b0,y,pp2,lev]
    ·linarith only[y,h.q.hv.1,pp1,h.q.hv.2,t,h.q.hL,x,h.b0,h.so,A,h.q.hc,h.q.he.1,hg,um,high.eq,lev]
    ·linarith only[A,hg,t,h.q.hv.1,high.eq,h.q.hL,um,h.q.he.1,h.q.hc,pp1,h.so,y,h.q.hv.2,x,h.b0,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.bi,h.q.ha,l,av,t,h.q.hi,lm,pp0,h.q.he.1,h.q.hc,s0,high.eq,h.q.hX,g,y,lev]
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[h.q.he.2,lev,l,h.bi,bx0t0,h.q.hv.1,um,high.w2,A,high.eq,h.q.hc,hg,h.q.hX,y,h.q.ha,t]
      ·linarith only[h.bi,h.q.hX,ut,pp1,h.q.he.1,y,t,bx0t0,l,h.q.hc,A,g,h.q.hi,s0,high.eq,lev]
     ·linarith only[h.bi,A,h.q.hc,high.eq,l,s0,um,h.q.hi,h.q.ha,h.q.hX,pp1,y,lm,t,lev,g]
     ·rcases splitGap53 h.q.hp (by decide) (11) with bx0t0|bx0t0
      ·linarith only[h.bi,ut,lev,h.q.hX,h.q.hc,h.q.hv.1,y,hg,lm,t,pp1,A,l,high.eq,bx0t0,ie]
      ·linarith only[t,g,h.q.he.1,h.q.hX,y,h.q.hc,high.w5,ut,h.bi,bx0t0,l,h.q.hi,A,s0,lev]
     ·rcases splitGap53 h.q.hp (by decide) (11) with bx0t0|bx0t0
      ·linarith only[lm,l,t,pp1,h.q.hv.1,ie,h.q.hX,h.q.hc,bx0t0,A,lev,ut,hg,high.eq,y,h.bi]
      ·linarith only[bx0t0,y,l,A,h.q.hX,t,g,h.bi,ut,h.q.hc,high.w5,h.q.hi,s0,h.q.he.1,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[h.q.hc,y,s0,high.eq,h.q.hi,l,high.w2,h.q.hX,s01,s05,g,A,t,lev,s06,h.bi]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[high.w2,y,h.bi,h.q.hv.2,high.w5,g,t,h.q.hc,h.q.hi,h.q.hX,h.q.he.1,ut,A,h.q.hL,lev]
    ·linarith only[h.q.he.1,h.so,A,h.q.hi,h.q.hX,g,high.w2,h.bi,ge8,h.q.hL,h.q.hc,y,high.w5,ut,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[A,g,h.bi,h.q.hX,h.q.ha,h.q.hv.1,cg,h.so,h.q.hL,h.q.hi,y,ut,h.q.he.1,high.eq,high.w2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
   ·linarith only[g,y,h.q.hL,lev,high.eq,cm,av,h.q.hi,h.so,h.q.hv.1,h.bi,h.q.he.1,h.q.ha,h.q.hX,pp0,high.w2]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1,bx0t2⟩|bx0t0
    ·linarith only[g,lev,um,A,y,h.so,h.q.hL,h.q.ha,h.q.hX,bx0t0,h.q.hv.2,high.eq,h.q.he.1,h.b0,h.q.hi,cm]
    ·linarith only[g,h.q.he.1,h.q.hX,bx0t1,h.so,h.q.ha,h.q.hv.1,high.w2,y,h.q.hi,um,cm,lev,h.bi,high.eq,A]
    ·linarith only[y,h.q.hv.1,h.bi,high.w2,h.q.hX,bx0t0,h.so,h.q.he.1,A,um,g,h.q.hi,cm,h.q.hL,lev]
   ·linarith only[ut,pp1,h.q.hX,h.so,cm,A,h.q.hi,high.w2,h.q.hL,y,h.q.hv.2,h.b0,la,g,high.eq,lev]
   ·linarith only[h.q.hL,h.so,h.bi,high.eq,y,h.q.he.1,g,h.q.hX,lm,pp1,cm,ut,ie,A,lev,h.q.hi]
   ·linarith only[ie,pp1,g,h.q.hL,h.so,high.eq,h.q.hX,h.q.hi,y,A,h.q.he.1,h.bi,lm,cm,ut,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,h.q.hi,y,ut,h.bi,h.q.he.1,cg,A,h.q.hv.1,h.so,cm,high.w2,h.q.ha,h.q.hX,h.q.hL,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
