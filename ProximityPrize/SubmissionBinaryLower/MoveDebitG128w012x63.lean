import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG128w012x:Rules53 .g 128 ⟨481658074787,432032236898,-699163448401,170112461669,407660971200,-577773431768,-127549884388,0,35253361090,996825793358,10511967851,175087155376,-212473889525,0,20382776872,11760123038,10629157015⟩:=by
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
   linarith only[h.bi,h.q.hr,h.q.hi,h.q.hc,l,x,y,h.pay.pos,t,ezr,erz,ut,A,re]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.hv.1,um,pp1,t,erz,lev,h.q.hv.2,h.q.he.1,h.q.hr,h.q.hX,h.bi,h.q.hL,h.q.ha,h.q.hc,h.pay.pos,y]
   ·linarith only[h.q.hX,A,re,h.limit,um,h.q.he.2,t,pp1,rb,h.q.hv.2,h.bi,y,h.q.hc,h.q.hi,lev,h.q.hL]
   ·linarith only[A,h.q.he.1,erz,h.q.hv.2,h.q.hL,t,h.q.hr,y,h.limit,um,h.q.hX,h.q.hc,h.q.hv.1,h.bi,pp3,lev]
   ·linarith only[t,re,h.b0,h.limit,pp3,h.q.hc,h.q.hv.2,h.q.he.2,erz,h.q.hL,ut,y,h.bi,lev,h.q.hX,A]
   ·linarith only[erz,h.q.hv.1,t,y,A,h.q.he.2,h.q.ha,h.q.hL,h.q.hc,h.q.hv.2,az,ut,h.bi,h.q.hX,pp3,lev]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with cut0|cut0
    ·linarith only[re,lev,cut0,A,h.q.hX,h.q.hi,t,pp3,h.q.hc,h.pay.pos,un,ay,h.limit,h.q.hL,h.bi,y,ezr]
    ·rcases step53 k (36) with cut1|cut1
     ·linarith only[h.q.hi,A,h.q.hL,h.oddLimit,h.q.hc,lev,t,h.q.hX,ez,h.bi,cut0,y,pp3,un,h.limit,cut1,ezr]
     ·linarith only[ez,h.q.hc,rb,h.q.hX,ezr,h.q.hi,h.bi,um,y,h.q.he.1,cut1,t,A,lev,h.q.hL]
   ·linarith only[ut,h.b0,h.bi,y,pp3,erz,ez,A,re,t,h.q.hX,h.limit,h.q.hc,h.q.hv.2,h.q.hL,lev]
  ·linarith only[um,erz,h.q.hv.1,h.q.he.2,h.q.hL,h.q.hc,rb,h.q.hv.2,h.q.hr,h.q.hX,A,y,t,h.bi,lev]
  ·linarith only[h.q.hv.2,h.q.hr,h.q.hc,h.q.hL,rb,h.q.he.2,t,um,h.bi,h.q.hX,y,erz,A,lev,h.q.hv.1]
  ·linarith only[h.q.he.2,y,h.q.hv.2,t,kwz,h.q.hL,h.so,h.q.hc,A,h.q.hi,h.pay.pos,um,h.b0,h.q.hX,lev]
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
   ·linarith only[h.pay.pos,h.so,h.q.he.1,y,s0,h.bi,hg,h.q.hv.2,h.q.hK,h.q.hc,h.q.hi,h.q.hL,h.q.hX,A,lev,um]
   ·linarith only[h.q.hL,h.b0,h.q.ha,hg,um,ie,y,h.pay.pos,h.q.hc,h.q.hX,t,A,s0,h.q.hi,h.q.hv.1,h.so,lev]
  ·rcases hf with s0|s0
   ·linarith only[um,t,h.q.he.1,s0,h.q.hL,h.q.hc,h.pay.pos,h.b0,h.q.hi,h.q.hv.2,A,h.so,hg,h.q.hX,y,lev]
   ·linarith only[h.q.hv.1,h.q.hX,h.pay.pos,h.q.ha,um,hg,h.b0,h.so,h.q.hc,t,h.q.hL,ie,s0,h.q.hi,A,y,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,t,h.q.hi,h.so,s0,h.q.he.1,hg,h.q.hX,h.q.hL,h.q.hv.2,h.q.hc,h.pay.pos,um,h.b0,A,lev]
   ·linarith only[h.q.hc,um,h.pay.pos,gr,h.q.ha,h.q.hX,h.q.hL,s0,h.so,A,y,h.q.hi,h.q.hv.2,hg,h.q.he.1,h.b0,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hL,h.q.hc,h.q.hv.2,h.bi,hg,h.q.ha,A,h.q.hi,y,h.q.hX,h.pay.floor,t,h.q.he.1,um,s0,hw,lev]
   ·linarith only[h.bi,h.pay.floor,h.q.hi,hg,um,hw,h.q.ha,y,t,gr,A,h.q.he.1,h.q.hL,h.q.hc,h.q.hv.2,h.q.hX,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hL,um,A,hw,h.q.hc,h.pay.floor,y,h.bi,h.q.hi,s0,hg,h.q.hX,h.q.ha,h.q.hv.2,t,h.q.he.1,lev]
   ·linarith only[A,h.q.hi,gr,h.q.hX,t,um,h.q.ha,hg,h.pay.floor,y,h.q.hL,h.q.he.1,h.bi,h.q.hv.2,hw,h.q.hc,lev]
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
    ·linarith only[t,h.q.he.1,h.pay.pos,hk,hg,h.q.hv.2,s0,h.b0,h.q.ha,A,lmu,xmu,h.q.hr,um,y,h.q.hc,h.so,lev]
    ·linarith only[s0,xmu,h.b0,um,h.q.hi,h.q.hc,h.so,y,t,hk,hg,A,h.q.hv.2,h.pay.pos,h.q.he.1,lmu,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hr,um,s0,hg,A,h.so,h.b0,h.pay.pos,hk,t,xmu,l,y,h.q.ha,h.q.hv.2,h.q.hc,lev,h.q.he.1]
    ·linarith only[h.q.he.1,s0,h.pay.pos,um,t,l,A,h.q.hv.2,hk,h.so,h.q.hc,hg,h.b0,xmu,y,h.q.hi,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.pay.pos,h.q.hc,xmu,h.b0,lmu,h.q.hv.2,A,um,y,hg,h.q.hr,h.q.he.1,h.q.ha,hk,s0,h.so,t,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lmu,hk,h.q.hr,h.q.he.1,h.b0,um,h.so,s1,t,h.pay.pos,s0,hg,h.q.hc,y,xmu,A,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[lmu,h.so,s16,A,t,hg,h.b0,y,h.q.hv.2,s15,h.q.hc,h.pay.pos,s0,s1,xmu,hk,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[x,s0,h.pay.pos,h.q.hr,A,l,h.so,g,h.q.hc,h.q.he.1,y,hk,h.q.hi,ut,h.b0,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s0,y,h.b0,h.q.hi,s06,s05,x,hk,A,h.q.hc,h.so,h.pay.pos,s07,g,l,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.so,h.pay.pos,h.b0,y,g,h.q.ha,cm,hL,lmu,s0,h.q.hv.1,xmu,h.q.he.1,ut,h.q.hv.2,A,hk,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[A,h.q.hv.2,g,y,hk,h.q.he.1,xmu,um,h.q.hi,h.b0,h.pay.pos,s1,lmu,cm,h.so,s0,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[h.q.hr,xmu,h.q.hv.2,hk,s21,y,h.pay.pos,um,A,s0,h.b0,g,h.q.hi,h.q.he.1,s1,h.so,lev]
     ·linarith only[s2,s1,h.q.hr,h.q.hi,h.q.hv.2,h.so,um,y,A,xmu,s0,cm,h.q.he.1,h.pay.pos,h.b0,hk,lev]
     ·linarith only[s2,A,h.q.hv.2,um,s1,hk,y,xmu,h.q.hi,s21,h.b0,s0,h.q.hr,h.so,h.pay.pos,h.q.he.1,lev]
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
   ·linarith only[hg,h.q.ha,t,h.q.hv.1,h.so,h.b0,high.eq,h.q.hv.2,hw,lev]
   ·linarith only[h.so,h.q.hv.2,t,h.b0,high.eq,h.q.ha,hg,hw,h.q.hv.1,lev]
   ·linarith only[y,h.q.ha,high.eq,hg,h.q.hX,h.so,A,hw,h.q.hv.1,h.b0,h.pay.pos,ie,l,h.q.hc,t,um,lev]
   ·linarith only[h.q.hv.1,y,ut,h.q.hL,t,h.q.hX,ie,h.so,hg,h.q.ha,high.eq,A,h.q.he.1,h.b0,h.q.hc,h.pay.pos,lev]
   ·linarith only[t,h.q.hc,h.q.hv.2,h.b0,h.pay.pos,h.q.hv.1,high.eq,hg,h.q.ha,h.q.he.1,l,A,um,h.so,y,h.q.hX,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[av,h.q.ha,x,h.q.hv.1,h.q.hc,h.q.hL,lev,h.so,t,ie,hg,y,pp0,h.q.he.1,h.pay.pos,h.b0,high.eq]
    ·rcases splitGap53 h.q.hp (by decide) (44) with cut0|cut0
     ·linarith only[y,h.q.ha,high.eq,cut0,A,h.pay.pos,lev,hg,t,h.q.hv.2,h.b0,h.so,x,ut,h.q.hc,h.q.hv.1,h.q.hL]
     ·rcases step53 k (83) with cut1|cut1
      ·linarith only[lev,x,h.q.hL,y,A,g,cut0,h.b0,t,h.q.hv.1,cut1,h.q.hc,h.pay.pos,um,ie,h.so]
      ·linarith only[h.bi,h.q.hi,cut0,h.q.he.1,x,ie,A,t,h.pay.pos,g,h.q.hc,y,h.q.hL,ut,lev,cut1]
    ·linarith only[A,pp2,h.q.hv.2,h.pay.floor,x,y,h.q.hc,h.q.hv.1,h.so,t,hg,um,h.q.he.2,h.q.hL,h.b0,high.eq,lev]
    ·linarith only[pp1,A,h.b0,h.q.hv.2,y,h.so,h.q.hc,h.q.hv.1,h.q.he.1,t,high.eq,hg,pp3,x,um,h.q.hL,lev]
    ·linarith only[pp3,h.so,y,A,h.q.he.1,t,h.q.hv.1,hg,h.q.hc,h.q.hv.2,pp1,x,h.q.hL,h.b0,high.eq,um,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[l,h.q.hX,h.bi,y,t,h.pay.pos,g,lev,high.w2,um,h.q.he.1,h.q.hc,h.q.hv.1,high.w5,high.eq,pp1,h.q.hv.2]
     ·rcases splitGap53 h.q.hp (by decide) (42) with cut0|cut0
      ·linarith only[A,y,t,h.bi,g,pp3,high.eq,h.q.hv.2,cut0,h.q.hv.1,high.w2,h.q.ha,ut,lev,l,h.q.hc,h.q.hX]
      ·linarith only[pp3,ut,pp1,cut0,high.eq,h.q.hi,g,h.q.hX,y,h.bi,h.q.he.1,l,s0,h.q.hc,A,t,lev]
     ·linarith only[pp3,h.q.hi,pp1,h.bi,g,l,t,lm,ut,h.q.hX,h.q.hc,y,A,s0,high.eq,h.q.ha,lev]
     ·linarith only[h.q.ha,h.q.hX,t,y,h.q.he.1,g,h.q.hv.2,lm,h.q.hv.1,h.q.hc,h.bi,pp3,l,high.eq,A,um,lev]
     ·linarith only[h.q.ha,g,h.q.hc,high.eq,pp3,l,h.q.he.1,A,h.q.hv.2,t,h.q.hX,h.bi,lm,h.q.hv.1,y,lev,um]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[A,l,h.q.hX,s01,h.q.hv.2,g,s06,s05,high.eq,h.q.hc,s0,pp3,lev,h.bi,t,y,high.w2]
     ·linarith only[high.w2,h.q.hi,s0,h.q.he.2,pp2,s01]
     ·linarith only[pp1,h.q.hv.2,s01,high.w2,s06,s0]
     ·linarith only[s06,s0,pp1,h.q.hv.2,high.w2,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp1,h.q.he.1,t,h.q.hv.1,lev,y7,h.q.hv.2,h.pay.pos,high.w5,h.q.hc,high.w2,h.q.hL,um,h.q.hX,h.bi,high.eq,g]
     ·linarith only[h.q.hX,high.w2,pp3,ut,h.q.he.1,y7,g,A,h.bi,t,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hc,lev,high.eq,high.w5]
     ·linarith only[pp3,h.q.ha,h.q.hv.2,um,g,A,high.eq,h.q.hL,h.q.hX,h.bi,h.q.hc,h.q.hi,t,h.q.he.1,y7,lm,lev]
     ·linarith only[t,um,pp1,y,A,pp3,h.q.he.1,h.q.hv.2,h.q.hc,lm,h.q.hX,h.bi,high.eq,h.q.hL,h.q.hv.1,g,lev]
     ·linarith only[pp1,h.q.hv.2,h.q.hX,lm,y,high.eq,pp3,h.q.he.1,h.q.hL,A,h.q.hv.1,t,g,um,h.bi,h.q.hc,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[lev,h.bi,g,h.q.hX,ge8,h.q.he.1,h.q.hc,pp1,high.w5,high.w2,high.eq,y,h.pay.pos,h.q.hv.1,h.q.hL,um,h.q.hv.2]
     ·linarith only[high.eq,ge8,h.q.he.1,ut,y,g,h.bi,high.w2,h.q.hv.2,A,pp3,h.q.hv.1,h.q.hc,h.q.hL,h.q.hX,high.w5,lev]
     ·linarith only[g,h.q.he.1,h.q.hv.2,h.q.hc,A,um,y,ge8,h.q.hX,h.q.hi,h.q.hL,h.bi,high.eq,lm,h.q.ha,lev,pp3]
     ·linarith only[high.eq,pp1,h.q.hX,h.q.he.1,pp3,lm,y,h.q.hL,g,h.q.hv.2,ge8,h.bi,um,h.q.hc,A,h.q.hv.1,lev]
     ·linarith only[h.q.hL,h.q.he.1,um,g,h.q.hc,ge8,h.q.hv.2,h.bi,lm,h.q.hv.1,pp1,high.eq,A,h.q.hX,y,pp3,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[high.eq,h.q.hv.1,h.q.he.1,cg,h.q.hi,h.pay.pos,h.q.hX,h.q.ha,g,y,h.b0,high.w2,A,h.so,ut,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.pay.pos,cm,A,high.w2,h.q.hv.1,h.q.he.1,h.q.ha,h.q.hL,y,um,h.q.hi,h.q.hX,h.so,g,h.b0,high.eq,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[um,h.b0,h.q.ha,high.w2,h.pay.pos,h.q.hv.1,h.q.hi,h.q.he.1,g,A,y,h.so,cg,high.eq,h.q.hX,h.q.hL,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
