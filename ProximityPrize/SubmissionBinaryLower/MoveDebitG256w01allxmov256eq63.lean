import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG256w01allxmov256eq:Rules53 .g 256 ⟨815346037964,770484582708,-723657617097,173044901616,424884570578,-597929471092,-125288444939,0,35775060167,878577002708,10878441293,116299141087,-226255487307,0,22403375772,14225216961,10440703727⟩:=by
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
   linarith only[h.bi,l,h.q.hr,x,h.q.hi,h.q.hc,t,h.pay.pos,ezr,y,ue,erz,A,re]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[t,um,lev,y,h.bi,h.q.he.1,h.q.hL,h.q.hv.1,h.pay.pos,erz,h.q.hr,h.q.hX,h.q.ha,h.q.hc,h.q.hi,pp1]
   ·linarith only[rb,h.q.hX,A,h.q.hL,h.limit,um,h.bi,pp1,re,h.q.hi,h.q.he.2,y,h.q.hc,h.q.hv.2,t,lev]
   ·linarith only[pp3,h.limit,h.bi,t,h.q.hv.1,erz,h.q.he.1,h.q.hi,ezr,h.q.hX,A,h.q.hc,y,h.q.hL,ut,lev]
   ·linarith only[t,h.limit,ezr,erz,h.q.he.2,pp3,h.q.hr,h.q.hX,h.q.hc,h.q.hL,h.q.hi,A,h.bi,h.q.hv.2,y,lev]
   ·linarith only[A,h.q.hv.1,pp3,erz,h.q.hc,av,h.q.hv.2,y,ut,ez,h.bi,h.q.hL,az,t,lev,h.q.hX]
   ·rcases step53 k (72) with cut0|cut0
    ·linarith only[h.q.hX,un,h.q.hL,A,pp3,t,h.q.hc,ezr,re,h.limit,y,h.q.hi,h.bi,ez,cut0,lev]
    ·linarith only[ezr,h.q.hX,h.q.hv.2,h.q.hi,ez,t,pp0,rb,h.q.hL,h.bi,h.q.hc,cut0,y,lev,ut]
   ·linarith only[h.q.he.2,t,ezr,erz,y,A,h.q.hv.2,h.q.hc,pp3,h.q.hi,h.q.hX,h.q.ha,h.bi,h.limit,lev,h.q.hL]
  ·linarith only[um,A,h.q.hr,h.q.hv.2,h.bi,h.q.he.2,h.q.hX,erz,h.q.hc,rb,y,h.q.hv.1,t,h.q.hL,lev]
  ·linarith only[rb,h.q.hc,t,h.bi,h.q.hv.1,y,h.q.hv.2,h.q.hL,erz,h.q.hr,um,h.q.hX,A,h.q.he.2,lev]
  ·linarith only[A,h.q.hv.2,y,h.q.hL,h.b0,h.q.hX,h.pay.pos,um,h.q.hi,h.so,h.q.he.2,kwz,t,h.q.hc,lev]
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
   ·linarith only[hg,h.q.he.1,um,h.pay.pos,h.q.hi,A,h.q.hc,h.q.hv.2,h.q.hK,y,s0,h.bi,h.q.hL,h.q.hX,h.so,lev]
   ·linarith only[um,h.pay.pos,h.q.ha,h.q.hc,h.q.hi,hg,h.q.hL,s0,h.b0,h.q.hX,h.q.hv.1,t,y,ie,A,h.so,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,h.pay.pos,h.q.he.1,h.q.hX,t,A,h.q.hL,s0,h.q.hc,y,um,hg,h.q.hi,h.b0,h.so,lev]
   ·linarith only[um,s0,h.b0,h.q.hc,t,A,h.q.hX,h.pay.pos,h.q.hL,h.q.hi,ie,y,h.so,hg,h.q.hv.1,h.q.ha,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.pay.pos,hg,h.q.hX,A,y,h.q.hi,h.q.hL,t,h.so,h.q.he.1,h.q.hc,s0,h.b0,um,h.q.hv.2,lev]
   ·linarith only[um,h.q.hv.2,s0,gr,y,h.q.hX,A,h.q.hL,h.q.hc,h.b0,h.so,hg,h.pay.pos,h.q.hi,h.q.ha,h.q.he.1,lev]
  ·rcases hf with s0|s0
   ·linarith only[hw,h.bi,h.q.hX,um,h.q.hi,y,h.q.hL,t,h.q.hv.2,h.q.he.1,h.pay.floor,hg,A,h.q.ha,h.q.hc,lev,s0]
   ·linarith only[hw,um,h.q.he.1,h.q.hX,hg,t,h.q.hL,A,h.q.hi,y,h.q.hv.2,gr,h.bi,h.q.hc,h.q.ha,h.pay.floor,lev]
  ·rcases hf with s0|s0
   ·linarith only[um,h.q.hv.2,t,A,h.q.hc,h.q.hX,h.bi,h.pay.floor,h.q.hL,hw,h.q.ha,s0,h.q.hi,y,hg,h.q.he.1,lev]
   ·linarith only[h.q.hc,um,h.q.ha,y,h.pay.floor,h.q.hL,h.bi,h.q.hi,hg,gr,h.q.hX,h.q.he.1,t,A,hw,h.q.hv.2,lev]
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
    ·linarith only[lmu,t,h.q.hi,s0,y,xmu,h.b0,hg,hk,h.q.hv.2,h.so,h.q.he.1,h.q.ha,h.q.hc,h.pay.pos,A,um,lev]
    ·linarith only[y,hk,h.q.hi,hg,h.q.he.1,h.q.hc,h.q.hv.2,h.b0,lmu,A,s0,xmu,um,h.so,h.pay.pos,t,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hv.2,y,xmu,hg,h.q.hc,h.q.hi,h.pay.pos,h.q.ha,t,A,h.b0,um,h.so,l,h.q.he.1,s0,hk,lev]
    ·linarith only[h.q.hv.2,hg,l,h.so,h.pay.pos,h.q.hc,h.b0,y,A,t,um,xmu,s0,hk,h.q.hi,h.q.he.1,lev]
   ·rcases nu with s0|s0
    ·linarith only[hg,s0,h.q.ha,um,A,h.pay.pos,lmu,y,t,h.b0,h.so,xmu,h.q.hv.2,hk,h.q.hi,h.q.hc,h.q.he.1,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[hg,h.q.hc,t,y,um,h.q.he.1,h.b0,xmu,s1,h.so,lmu,h.pay.pos,A,hk,h.q.hi,s0,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[s0,h.pay.pos,xmu,h.b0,A,s1,t,s16,s15,h.q.hi,y,h.so,hg,hk,h.q.hc,lmu,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[uk,s0,h.pay.pos,h.q.hc,h.b0,l,g,h.q.he.1,x,ut,h.q.hr,hk,h.q.hi,h.so,y,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.q.hi,l,h.so,g,s06,A,h.q.hc,x,s07,y,s0,h.b0,h.pay.pos,hk,s05,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.ha,av,xmu,ut,h.b0,h.so,hk,g,lmu,hL,h.pay.pos,h.q.hi,ie,s0,y,h.q.hv.1,cm,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[y,h.q.hv.2,cm,h.b0,xmu,h.q.hi,A,g,lmu,h.pay.pos,um,h.so,hk,s0,s1,h.q.he.1,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[um,s21,h.q.hi,h.q.hv.2,h.so,h.pay.pos,h.q.hr,g,hk,y,xmu,s1,s0,h.q.he.1,h.b0,A,lev]
     ·linarith only[s2,h.so,h.q.hi,cm,y,um,s1,h.q.hv.2,h.b0,A,s0,h.q.hr,h.q.he.1,xmu,hk,h.pay.pos,lev]
     ·linarith only[s1,h.q.hi,s0,s21,h.b0,h.q.hv.2,h.pay.pos,s2,h.q.he.1,h.so,um,y,hk,xmu,h.q.hr,A,lev]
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
   ·linarith only[h.so,h.b0,hw,high.eq,h.q.hv.1,h.q.hv.2,h.q.ha,hg,t,lev]
   ·linarith only[hg,h.q.ha,hw,h.q.hv.2,h.q.hv.1,high.eq,t,h.so,h.b0,lev]
   ·linarith only[h.q.hX,t,hg,h.q.hc,h.b0,A,l,ie,h.q.hv.1,h.q.ha,hw,um,h.so,h.pay.pos,high.eq,y,lev]
   ·linarith only[h.q.hX,h.b0,h.q.hc,h.pay.pos,h.q.hL,h.q.ha,h.q.hv.1,y,t,hg,ut,high.eq,av,h.q.hi,h.q.he.1,h.so,lev]
   ·linarith only[h.so,h.pay.pos,um,t,h.q.hc,high.eq,h.q.he.1,l,hg,y,h.b0,h.q.hv.2,h.q.hX,A,h.q.hi,h.q.ha,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with cut0|cut0
     ·linarith only[cut0,h.q.hv.1,la,hg,pp0,h.q.hc,h.q.hL,av,y,h.q.ha,h.b0,h.so,x,t,h.pay.pos,lev,high.eq]
     ·linarith only[pp0,h.pay.pos,g,h.q.hc,cut0,y,av,h.so,h.q.he.1,t,h.q.hL,x,h.q.hi,ie,h.b0,high.eq,lev]
    ·rcases splitGap53 h.q.hp (by decide) (89) with cut0|cut0
     ·linarith only[hg,h.q.hc,x,cut0,h.q.hv.1,high.eq,pp0,h.pay.pos,ut,h.q.hL,h.b0,t,la,lev,h.so,h.q.ha,y]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with cut1|cut1
      ·linarith only[cut0,g,y,ay,t,h.q.hL,h.bi,high.eq,x,h.q.he.1,cut1,h.pay.pos,h.q.hi,lev,pp0,ut,ie,h.q.hc]
      ·linarith only[hg,h.q.hL,h.so,h.q.hc,cut1,pp0,h.b0,h.q.hv.2,h.q.he.1,t,x,h.pay.pos,h.q.hi,ya,ut,lev,y,high.eq]
    ·linarith only[h.b0,um,y,x,h.so,t,h.q.hc,h.q.hL,h.q.hi,pp2,h.q.hv.1,A,hg,high.eq,h.q.he.2,h.pay.floor,lev]
    ·linarith only[h.q.he.1,pp3,h.q.hc,hg,h.q.hv.1,y,h.b0,h.q.hL,A,um,h.so,h.q.hv.2,pp1,high.eq,t,x,lev]
    ·linarith only[A,um,h.q.hc,y,h.q.hv.1,h.q.hv.2,h.so,h.q.he.1,hg,pp3,h.q.hL,pp1,h.b0,t,high.eq,x,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[high.w2,y,pp1,h.q.hc,h.q.he.1,h.q.hi,h.bi,lev,g,h.q.hX,h.pay.pos,high.eq,t,l,high.w5,h.q.hv.1,um]
     ·rcases splitGap53 h.q.hp (by decide) (85) with cut0|cut0
      ·linarith only[pp3,ut,s0,t,lm,l,pp0,g,lev,h.q.hc,high.eq,h.bi,cut0,h.q.ha,y,h.q.hX,ie]
      ·linarith only[ut,high.eq,h.q.he.1,s0,h.q.hi,l,pp0,h.q.hX,t,cut0,pp3,h.bi,g,y,h.q.hc,lm,lev]
     ·linarith only[s0,lm,pp1,g,h.q.hc,h.q.hX,h.q.hi,l,pp3,ut,high.eq,h.bi,y,h.q.ha,pp0,t,lev]
     ·linarith only[high.eq,lm,A,h.bi,um,g,h.q.hc,h.q.ha,l,h.q.he.1,h.q.hX,s0,pp3,y,t,h.q.hv.2,lev]
     ·linarith only[g,h.q.he.1,high.eq,A,um,lm,h.q.ha,pp3,t,l,s0,h.q.hc,h.q.hv.2,y,h.q.hX,h.bi,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[l,high.w2,h.q.hi,A,y,t,g,s0,s06,high.eq,lev,s01,h.q.hc,s05,h.bi,pp3,h.q.hX]
     ·linarith only[h.q.hi,s0,h.q.he.2,pp2,high.w2,s01]
     ·linarith only[high.w2,s06,pp1,s01,h.q.hv.2,s0]
     ·linarith only[s06,high.w2,pp1,s0,s01,h.q.hv.2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp1,h.q.hX,h.q.hL,high.w2,h.q.hi,h.q.he.1,high.w5,lev,h.pay.pos,y7,g,h.bi,high.eq,um,t,h.q.hc,h.q.hv.1]
     ·linarith only[pp0,high.w2,h.q.hX,h.bi,h.q.hv.1,h.q.hL,pp3,h.q.hc,high.eq,high.w5,t,h.q.he.1,ut,g,h.q.hi,y7,lev]
     ·linarith only[A,h.bi,high.eq,h.q.hX,g,h.q.hv.2,h.q.ha,y7,h.q.hL,lm,h.q.hi,pp3,h.q.hc,h.q.he.1,t,um,lev]
     ·linarith only[pp3,high.eq,lm,t,g,h.q.hL,h.q.hv.2,pp1,h.q.hX,h.q.hc,A,y,h.q.hv.1,h.bi,um,h.q.he.1,lev]
     ·linarith only[high.eq,h.q.hL,h.bi,lm,h.q.hc,h.q.hX,um,A,pp1,g,h.q.hv.2,pp3,t,h.q.hv.1,y,h.q.he.1,lev]
    ·linarith only[h.q.hc,h.q.hX,high.w2,g,um,high.eq,h.bi,ge8,y,h.q.he.1,ut,h.q.hi,h.q.hL,high.w5,h.q.hv.1,h.pay.floor,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[g,h.q.hX,h.q.hv.1,high.eq,h.q.he.1,h.q.hL,h.pay.pos,h.b0,h.q.hi,ut,h.q.ha,cg,av,h.so,y,lev,high.w2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[high.eq,h.q.he.1,A,h.pay.pos,h.b0,y,h.so,h.q.hX,h.q.hL,um,g,h.q.hi,h.q.hv.1,cm,high.w2,h.q.ha,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.he.1,h.pay.pos,high.eq,h.b0,h.q.hi,cg,h.q.hX,um,g,h.so,h.q.ha,high.w2,y,A,h.q.hv.1,h.q.hL,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
