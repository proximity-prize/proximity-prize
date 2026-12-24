import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitA64w00allxmov64eqc2:Rules53 .a 64 ⟨901237139105,540818613119,-696557852077,208715559620,366913750597,-133734606958,-8461396586,0,218670124671,242165479301,10472983803,190095134423,-333032393872,104961659844,17657061119,0,17493609974⟩:=by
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
   linarith only[h.bi,h.q.hi,h.q.he.1,h.so,h.q.hr,h.q.hK,h.q.hc,h.pay.pos,l,y,ezr,h.cz,un,A]
  ·linarith only[h.bi,h.pay.pos,l,h.q.he.1,qz,h.q.hr,h.q.hK,A,un,h.q.hi,y,ezr,h.q.hc,h.so]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[erz,t,h.q.hL,pp0,h.q.hv.2,h.q.hr,pp1,h.bi,um,h.q.hv.1,lev,h.cz,h.q.ha,y,h.q.hc,h.q.he.1]
   ·linarith only[h.q.hc,h.cz,h.q.hv.2,rb,re,h.q.hr,h.bi,A,h.q.hL,t,pp1,h.limit,y,um,h.q.hi,lev]
   ·linarith only[um,h.q.hc,y,h.cz,t,h.q.he.1,h.q.hr,h.limit,h.q.hv.2,erz,h.q.hL,pp3,h.q.hv.1,h.bi,A,lev]
   ·linarith only[erz,pp3,t,h.limit,h.bi,un,h.q.hv.2,av,h.cz,h.q.hL,h.q.he.1,h.q.hc,y,A,h.q.hi,lev]
   ·linarith only[ut,erz,h.q.hc,h.q.hv.1,y,h.q.he.1,h.q.hv.2,A,pp3,h.q.hL,h.q.ha,h.cz,az,t,h.bi,lev]
   ·linarith only[h.q.hc,rb,h.limit,h.q.hv.2,y,ezr,h.q.hi,A,h.bi,h.q.hL,h.cz,t,h.q.he.1,un,pp3,lev]
   ·linarith only[h.cz,h.q.hv.2,h.q.he.1,h.so,t,ezr,h.q.hc,h.q.hL,h.limit,h.q.hr,A,h.q.hi,y,pp3,lev,h.bi]
  ·linarith only[h.q.hc,rb,h.q.hv.2,A,h.bi,y,qz,h.q.he.1,erz,um,h.q.hv.1,h.q.hL,t,h.q.hr,lev]
  ·linarith only[erz,h.q.hc,um,h.q.hv.1,h.q.he.1,h.cz,A,h.q.hL,h.bi,y,h.q.hv.2,h.q.hr,t,rb,lev]
  ·linarith only[h.bi,kz,t,ut,y,h.q.he.1,kwz,A,h.q.hL,h.pay.pos,ez,h.q.hi,h.q.hc,lev,h.cz]
  ·linarith only[A,qz,h.q.hc,kwz,um,h.q.he.2,h.so,h.bi,h.q.hv.2,y,h.q.hi,t,h.pay.pos,h.q.hL,lev]
  ·linarith only[h.q.he.2,h.cz,h.q.hc,h.pay.pos,h.so,um,t,kwz,h.q.hL,y,h.bi,A,h.q.hi,h.q.hv.2,lev]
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
   ·linarith only[h.cz,h.so,s0,um,A,h.q.he.1,h.q.hi,h.q.hv.2,y,h.q.hc,h.pay.pos,h.q.hL,hg,h.q.hK,h.bi,lev]
   ·linarith only[h.so,h.q.hL,s0,y,h.bi,hg,t,h.q.hv.1,h.q.hc,A,h.b0,h.q.ha,um,h.cz,ie,h.pay.pos,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,h.pay.pos,h.q.hL,h.q.hv.2,h.so,A,s0,h.q.hc,ie,h.b0,um,hg,h.cz,t,h.bi,lev]
   ·linarith only[h.q.hc,h.bi,h.pay.pos,ie,h.q.hL,j,h.so,s0,h.cz,hg,h.q.ha,A,y,um,h.b0,h.q.hv.1,lev]
  ·rcases hf with s0|s0
   ·linarith only[s0,um,y,A,h.bi,t,h.q.hc,h.pay.pos,l,ie,h.b0,hg,h.q.he.2,h.cz,h.so,lev]
   ·linarith only[t,h.cz,A,h.q.ha,h.q.hc,l,s0,um,h.so,y,h.pay.pos,h.bi,h.q.he.1,h.q.hi,h.q.hv.2,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.cz,h.bi,h.q.hi,um,h.q.hK,h.q.he.1,h.so,y,h.pay.pos,h.q.hv.2,h.q.hL,A,s0,hg,h.q.hc,lev]
   ·linarith only[hg,h.q.hL,h.q.he.1,t,h.q.hi,h.bi,um,h.cz,h.pay.floor,h.so,A,h.q.ha,gr,y,h.q.hv.2,h.q.hc,lev]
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
    ·linarith only[y,h.q.hc,h.q.he.1,s0,h.pay.pos,h.cz,um,A,h.bi,hg,hk,h.q.hv.2,h.q.hi,t,h.so,lmu,h.q.ha,lev]
    ·linarith only[hg,h.so,h.bi,h.q.hi,hk,h.q.hv.2,um,t,y,h.q.hc,h.q.he.1,s0,h.pay.pos,lmu,h.cz,A,lev]
   ·rcases nu with s0|s0
    ·linarith only[hg,h.q.hv.2,h.q.he.1,um,A,s0,t,l,h.cz,h.q.hi,h.q.hc,y,hk,h.so,h.q.ha,h.pay.pos,h.bi,lev]
    ·linarith only[h.q.he.1,h.bi,t,h.q.hv.2,h.q.hc,h.pay.pos,h.q.hi,A,hg,hk,y,h.so,um,s0,h.cz,l,lev]
   ·rcases nu with s0|s0
    ·linarith only[lmu,t,h.pay.pos,um,y,hk,h.q.he.1,h.q.hv.2,h.q.hi,A,h.cz,h.q.ha,hg,h.bi,h.so,h.q.hc,s0,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[s1,A,h.bi,h.q.he.1,h.q.hr,hg,y,um,hk,h.pay.pos,h.cz,s0,h.q.hc,t,lmu,h.so,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[hk,h.cz,s1,s15,h.q.hc,h.bi,s0,s16,h.so,y,lmu,A,h.q.hv.2,hg,h.pay.pos,t,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.bi,l,h.q.hK,g,h.pay.pos,h.q.he.1,s0,h.q.hr,h.q.hi,h.cz,h.so,A,y,h.q.hc,ut,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s07,hk,h.pay.pos,s06,A,s0,y,l,h.q.hc,h.q.hi,h.cz,h.so,s05,g,h.bi,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.hv.2,cm,h.q.he.1,h.so,h.q.ha,A,s0,g,h.q.hi,hk,h.bi,h.cz,h.q.hr,ut,lmu,y,h.pay.pos,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[g,h.cz,h.so,h.bi,um,hk,A,h.q.hv.2,h.q.hi,h.q.he.1,h.pay.pos,cm,s1,lmu,s0,y,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[h.q.hv.2,h.cz,g,um,h.so,h.q.hK,s0,y,A,h.q.hi,h.q.he.1,s21,s1,h.bi,h.q.hr,h.pay.pos,lev]
     ·linarith only[h.cz,s1,re,A,hk,s0,h.so,ie,y,s2,ut,h.pay.pos,h.q.hi,h.bi,cm,h.q.hK,lev]
     ·linarith only[y,s0,ut,h.q.hv.2,cm,A,h.pay.pos,h.q.hK,h.q.he.1,h.bi,s1,h.q.hr,h.so,h.cz,s21,h.q.hi,lev]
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
   ·linarith only[hg,t,h.so,hw,h.q.ha,high.eq,h.b0,h.q.hv.2,h.q.hv.1,lev]
   ·linarith only[h.so,h.b0,h.q.hv.1,h.q.hv.2,t,hw,hg,high.eq,h.q.ha,lev]
   ·linarith only[h.bi,high.eq,um,h.q.ha,h.q.hv.1,t,A,y,l,hg,ie,hw,h.q.hc,h.so,h.cz,h.pay.pos,lev]
   ·linarith only[h.so,h.cz,hg,um,A,h.q.hv.2,h.q.hi,h.q.ha,y,h.q.hc,high.eq,h.q.hL,h.q.he.1,t,h.bi,h.pay.pos,lev]
   ·linarith only[h.bi,h.q.hv.2,h.q.hi,hg,y,high.eq,h.cz,um,h.pay.pos,l,h.q.hc,t,A,h.q.he.1,h.q.ha,h.so,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[y,h.q.ha,av,lev,h.q.hi,hg,h.q.hv.1,h.pay.pos,h.q.hc,t,pp0,h.q.hL,h.so,high.eq,h.bi,h.q.he.1,h.cz]
    ·rcases splitGap53 h.q.hp (by decide) (22) with cut0|cut0
     ·linarith only[t,h.pay.pos,h.q.hv.1,h.q.ha,y,A,ut,h.q.hc,la,h.q.hL,hg,cut0,h.cz,h.q.hi,h.b0,high.eq,lev]
     ·linarith only[g,h.pay.pos,h.so,h.cz,h.q.hL,A,h.q.hi,y,ut,h.q.hc,cut0,ie,h.q.he.1,lev,h.bi,t]
    ·linarith only[pp2,h.pay.pos,y,h.q.hL,t,h.so,high.eq,A,hg,h.q.hv.1,um,h.b0,h.cz,h.q.hi,h.q.he.2,h.q.hc,lev]
    ·linarith only[hg,h.so,h.q.hv.1,h.b0,h.q.hL,um,pp1,y,h.q.he.1,A,h.q.hv.2,high.eq,h.cz,t,pp3,lev,h.q.hc]
    ·linarith only[t,high.eq,pp3,A,pp1,h.q.hv.2,h.q.he.1,h.q.hL,um,h.cz,h.so,h.q.hv.1,h.q.hc,h.b0,hg,lev,y]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.bi,h.q.hv.1,high.w5,h.q.he.1,g,t,h.q.hc,y,l,h.q.hv.2,high.w2,lev,h.cz,pp0,um,pp1,high.eq]
     ·linarith only[high.eq,l,ie,ut,t,h.cz,h.bi,h.q.he.1,h.q.hc,lm,g,A,h.q.hv.1,pp3,y,high.w2,lev]
     ·linarith only[y,ut,s0,high.eq,l,g,pp3,h.q.hc,lm,A,h.bi,h.q.he.2,t,h.q.ha,pp1,h.cz,lev]
     ·linarith only[h.bi,y,pp3,lm,um,h.q.hc,h.q.he.1,h.q.hv.2,l,high.eq,g,h.cz,A,h.q.ha,t,s0,lev]
     ·linarith only[h.q.hv.2,um,pp3,lm,A,h.q.hc,t,s0,h.q.he.1,l,g,high.eq,y,h.bi,h.cz,h.q.ha,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[s01,s06,h.q.hv.2,high.eq,s05,h.q.hc,pp3,lev,g,h.cz,A,t,y,l,high.w2,s0,h.bi]
     ·linarith only[high.w2,s0,pp2,s01,h.q.hi,h.q.he.2]
     ·linarith only[s0,pp1,s01,high.w2,h.q.hv.2,s06]
     ·linarith only[pp1,s06,s01,h.q.hv.2,high.w2,s0]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hv.1,h.q.hL,h.cz,g,h.q.ha,high.w2,um,h.q.hv.2,y,t,h.pay.floor,A,lev,high.eq,h.q.he.1,h.bi]
    ·linarith only[h.q.ha,h.q.he.1,high.w2,ge8,um,g,h.bi,h.q.hc,high.eq,y,h.q.hL,h.q.hv.2,A,h.pay.floor,h.cz,lev,h.q.hv.1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.cz,g,y,cg,um,h.pay.pos,h.q.hL,h.q.hv.1,high.w2,h.so,h.q.hi,high.eq,A,h.q.he.1,h.bi,h.q.ha,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[high.eq,h.cz,cm,h.pay.pos,h.q.hL,h.q.hv.1,h.q.he.1,h.q.ha,h.q.hi,h.so,g,high.w2,A,h.bi,um,lev,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g,A,um,y,h.q.he.1,h.bi,h.cz,h.so,h.q.hv.1,h.q.hi,h.pay.pos,cg,h.q.hL,high.w2,h.q.ha,high.eq,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
