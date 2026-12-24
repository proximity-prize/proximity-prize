import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitA64w00allxmov64eqc5:Rules53 .a 64 ⟨5000000002560,4071375376718,-4504554589487,1927943326274,1794179047521,-3722122372694,-739322438560,0,239525563539,0,21820789770,175809434864,-1339578696143,545209987122,112965026918,166437721493,27745962838⟩:=by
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
   linarith only[ut,t,h.bi,h.pay.pos,h.so,l,re,h.q.hc,h.q.hi,erz,ezr,h.cz,h.q.hv.1,x,y]
  ·linarith only[h.q.hc,h.q.he.2,x,l,qz,re,h.q.hK,A,y,h.q.hi,um,h.pay.pos,h.bi,h.q.hv.2,lev,h.so]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.hL,lev,y,h.q.hX,h.q.hv.1,pp1,h.q.hc,t,h.q.ha,h.pay.pos,h.cz,erz,h.q.he.2,h.q.hi,h.bi,um,h.q.hr]
   ·linarith only[h.q.he.2,A,h.q.hX,y,pp1,h.limit,h.q.hL,um,h.bi,h.cz,rb,re,h.q.hi,t,h.q.hc,h.q.hv.2,lev]
   ·linarith only[h.q.hL,pp3,h.bi,erz,h.q.hv.1,t,h.q.hi,h.q.hr,h.cz,h.q.hX,um,A,h.limit,y,h.q.hc,re,lev]
   ·linarith only[h.limit,erz,pp3,h.cz,h.q.hL,re,h.q.hX,h.q.hi,pp0,h.q.hv.1,h.bi,y,h.q.he.2,h.q.hc,ut,t,lev]
   ·linarith only[h.q.he.2,h.bi,h.q.hc,pp3,A,y,h.q.hi,t,h.cz,h.q.hX,h.q.hv.1,erz,h.q.ha,um,h.q.hL,re,lev]
   ·linarith only[ut,h.q.hL,h.limit,h.cz,h.q.hi,re,h.q.hv.1,h.bi,pp3,h.q.hX,pp0,t,ez,erz,y,h.q.hc,lev]
   ·linarith only[erz,h.cz,h.limit,pp3,re,h.q.hv.2,pp0,h.q.hc,h.q.he.2,t,h.q.hi,ut,h.bi,y,h.q.hX,h.q.hL,lev]
  ·linarith only[h.bi,um,y,h.q.hr,A,rb,h.q.hc,h.q.hX,h.so,h.q.hv.1,erz,h.q.hL,qz,t,h.q.he.2,lev]
  ·linarith only[y,h.bi,h.cz,h.q.he.2,um,h.q.hv.1,erz,A,t,h.q.hr,h.q.hX,h.q.hc,h.so,rb,h.q.hL,lev]
  ·linarith only[h.q.he.2,h.so,t,uk,h.q.hi,y,ut,x,h.pay.pos,h.bi,h.q.hc,ez,h.cz,kwz,h.q.hL,lev]
  ·linarith only[h.pay.pos,h.q.he.2,h.q.hc,t,h.so,y,h.bi,h.q.hi,kwz,qz,h.q.hL,um,A,h.q.hX,h.q.hv.2,lev]
  ·linarith only[h.q.hL,h.q.hv.2,h.cz,h.q.he.2,h.q.hX,y,um,t,A,h.q.hi,h.q.hc,h.bi,kwz,h.so,h.pay.pos,lev]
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
   ·linarith only[h.q.hL,um,y,h.so,h.q.hX,h.pay.pos,hg,h.cz,h.q.hi,h.q.he.2,h.q.hK,h.q.hv.2,h.bi,s0,A,h.q.hc,lev]
   ·linarith only[h.q.he.2,s0,h.q.hi,h.cz,h.q.hX,A,y,h.pay.pos,h.so,h.q.hv.1,t,h.q.hc,hg,h.q.ha,h.b0,h.q.hL,um,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.b0,s0,y,h.q.he.2,h.cz,h.pay.pos,t,hg,h.q.hc,h.q.hL,h.so,h.q.hX,A,h.q.hv.2,h.bi,um,lev]
   ·linarith only[y,h.q.hi,h.q.hX,h.q.hv.1,h.b0,h.q.he.2,h.so,j,h.q.hc,h.cz,h.pay.pos,hg,s0,um,h.q.hL,A,h.q.ha,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.so,um,l,A,h.q.he.2,y,h.b0,hg,h.q.hX,h.q.hv.2,h.bi,h.q.hc,s0,t,h.cz,h.pay.pos,lev]
   ·linarith only[h.b0,y,h.so,h.q.he.2,h.cz,h.q.hi,l,s0,gr,h.q.hX,h.q.ha,h.q.hc,A,um,hg,h.pay.pos,t,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.bi,A,um,h.q.hX,h.so,h.cz,y,s0,h.q.hi,hg,h.q.hc,h.q.hK,h.q.hv.2,h.pay.pos,h.q.hL,h.q.he.2,lev]
   ·linarith only[h.cz,h.q.hv.2,y,h.q.hX,h.q.ha,h.pay.floor,h.q.hc,h.q.hi,t,h.q.hL,A,h.so,hg,h.b0,gr,h.q.he.2,um,lev]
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
    ·linarith only[lmu,h.cz,h.pay.pos,hg,h.q.hv.1,h.q.hi,h.q.he.2,t,um,xmu,A,h.q.ha,h.so,s0,y,h.b0,h.q.hc,hk,lev]
    ·linarith only[h.q.hc,h.q.hv.2,h.cz,h.so,um,y,h.bi,h.q.he.2,lmu,s0,A,hk,h.pay.pos,t,h.q.hi,xmu,hg,lev]
   ·rcases nu with s0|s0
    ·linarith only[t,y,h.q.hi,s0,h.q.he.2,xmu,h.cz,h.b0,um,h.q.hc,hg,hk,h.q.ha,l,h.so,h.q.hv.1,A,h.pay.pos,lev]
    ·linarith only[h.pay.pos,h.q.hv.2,h.q.hi,t,h.q.hc,hg,A,h.q.he.2,h.bi,um,h.cz,l,y,s0,hk,h.so,xmu,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.pay.pos,y,s0,h.q.hi,h.cz,lmu,h.so,h.q.ha,hk,h.q.hv.1,hg,h.q.hc,h.b0,xmu,um,t,h.q.he.2,A,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.pay.pos,s1,A,h.q.he.2,h.cz,t,s0,h.so,y,hg,lmu,hk,h.bi,um,h.q.hi,xmu,h.q.hc,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[t,h.cz,s15,h.b0,h.bi,lmu,y,A,h.q.he.2,s0,h.q.hc,s1,hg,h.pay.pos,hk,xmu,h.so,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hi,ue,y,l,h.cz,h.bi,ut,g,h.so,h.pay.pos,re,x,hk,h.q.he.2,s0,h.q.hc,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s05,s07,h.q.he.2,g,h.pay.pos,h.q.hc,h.cz,h.q.hi,l,A,y,s0,h.bi,h.so,hk,x,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[ut,h.q.he.2,h.q.ha,h.q.hi,h.b0,cm,h.pay.pos,y,hk,s0,h.cz,h.q.hv.1,lmu,av,xmu,hL,g,h.so,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.q.hv.2,xmu,um,s1,h.cz,g,cm,h.bi,h.q.hi,h.so,hk,s0,lmu,A,h.q.he.2,h.pay.pos,y,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[s21,re,y,hk,h.q.hi,ue,A,h.so,h.pay.pos,s11,s1,h.bi,xmu,rv,h.q.he.2,h.cz,g,lev]
     ·linarith only[s2,hk,h.q.he.2,y,h.cz,h.so,re,h.bi,s1,ue,h.pay.pos,cm,xmu,h.q.hi,rv,s11,A,lev]
     ·linarith only[s0,h.q.hi,h.q.hv.2,s1,um,h.bi,h.so,xmu,s2,re,h.cz,A,h.pay.pos,h.q.hK,y,h.q.he.2,s21,lev]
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
   ·linarith only[high.eq,h.q.ha,hg,h.q.hv.2,h.q.hv.1,h.b0,t,h.so,hw,lev]
   ·linarith only[high.eq,hw,h.q.ha,h.b0,t,h.q.hv.2,h.q.hv.1,h.so,hg,lev]
   ·linarith only[h.q.hc,um,h.q.hv.1,h.q.ha,h.cz,h.q.hX,h.pay.pos,y,t,A,l,hw,h.q.he.2,high.eq,h.so,h.b0,hg,lev]
   ·linarith only[h.so,h.q.he.2,h.q.hX,h.cz,high.eq,y,t,A,h.q.ha,h.q.hv.1,hg,h.q.hi,h.q.hc,um,h.q.hL,h.b0,h.pay.pos,lev]
   ·linarith only[h.q.hc,h.q.hX,hg,um,h.q.he.2,h.q.hi,y,high.eq,l,h.pay.pos,A,t,h.q.hv.1,h.cz,h.so,h.q.ha,h.b0,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.pay.pos,h.so,h.q.he.2,h.b0,x,h.q.hL,h.q.hc,y,lev,t,av,hg,la,pp0,high.eq,h.q.hi,h.q.hv.1,h.cz]
    ·linarith only[h.q.he.2,h.cz,h.q.hv.1,h.q.hi,hg,la,y,pp0,h.b0,h.pay.pos,h.so,x,high.eq,ut,h.q.hc,t,lev,h.q.hL]
    ·linarith only[h.so,y,h.q.hc,t,x,h.q.hL,h.b0,h.q.hi,h.pay.pos,h.q.hv.1,A,high.eq,pp2,h.cz,h.q.he.2,lev,hg,um]
    ·linarith only[high.eq,y,h.cz,h.q.hv.2,h.q.he.1,h.so,t,h.q.hv.1,h.q.hL,hg,h.b0,um,pp3,x,A,h.q.hc,pp1,lev]
    ·linarith only[t,hg,pp3,h.b0,h.q.hv.1,pp1,h.q.hc,h.q.hv.2,x,h.q.he.1,h.so,h.cz,um,h.q.hL,y,high.eq,lev,A]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.ha,y,h.q.hX,h.bi,h.cz,s0,l,lev,high.eq,h.q.he.2,h.q.hc,h.pay.pos,t,h.q.hi,g,av,pp1,lm]
     ·linarith only[y,pp3,pp0,h.q.he.2,t,h.q.ha,high.eq,h.bi,lm,s0,h.q.hi,h.cz,g,h.q.hX,h.q.hc,l,ut,lev]
     ·linarith only[h.bi,lm,h.q.ha,h.q.he.2,g,t,high.eq,h.q.hc,ut,l,y,pp3,h.cz,h.q.hX,s0,h.q.hi,lev,pp0]
     ·linarith only[h.q.ha,h.cz,g,h.q.hc,A,high.eq,h.q.he.2,h.q.hv.2,s0,y,um,l,t,pp3,h.bi,h.q.hX,lm,lev]
     ·linarith only[h.q.he.2,h.q.hX,h.bi,g,h.cz,y,t,lm,h.q.hv.2,um,high.eq,pp3,l,h.q.hc,A,s0,h.q.ha,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[h.q.hX,g,pp3,h.q.hi,h.cz,y,l,h.q.he.2,h.bi,s0,lev,t,s01,high.w2,h.q.hc,A,high.eq,s05]
     ·linarith only[h.q.hi,s0,s01,high.w2,h.q.he.2,pp2]
     ·linarith only[high.w2,s0,pp1,h.q.hv.2,s06,s01]
     ·linarith only[pp1,s01,high.w2,h.q.hv.2,s06,s0]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.cz,um,high.eq,g,h.bi,h.q.hL,h.q.hi,high.w2,h.q.he.2,h.q.hX,high.w5,t,lev,h.q.hc,ut,y,h.q.hv.1,h.pay.floor]
    ·linarith only[h.so,y,h.q.hL,h.q.he.2,high.eq,um,h.q.hc,h.bi,h.pay.floor,A,high.w2,h.q.hi,g,h.q.hX,ge8,h.q.hv.1,lev,h.cz]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.ha,A,g,high.eq,h.cz,h.q.hX,h.b0,h.pay.pos,h.q.he.2,y,h.q.hv.1,h.q.hi,cg,high.w2,um,lev,h.q.hL,h.so]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[high.w2,h.q.he.2,h.b0,h.q.hv.1,h.pay.pos,h.so,um,h.q.ha,g,y,h.q.hX,h.q.hL,A,h.cz,cm,h.q.hi,high.eq,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.pay.pos,high.w2,h.q.he.2,h.cz,g,h.so,h.q.hL,cg,y,A,high.eq,h.q.ha,um,h.q.hi,h.q.hv.1,h.q.hX,h.b0,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
