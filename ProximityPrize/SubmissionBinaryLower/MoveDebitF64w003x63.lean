import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitF64w003x:Rules53 .f 64 ⟨769137603554,676517228482,-729185737386,184260774351,418217740160,-602478513409,-69217345801,0,130581199725,514538680236,10961151154,89923286087,-285188380588,0,16888261981,0,7254511096⟩:=by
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
   linarith only[h.bi,y,h.q.hc,t,l,ut,ezr,erz,h.pay.pos,h.q.hr,h.q.hi,re,A]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.hr,t,h.q.ha,pp1,y,h.q.he.2,erz,lev,h.q.hv.1,h.q.hL,h.bi,h.q.hc,um,h.pay.pos,h.q.hi]
   ·linarith only[h.q.hv.2,t,h.q.hL,um,re,A,h.bi,h.limit,h.q.he.2,y,h.q.hc,rb,pp1,h.q.hi,lev]
   ·linarith only[h.bi,um,erz,A,h.q.hi,t,h.q.he.1,h.q.hr,pp3,h.q.hv.1,y,h.q.hL,h.q.hc,h.limit,lev]
   ·linarith only[pp3,erz,h.q.hL,h.limit,t,h.q.hv.2,y,h.q.hi,h.bi,h.q.hc,ut,pp0,re,h.q.he.2,lev]
   ·linarith only[h.q.hv.2,h.bi,y,ut,h.q.hv.1,h.q.ha,t,h.q.he.2,pp0,h.q.hc,erz,az,pp3,lev,h.q.hL]
   ·linarith only[t,A,ezr,un,h.limit,y,h.q.hL,h.bi,h.q.hc,h.q.hi,rb,ez,h.q.he.2,pp3,lev]
   ·linarith only[h.q.hL,ezr,A,h.limit,erz,y,re,t,h.bi,h.q.hi,h.q.hv.2,pp3,h.q.hc,h.q.he.2,lev]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[pp1,low,ez,h.so,pp0,h.q.hi,uk,h.q.hL,kwz,h.pay.pos,y,av,h.bi,lev,h.q.hc]
   ·rcases splitGap53 h.q.hp (by decide) (7) with cut0|cut0
    ·linarith only[low,ez,kwz,cut0,lev,h.q.hv.1]
    ·linarith only[y,h.q.hL,ut,h.q.hc,h.so,h.pay.pos,h.bi,ez,h.q.he.2,lev,h.q.hi,kwz,cut0,pp0]
   ·linarith only[h.q.hi,h.bi,h.q.hL,A,h.q.he.2,pp1,y,h.q.hc,h.pay.pos,h.q.hv.2,um,low,lev,h.so,pp2]
   ·linarith only[h.pay.pos,h.q.hv.2,um,pp2,pp1,h.q.he.2,y,low,A,h.q.hc,h.q.hL,h.q.hi,h.so,lev,h.bi]
   ·linarith only[y,h.q.hc,pp1,h.bi,h.q.hi,h.q.he.2,h.so,A,pp2,h.q.hv.2,h.pay.pos,um,h.q.hL,low,lev]
   ·linarith only[h.q.hv.2,pp3,h.b0,y,h.q.he.2,h.so,h.q.hL,low,A,h.q.hc,pp2,h.q.ha,pp1,lev,um]
   ·linarith only[pp1,h.q.hc,h.so,pp3,h.q.ha,h.q.hv.2,h.q.he.2,pp2,y,low,um,A,h.q.hL,h.b0,lev]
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
   ·linarith only[y,t,h.q.hi,x,A,h.q.he.2,h.so,h.q.hL,hg,um,h.pay.pos,h.q.hv.2,h.q.ha,h.q.hc,h.b0,lev]
   ·linarith only[h.q.hc,h.q.hL,um,h.q.hv.2,t,x,h.q.hi,y,h.q.he.2,h.bi,A,h.so,hg,h.pay.pos,lev]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·linarith only[t,s0,hg,h.q.he.2,h.pay.pos,h.bi,h.so,um,y,h.q.hv.2,h.q.hL,h.b0,A,h.q.hc,lev]
    ·linarith only[y,h.q.he.2,h.q.hL,h.q.hv.2,h.q.ha,h.pay.pos,a1,h.so,s0,um,h.q.hi,h.q.hc,hg,A,h.b0,lev]
   ·rcases hf with s0|s0
    ·linarith only[h.pay.pos,A,h.b0,l,y,h.so,um,a1,hg,h.q.hv.2,h.q.hc,h.bi,s0,h.q.he.2,lev]
    ·linarith only[h.pay.pos,gr,hg,s0,h.q.ha,um,h.q.hi,l,y,h.so,h.q.hv.2,h.bi,h.q.hc,h.q.he.2,A,lev]
   ·rcases hf with s0|s0
    ·linarith only[a1,h.q.hc,h.so,h.q.he.2,A,h.q.hi,y,h.q.hL,h.bi,s0,hg,h.q.hv.2,um,h.pay.pos,lev]
    ·linarith only[um,y,gr,a1,hg,h.q.hc,h.q.ha,h.q.hL,h.q.hi,h.pay.floor,h.q.hv.2,hw,h.bi,A,h.q.he.2,lev]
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
    ·linarith only[y,h.q.he.2,h.q.ha,s0,h.so,hk,t,h.q.hi,h.q.hc,h.q.hv.2,hg,h.pay.pos,um,A,h.b0,lmu,lev]
    ·linarith only[t,h.q.he.2,A,hk,hg,h.q.hv.2,um,lmu,h.pay.pos,h.q.hc,y,h.so,h.q.hi,h.bi,s0,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.he.2,y,h.b0,h.q.hc,h.so,h.q.ha,h.pay.pos,l,h.q.hi,hg,hk,h.q.hv.2,A,s0,t,um,lev]
    ·linarith only[A,hk,h.bi,h.pay.pos,s0,l,h.q.hi,t,h.q.he.2,h.q.hv.2,um,y,h.q.hc,hg,h.so,lev]
   ·rcases nu with s0|s0
    ·linarith only[hg,h.q.he.2,um,y,h.q.ha,hk,h.q.hc,t,h.pay.pos,lmu,A,h.b0,s0,h.so,h.q.hi,h.q.hv.2,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[t,h.so,h.q.hc,y,um,h.bi,hk,s1,hg,lmu,A,h.q.hi,s0,h.pay.pos,h.q.he.2,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[s0,hk,h.pay.pos,t,h.q.hc,h.bi,s1,h.q.he.2,s15,lmu,y,h.b0,h.so,hg,A,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[s0,h.bi,g,h.q.hr,h.so,ut,h.q.hc,uk,h.q.hi,h.pay.pos,re,l,ur,y,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.q.hc,l,h.q.hi,g,s0,s05,h.so,h.q.he.2,h.pay.pos,h.bi,A,hk,y,s07,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.hi,cm,lmu,h.q.hv.2,h.so,h.q.hr,h.q.ha,ut,h.pay.pos,h.b0,h.q.he.2,s0,g,av,hk,y,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[cm,A,h.bi,h.q.hi,y,s1,h.pay.pos,h.so,h.q.he.2,g,h.q.hv.2,hk,s0,um,lmu,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[y,um,h.pay.pos,h.bi,h.q.hr,s1,h.q.hv.2,h.q.hi,s21,h.so,A,g,s0,h.q.hK,re,lev]
     ·linarith only[h.pay.pos,ue,s2,hk,cm,s0,h.so,h.q.hi,ie,y,ut,re,s1,h.bi,rv,lev]
     ·linarith only[h.q.hi,ut,y,s1,h.pay.pos,h.so,s21,re,h.q.hv.2,h.bi,cm,s0,h.q.hK,uv,h.q.hr,lev]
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
   ·linarith only[t,h.b0,hg,h.q.hv.1,h.q.ha,h.so,high.eq,hw,h.q.hv.2,lev]
   ·linarith only[h.q.hv.1,high.eq,t,hg,hw,h.q.ha,h.q.hv.2,h.b0,h.so,lev]
   ·linarith only[hw,y,h.pay.pos,h.q.ha,A,t,hg,h.q.hv.1,h.q.he.2,high.eq,um,h.q.hc,l,h.b0,h.so,lev]
   ·linarith only[h.pay.pos,h.b0,h.so,hg,y,high.eq,t,h.q.hc,h.q.he.2,h.q.ha,ut,h.q.hL,h.q.hv.2,um,h.q.hi,lev]
   ·linarith only[h.so,y,h.b0,h.pay.pos,h.q.ha,t,h.q.hv.2,h.q.hc,um,hg,l,h.q.he.2,h.q.hi,A,high.eq,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.b0,hg,y,lev,h.so,h.q.hL,high.eq,h.q.hi,h.q.hc,pp0,h.q.ha,t,h.pay.pos,h.q.hv.1,h.q.he.2,av]
    ·rcases splitGap53 h.q.hp (by decide) (22) with cut0|cut0
     ·linarith only[h.q.ha,cut0,high.eq,h.pay.pos,ut,t,hg,y,lev,h.q.hL,h.q.hc,h.q.hi,pp0,h.q.hv.1,h.b0,la]
     ·linarith only[h.q.hL,t,pp0,h.q.he.1,h.q.hi,cut0,h.q.hc,y,h.so,h.bi,ut,g,h.q.hv.2,h.pay.pos,lev]
    ·linarith only[h.pay.pos,t,h.so,h.q.he.2,y,h.b0,A,h.q.hi,h.q.hv.1,um,h.q.hc,h.q.hL,pp2,high.eq,lev,hg]
    ·linarith only[h.so,h.q.hv.2,hg,y,h.q.he.1,h.b0,h.q.hL,um,h.q.hc,t,A,h.q.hv.1,pp3,high.eq,pp1,lev]
    ·linarith only[h.q.hc,high.eq,h.q.he.1,h.q.hL,pp1,h.so,um,t,A,pp3,h.q.hv.2,h.q.hv.1,y,h.b0,lev,hg]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[high.eq,h.q.hc,y,h.q.he.1,h.pay.pos,g,s0,h.q.ha,pp1,h.so,lev,t,lm,av,l,h.bi]
     ·linarith only[h.q.ha,high.eq,high.w2,g,h.q.hc,h.bi,h.q.hi,pp0,lm,t,l,h.q.hv.1,pp3,lev,y,ut]
     ·linarith only[l,h.q.he.2,h.q.hv.2,g,t,ut,h.q.hc,h.q.ha,s0,high.eq,h.bi,y,lm,pp0,pp3,lev]
     ·linarith only[h.q.he.1,A,um,s0,h.q.ha,pp3,h.q.hc,h.bi,l,y,high.eq,g,h.q.hv.2,lm,t,lev]
     ·linarith only[g,h.q.he.1,y,l,h.q.hv.2,h.q.hc,lm,pp3,h.q.ha,high.eq,A,h.bi,s0,um,t,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[s01,h.q.he.2,A,h.q.hc,high.eq,g,s05,h.q.hi,y,t,s0,l,lev,pp3,h.bi,high.w2]
     ·linarith only[pp2,s0,h.q.he.2,high.w2,s01,h.q.hi]
     ·linarith only[s0,high.w2,s06,h.q.hv.2,s01,pp1]
     ·linarith only[h.q.hv.2,s06,pp1,s01,s0,high.w2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[high.w5,high.w2,ut,h.pay.floor,h.q.he.2,h.q.hL,h.bi,h.q.hc,t,um,y,lev,h.q.hv.1,high.eq,g,h.q.hv.2]
    ·linarith only[y,h.q.he.2,h.bi,high.eq,um,high.w2,h.q.hv.1,g,h.q.hc,h.q.hL,h.pay.floor,h.so,ge8,h.q.hv.2,A,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.bi,high.w2,g,h.q.ha,h.q.hv.1,h.pay.pos,cg,um,h.q.hi,h.so,A,h.q.hL,h.q.he.2,y,high.eq,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[cm,high.w2,h.q.hv.1,h.q.hi,y,h.q.he.2,high.eq,h.q.hL,A,h.so,h.bi,h.q.ha,g,um,h.pay.pos,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hi,high.w2,h.q.he.2,h.so,um,y,h.q.hL,h.q.hv.1,g,h.pay.pos,h.q.ha,A,cg,h.bi,high.eq,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
