import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitA32w003x:Rules53 .a 32 ⟨51717987832,51717987832,-53897180859,22320652451,22203251524,-44523902873,-4627939109,0,14101301895,37329820517,0,22261951477,-21044622938,6775668924,1004350172,29350052,1129278154⟩:=by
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
   linarith only[h.cz,h.b0,h.so,h.q.hv.1,h.q.hi,h.q.hc,y,x,t,l,erz,ut,A,re]
  ·linarith only[h.q.hv.1,t,l,x,qz,re,A,ut,h.b0,y,h.q.hi,h.q.hc,erz,h.so]
  ·linarith only[h.q.hc,h.cz,A,h.q.hX,re,t,h.q.hr,ut,y,h.q.hi,h.q.hv.1,erz,h.q.hL,lev]
  ·linarith only[h.q.hc,h.q.hi,h.q.hL,erz,y,t,um,h.q.he.2,h.q.hX,h.q.hv.1,h.q.hr,qz,lev,A]
  ·linarith only[h.q.hr,um,t,h.q.hX,h.q.he.2,erz,h.cz,y,h.q.hv.1,A,h.q.hL,h.q.hi,h.q.hc,lev]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[y,h.q.hL,lev,h.q.hc,t,kwz,pp0,h.q.he.2,h.b0,uk,x,ez,h.q.hi,h.cz,h.so]
   ·rcases splitGap53 h.q.hp (by decide) (3) with cut0|cut0
    ·linarith only[kwz,t,lev,cut0,h.q.hv.1,ez]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with cut1|cut1
     ·rcases step53 e (0) with cut2|cut2
      ·linarith only[kz,t,lev,h.so,cut2,h.q.hL,h.q.hi,h.b0,h.q.hc,h.cz,y,cut0,x,ut,A]
      ·linarith only[cut2,ez,ay,y,ut,h.cz,x,pp1,A,h.q.hi,t,cut1,h.q.hL,h.q.hc,lev,cut0]
     ·rcases step53 e (0) with cut2|cut2
      ·linarith only[ut,y,x,h.q.hL,h.q.hc,h.b0,cut0,cut2,h.so,kz,h.q.hi,A,t,h.cz,lev]
      ·rcases step53 k (0) with cut3|cut3
       ·linarith only[cut2,lev,cut0,h.b0,cut3,h.q.hv.1,t,ez,h.so]
       ·linarith only[h.q.hi,h.q.hc,t,cut2,h.q.hL,y,ut,cut0,A,cut3,x,lev,ez,h.cz]
   ·linarith only[h.q.hi,h.b0,h.q.hL,h.q.hv.2,h.q.hc,t,y,h.so,h.q.hX,A,um,h.q.he.2,pp1,pp2,lev,h.cz]
   ·linarith only[h.b0,A,y,t,h.so,um,h.q.hX,h.q.hi,pp2,h.q.hv.2,h.q.he.2,h.cz,pp1,h.q.hL,h.q.hc,lev]
   ·linarith only[h.so,h.q.hX,h.q.hc,pp1,h.q.hv.2,h.q.he.2,pp2,t,um,y,h.q.hL,h.q.hi,h.b0,h.cz,A,lev]
   ·linarith only[h.q.hv.2,h.q.hX,h.b0,h.cz,A,pp1,h.so,y,pp2,h.q.hc,um,h.q.he.2,h.q.hi,h.q.hL,t,lev]
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.q.he.2,A,pp2,h.q.hX,h.so,t,pp1,h.q.hv.2,h.q.hc,y,um,h.cz,lev]
  ·linarith only[kwz,h.q.hX,h.q.hv.2,y,h.q.hi,t,qz,h.q.hc,A,h.so,h.q.hL,h.q.he.2,um,h.b0,lev]
  ·linarith only[h.q.hc,h.q.hv.2,kwz,h.q.hX,h.q.he.2,h.q.hi,h.q.hL,h.b0,A,h.cz,um,y,t,h.so,lev]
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
   ·linarith only[h.q.hL,h.q.hv.2,hg,h.q.hX,h.q.hK,h.q.hi,h.so,um,y,h.b0,h.q.hc,s0,h.q.he.2,A,h.cz,lev]
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.1,y,h.q.he.2,um,h.so,A,hg,t,h.b0,h.q.hc,h.q.ha,h.cz,s0,h.q.hL,lev]
  ·rcases hf with s0|s0
   ·linarith only[um,h.q.hv.2,h.cz,h.q.hX,h.q.hc,A,s0,h.q.he.2,h.so,h.q.hi,y,hg,t,h.q.hL,h.b0,lev]
   ·linarith only[h.q.he.2,y,A,h.cz,h.q.hc,j,hg,h.q.hX,h.b0,h.so,s0,h.q.hv.1,h.q.hL,um,h.q.hi,h.q.ha,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.he.2,s0,h.b0,h.q.hX,l,y,h.cz,hg,h.q.hi,um,h.q.hv.2,h.so,t,A,h.q.hc,lev]
   ·linarith only[gr,A,y,h.q.hv.2,h.so,h.q.he.2,l,ut,h.q.hi,h.q.hX,h.cz,h.q.hc,hg,t,h.b0,lev]
  ·rcases hf with s0|s0
   ·linarith only[A,h.q.hL,y,hg,s0,h.b0,h.q.hX,h.q.hv.2,h.q.hi,h.cz,h.q.hc,um,h.q.hK,h.so,h.q.he.2,lev]
   ·linarith only[h.cz,h.q.hi,h.q.hv.2,h.q.hc,h.b0,h.q.hL,t,um,hw,A,h.so,gr,h.q.he.2,h.q.hX,y,lev]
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
    ·linarith only[h.q.hc,um,h.q.hi,h.b0,y,h.cz,h.so,A,s0,hg,h.q.hv.1,h.q.ha,hk,lmu,xmu,t,h.q.he.2,lev]
    ·linarith only[hk,lmu,t,h.so,xmu,h.q.hc,hg,h.cz,um,h.q.hi,A,h.b0,h.q.he.2,y,s0,h.q.hv.2,lev]
   ·rcases nu with s0|s0
    ·linarith only[hk,y,xmu,um,h.q.he.2,hg,h.q.hi,h.so,h.b0,h.q.hv.1,A,l,h.cz,t,h.q.hc,s0,h.q.ha,lev]
    ·linarith only[h.so,s0,h.q.hi,h.cz,h.q.he.2,h.b0,h.q.hv.2,xmu,t,hg,h.q.hc,hk,y,A,l,um,lev]
   ·rcases nu with s0|s0
    ·linarith only[hg,lmu,h.b0,hk,h.so,h.q.hv.1,h.q.ha,s0,h.q.he.2,y,A,h.q.hi,h.q.hc,h.cz,um,xmu,t,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[xmu,A,h.cz,h.q.he.2,h.b0,hk,lmu,t,s0,h.q.hc,h.so,um,h.q.hr,y,hg,s1,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[hg,s17,s1,A,h.cz,s15,h.so,t,h.b0,s0,lmu,hk,h.q.hc,xmu,h.q.he.2,y,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hr,x,ut,h.q.hK,A,h.cz,h.so,h.q.hc,re,l,y,g,h.b0,h.q.hi,s0,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[A,h.q.hc,h.b0,s07,s05,h.q.hi,h.cz,h.q.he.2,g,y,h.so,s0,hk,l,x,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.b0,h.q.hv.2,h.q.hi,h.cz,cm,s0,g,h.q.ha,hk,A,xmu,h.so,y,lmu,h.q.he.2,ut,h.q.hr,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[um,xmu,h.so,y,lmu,h.q.hv.2,h.cz,hk,s1,A,cm,s0,h.q.he.2,h.q.hi,g,h.b0,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[xmu,h.cz,h.q.hv.2,re,g,h.q.hi,h.b0,s21,h.q.hK,um,s1,A,h.so,h.q.hr,y,s0,lev]
     ·linarith only[ie,xmu,cm,h.cz,h.b0,re,ut,s0,A,s2,s1,y,h.q.hi,hk,rv,h.so,lev]
     ·linarith only[s1,ut,s21,h.q.hr,xmu,cm,h.so,h.q.hv.2,s0,h.cz,re,h.q.hK,y,A,h.q.hi,h.b0,lev]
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
   ·linarith only[h.b0,high.eq,h.q.hv.2,hg,h.q.ha,h.so,hw,t,h.q.hv.1,lev]
   ·linarith only[hw,h.b0,h.q.hv.1,t,h.so,high.eq,hg,h.q.ha,h.q.hv.2,lev]
   ·linarith only[hg,l,h.cz,h.q.hc,h.q.ha,A,hw,high.eq,h.b0,h.q.hv.1,um,h.q.he.2,t,h.so,y,lev,h.q.hX]
   ·linarith only[y,h.b0,h.q.hi,hg,t,h.q.hL,high.eq,h.so,um,h.q.he.2,h.q.hv.1,h.q.hc,h.cz,h.q.ha,h.q.hX,A,lev]
   ·linarith only[h.b0,h.q.hc,A,h.q.ha,h.q.hv.1,t,um,h.q.hi,l,h.q.he.2,hg,high.eq,y,h.so,h.q.hX,h.cz,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.so,h.cz,h.q.hi,um,pp0,t,h.q.hv.1,high.eq,x,h.q.hc,y,h.b0,h.q.ha,h.q.he.2,lev,hg,h.q.hL]
    ·rcases splitGap53 h.q.hp (by decide) (11) with cut0|cut0
     ·rcases splitGap53 h.q.hp (by decide) (10) with cut1|cut1
      ·linarith only[h.q.hv.2,h.so,h.b0,high.eq,lev,h.q.hv.1,t,cut1,h.q.ha,hg,h.q.he.2]
      ·rcases step53 e (0) with cut2|cut2
       ·linarith only[cut0,hg,h.so,h.q.ha,t,h.q.hv.1,high.eq,lev,h.b0,ie,cut2]
       ·rcases step53 i (0) with cut3|cut3
        ·linarith only[x,h.q.hv.1,cut1,y,ut,high.eq,la,h.b0,t,h.q.hL,hg,A,cut3,lev,cut2,h.q.hc,h.cz]
        ·linarith only[y,um,h.b0,h.q.hL,A,g,t,cut3,h.q.hv.2,h.cz,x,cut1,cut2,h.q.hc,h.so,lev]
     ·linarith only[h.q.hc,h.b0,cut0,h.q.hv.2,h.cz,A,ut,h.q.he.1,t,y,h.q.hi,g,lev,h.q.hL,x,h.so]
    ·linarith only[h.q.hv.1,h.b0,x,t,h.q.hL,h.q.hi,h.q.he.2,pp2,h.so,um,y,h.q.hc,high.eq,hg,h.cz,A,lev]
    ·linarith only[h.q.hv.1,h.cz,h.b0,t,y,h.q.hv.2,um,A,pp1,h.q.hc,high.eq,h.so,h.q.hL,hg,h.q.he.1,x,lev]
    ·linarith only[A,hg,h.q.hv.2,h.b0,high.eq,h.q.he.1,x,h.q.hc,t,h.so,pp1,h.cz,h.q.hv.1,um,h.q.hL,lev,y]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[t,h.cz,high.w5,lev,h.q.hv.1,h.b0,y,high.w2,h.q.hi,pp0,h.q.hX,high.eq,g,l,h.so,av,h.q.hc]
     ·rcases splitGap53 h.q.hp (by decide) (10) with cut0|cut0
      ·linarith only[hg,high.eq,y,h.q.he.2,h.q.hX,h.q.ha,t,cut0,A,ut,lev,l,h.q.hc,h.cz,h.q.hv.1,high.w2]
      ·linarith only[h.q.hc,s0,t,h.q.hX,A,ut,h.q.hi,g,l,y,h.q.he.1,h.cz,high.eq,lev,cut0,pp1]
     ·rcases splitGap53 h.q.hp (by decide) (10) with cut0|cut0
      ·linarith only[high.eq,h.q.ha,pp1,h.q.he.2,high.w2,hg,lev,h.q.hv.1,cut0]
      ·linarith only[cut0,l,h.q.hi,A,s0,pp1,h.q.hc,h.cz,h.q.hX,t,ut,high.w5,y,lev,g]
     ·rcases splitGap53 h.q.hp (by decide) (11) with cut0|cut0
      ·linarith only[h.q.hc,h.cz,ut,ie,t,g,lm,l,A,cut0,high.eq,h.q.hX,lev,pp1,s0,y]
      ·linarith only[h.q.hi,h.q.hX,y,s0,A,cut0,high.w5,h.cz,g,ut,h.q.he.1,t,h.q.hc,l,lev]
     ·rcases splitGap53 h.q.hp (by decide) (11) with cut0|cut0
      ·linarith only[y,A,ie,h.cz,cut0,h.q.hc,pp1,s0,l,lm,ut,t,lev,g,h.q.hX,high.eq]
      ·linarith only[h.q.hX,A,h.q.hc,l,h.cz,s0,t,h.q.he.1,y,ut,high.w5,g,h.q.hi,cut0,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[h.q.hc,l,h.q.he.2,s01,g,s0,s05,A,h.q.hX,h.cz,t,y,h.q.hi,high.eq,high.w2,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.he.2,h.cz,um,h.so,h.b0,g,h.q.hi,h.q.hc,A,h.q.hv.1,y,h.q.hX,t,high.w2,lev]
    ·linarith only[h.q.hv.1,high.w2,g,h.q.hi,y,h.q.he.2,h.b0,um,h.q.hL,A,h.cz,h.q.hX,ge8,h.so,h.q.hc,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[cg,high.eq,A,g,h.cz,h.q.hi,um,h.q.hv.1,y,h.b0,h.q.hL,h.q.hX,h.q.he.2,high.w2,h.q.ha,h.so,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[cm,h.q.ha,h.q.he.2,g,high.eq,h.q.hv.1,y,h.b0,high.w2,h.so,h.q.hi,um,A,h.q.hX,h.cz,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.so,A,high.eq,h.cz,g,h.q.he.2,um,y,h.q.hX,h.q.hv.1,high.w2,cg,h.q.hL,h.q.ha,h.q.hi,h.b0,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
