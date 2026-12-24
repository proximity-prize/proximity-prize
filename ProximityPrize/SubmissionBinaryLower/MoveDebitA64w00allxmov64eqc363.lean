import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitA64w00allxmov64eqc3:Rules53 .a 64 ⟨703265836426,703265836426,-705677819924,213627102032,369506950756,-583134051686,-8460807887,0,227634954185,441803202809,10609433668,197328575681,-334952278894,109264778010,15447583520,0,18210796335⟩:=by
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
   linarith only[erz,re,h.q.hc,t,ut,ezr,y,h.pay.pos,h.cz,h.q.hi,h.q.hr,l,A]
  ·linarith only[y,qz,h.q.hc,erz,l,ut,ezr,A,t,h.q.hr,h.pay.pos,re,h.q.hi]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[um,erz,lev,h.q.hv.1,h.q.hr,pp0,h.q.ha,h.q.he.1,h.q.hL,pp1,t,y,h.cz,h.q.hc,h.q.hv.2]
   ·linarith only[um,A,t,h.q.hv.2,h.q.hi,h.q.hc,pp1,y,h.cz,h.limit,h.q.he.2,rb,h.q.hL,lev,re]
   ·linarith only[h.q.he.2,um,t,h.q.hi,h.q.hc,h.limit,A,h.q.hv.1,erz,h.cz,h.q.hr,y,h.q.hL,pp3,lev]
   ·linarith only[erz,h.q.hi,h.q.hc,h.limit,h.q.hr,t,ezr,h.q.hv.2,h.cz,y,h.q.he.2,pp3,A,h.q.hL,lev]
   ·linarith only[h.q.hL,pp3,az,h.q.hc,h.cz,h.q.hr,h.q.hi,erz,h.q.hv.1,ez,av,t,A,y,lev]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with cut0|cut0
    ·linarith only[lev,y,pp3,h.q.hv.1,cut0,h.cz,h.pay.floor,un,h.q.hi,A,h.q.hL,ay,h.q.hc,t,ezr,h.q.he.1]
    ·rcases step53 k (18) with cut1|cut1
     ·linarith only[h.limit,lev,ez,y,h.q.hL,h.oddLimit,pp3,h.cz,cut0,t,A,h.q.hi,ut,ezr,h.q.hc,cut1]
     ·linarith only[ez,y,h.oddLimit,h.q.hL,pp0,h.q.he.1,ut,h.q.hc,t,h.cz,h.q.hi,cut1,cut0,rb,lev]
   ·linarith only[h.cz,h.b0,h.q.he.2,h.q.hc,h.q.hL,ezr,un,A,h.limit,y,h.so,h.q.hv.2,pp3,t,h.q.hi,lev]
  ·linarith only[h.q.hv.2,y,h.q.hr,h.q.hv.1,A,h.q.hL,um,erz,t,h.q.hc,qz,h.q.he.2,rb,lev]
  ·linarith only[h.q.hv.2,erz,rb,y,h.q.hv.1,h.q.hL,h.q.hr,h.q.hc,um,A,h.cz,lev,t,h.q.he.2]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[av,uk,kz,lev,h.q.hL,pp1,h.q.hi,t,y,h.q.hc,h.cz,h.pay.pos,pp0,ez,kwz]
   ·rcases splitGap53 h.q.hp (by decide) (7) with cut0|cut0
    ·linarith only[lev,cut0,kwz,t,h.q.hv.1,ez]
    ·linarith only[ut,A,y,h.q.hc,ez,h.pay.pos,lev,h.cz,h.q.hv.2,kz,t,cut0,h.q.hL,h.q.hi]
   ·linarith only[pp2,h.q.hv.2,y,h.q.he.2,h.pay.pos,h.cz,um,t,h.q.hc,h.so,A,pp1,lev,h.q.hL,h.q.hi,h.b0]
   ·linarith only[um,h.q.hc,h.q.hL,h.q.hv.2,h.so,h.cz,h.q.he.2,pp1,h.pay.pos,pp2,A,y,h.q.hi,h.b0,t,lev]
   ·linarith only[h.q.hv.2,h.q.hL,h.b0,h.q.hi,t,h.q.he.2,um,h.pay.pos,pp2,A,h.cz,pp1,y,h.so,lev,h.q.hc]
   ·linarith only[pp3,h.q.he.2,h.b0,h.so,h.q.hL,A,pp1,pp2,h.q.hv.2,h.cz,h.q.hc,h.q.ha,y,um,t,lev]
   ·linarith only[h.q.hv.2,h.q.he.2,h.q.hc,pp2,t,pp3,h.q.hL,h.cz,h.b0,h.so,A,um,pp1,h.q.ha,y,lev]
  ·linarith only[h.q.hc,qz,h.q.he.2,A,t,h.q.hi,h.q.hL,um,h.so,h.pay.pos,kwz,h.b0,h.q.hv.2,y,lev]
  ·linarith only[h.so,A,h.q.hc,h.cz,h.q.hL,h.q.he.2,h.b0,h.pay.pos,um,h.q.hi,h.q.hv.2,kwz,t,y,lev]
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
   ·linarith only[h.q.he.2,h.so,h.q.hi,h.q.hK,um,y,h.b0,h.q.hL,h.q.hv.2,hg,h.q.hc,h.cz,h.pay.pos,A,s0,lev]
   ·linarith only[h.q.hv.2,h.so,hg,A,h.q.he.2,h.q.hL,h.q.hc,h.q.hi,h.q.ha,s0,h.cz,t,h.pay.pos,h.b0,um,y,lev]
  ·rcases hf with s0|s0
   ·linarith only[um,h.q.hv.2,t,h.q.he.2,h.q.hL,h.b0,h.so,h.pay.pos,h.q.hi,y,s0,A,hg,h.cz,h.q.hc,lev]
   ·linarith only[h.q.ha,h.cz,h.b0,um,h.pay.pos,h.q.hc,h.so,h.q.hv.2,j,h.q.hi,A,y,s0,h.q.he.2,h.q.hL,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,l,h.pay.pos,A,h.q.he.2,h.q.hc,h.cz,h.q.hv.2,h.b0,um,s0,h.so,h.q.hi,t,hg,lev]
   ·linarith only[l,h.q.he.2,h.q.hc,um,h.cz,h.q.ha,h.q.hi,h.so,A,s0,h.q.hv.2,hg,y,h.pay.pos,t,h.b0,lev]
  ·rcases hf with s0|s0
   ·linarith only[um,h.q.hK,h.cz,h.q.hv.2,h.q.hi,hg,h.q.hL,A,h.so,h.q.hc,h.b0,y,s0,h.q.he.2,h.pay.pos,lev]
   ·linarith only[h.q.hc,gr,h.b0,h.q.he.2,h.q.hi,A,um,y,t,h.cz,hg,h.q.ha,h.so,h.q.hv.2,h.pay.floor,h.q.hL,lev]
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
    ·linarith only[h.so,A,lmu,h.q.hi,s0,y,hk,h.b0,h.cz,hg,um,t,h.pay.pos,h.q.hv.2,h.q.hc,h.q.ha,h.q.he.2,lev]
    ·linarith only[h.q.hc,h.q.hi,h.so,h.q.hv.2,h.q.he.2,hk,A,h.b0,lmu,h.pay.pos,t,um,hg,s0,y,lev,h.cz]
   ·rcases nu with s0|s0
    ·linarith only[h.so,h.pay.pos,h.q.ha,h.q.hi,h.b0,h.q.hv.2,s0,um,A,l,h.q.hc,y,hk,t,hg,h.q.he.2,h.cz,lev]
    ·linarith only[s0,h.so,h.b0,h.cz,h.q.he.2,h.q.hc,hk,h.pay.pos,h.q.hv.2,hg,h.q.hi,A,t,y,l,um,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hc,h.b0,h.q.hv.2,h.cz,h.q.ha,um,h.q.he.2,h.pay.pos,hk,s0,h.q.hi,hg,y,lmu,t,A,h.so,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hi,h.so,hg,hk,s1,h.q.he.2,h.b0,h.pay.pos,t,um,s0,h.q.hc,h.cz,lmu,A,y,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[h.q.he.2,lmu,s15,s1,hg,y,hk,h.q.hi,h.pay.pos,A,h.cz,h.so,h.b0,s0,t,h.q.hc,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hr,l,h.so,h.pay.pos,g,y,re,ut,h.b0,h.q.hK,h.q.hc,h.q.hi,h.cz,A,s0,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[l,hk,h.q.hi,h.b0,h.q.he.2,g,A,s07,h.q.hc,s05,h.pay.pos,s0,y,h.cz,h.so,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.hi,h.q.he.2,A,h.pay.pos,h.cz,s0,ut,hk,h.q.ha,h.q.hr,y,lmu,h.b0,cm,h.so,h.q.hv.2,g,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.so,h.q.hv.2,hk,h.pay.pos,um,s0,h.q.he.2,g,s1,y,h.cz,A,lmu,cm,h.q.hi,h.b0,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[g,h.q.hv.2,h.q.hr,A,h.pay.pos,re,y,h.q.hK,h.cz,s1,h.b0,s21,h.so,um,h.q.hi,s0,lev]
     ·linarith only[re,h.so,A,y,s0,h.pay.pos,h.q.hi,rv,s1,hk,h.cz,s2,ut,cm,ie,h.b0,lev]
     ·linarith only[s21,h.q.hv.2,h.q.hi,re,h.so,h.q.hK,y,h.pay.pos,ut,A,s1,h.b0,h.q.hr,s0,cm,h.cz,lev]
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
   ·linarith only[h.q.hv.2,high.eq,hg,h.b0,hw,h.q.ha,h.q.hv.1,h.so,t,lev]
   ·linarith only[h.q.ha,high.eq,t,h.q.hv.1,h.q.hv.2,h.so,hw,hg,h.b0,lev]
   ·linarith only[h.q.hv.1,h.q.hc,h.pay.pos,hw,h.cz,t,h.so,hg,h.b0,y,A,high.eq,h.q.he.2,um,l,h.q.ha,lev]
   ·linarith only[h.cz,h.q.hc,h.pay.pos,h.so,high.eq,t,A,hg,h.b0,h.q.he.2,h.q.hi,um,h.q.ha,h.q.hv.2,y,h.q.hL,lev]
   ·linarith only[h.q.hv.2,h.q.ha,h.pay.pos,h.q.hi,hg,h.so,t,A,um,high.eq,h.cz,y,h.q.hc,h.b0,h.q.he.2,l,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.q.hi,h.q.hL,lev,pp0,h.b0,high.eq,t,h.q.hv.1,h.cz,h.q.hc,av,h.pay.pos,h.q.ha,h.so,y,hg,h.q.he.2]
    ·rcases splitGap53 h.q.hp (by decide) (22) with cut0|cut0
     ·linarith only[h.q.hL,h.q.he.2,h.cz,high.eq,hg,cut0,av,h.pay.pos,t,y,lev,h.q.hc,h.b0,A,la,h.q.ha,ut]
     ·linarith only[y,h.b0,h.q.hL,h.q.hc,A,h.pay.pos,h.cz,cut0,h.q.he.1,g,h.q.hi,ut,h.q.hv.2,t,h.so,lev]
    ·linarith only[hg,h.q.hv.1,h.q.hi,h.q.hc,h.q.he.2,um,h.q.hL,pp2,h.so,h.b0,A,high.eq,h.pay.pos,h.cz,y,lev,t]
    ·linarith only[hg,t,y,pp1,h.so,h.q.he.1,h.q.hv.2,h.cz,um,h.q.hv.1,h.q.hL,pp3,A,h.b0,lev,h.q.hc,high.eq]
    ·linarith only[t,A,h.cz,h.q.hc,h.q.he.1,h.b0,h.q.hv.2,pp1,h.q.hv.1,h.q.hL,pp3,h.so,high.eq,y,um,hg,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.he.1,pp1,y,high.w2,h.q.hv.1,g,t,lev,high.eq,h.q.hc,um,l,h.cz,h.q.hv.2,high.w5,pp0]
     ·linarith only[t,pp3,g,high.eq,h.q.ha,h.cz,y,s0,lm,h.q.hc,high.w2,h.q.hi,l,A,lev,ut]
     ·rcases splitGap53 h.q.hp (by decide) (20) with cut0|cut0
      ·linarith only[high.eq,cut0,h.q.ha,h.q.hv.1,lev,h.q.he.2,h.q.hv.2,hg,high.w2]
      ·linarith only[high.eq,h.q.hi,t,pp3,y,s0,l,g,ut,h.q.hc,lm,A,h.cz,lev,cut0,h.q.he.2]
     ·linarith only[g,pp3,t,h.q.ha,A,h.cz,h.q.hv.2,h.q.hc,h.q.he.1,l,um,lm,high.eq,y,s0,lev]
     ·linarith only[h.q.he.1,y,s0,g,pp3,high.eq,lm,h.cz,h.q.hc,A,l,t,h.q.ha,h.q.hv.2,lev,um]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[s01,A,lev,t,high.w2,h.q.hi,s0,s05,l,h.q.he.2,pp3,high.eq,g,h.q.hc,y,h.cz]
     ·linarith only[h.q.he.2,h.q.hi,s01,high.w2,pp2,s0]
     ·linarith only[h.q.hv.2,s06,s01,pp1,s0,high.w2]
     ·linarith only[s06,high.w2,s0,pp1,s01,h.q.hv.2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,um,h.q.hv.1,h.q.ha,A,high.w2,h.q.hi,lev,h.q.hc,high.eq,g,t,h.q.he.2,y,h.pay.floor,h.cz]
    ·linarith only[h.q.ha,h.cz,y,h.q.hc,h.q.hv.1,A,ge8,h.q.he.2,high.w2,h.q.hL,high.eq,um,h.q.hi,h.pay.floor,lev,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[A,h.b0,h.cz,h.so,y,h.q.hL,um,h.q.hi,h.pay.pos,g,h.q.hv.1,cg,h.q.he.2,h.q.ha,high.w2,high.eq,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.cz,cm,h.q.hv.1,um,h.q.he.2,h.q.hL,h.q.ha,h.pay.pos,high.eq,h.q.hi,h.b0,h.so,high.w2,A,y,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hv.1,h.cz,h.pay.pos,h.q.hL,high.w2,h.so,h.q.ha,cg,h.q.hi,h.q.he.2,high.eq,y,um,A,h.b0,g,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
