import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitA32wide04:Rules53 .a 32 ⟨756402160161,756402160161,-707928868797,229660477246,355242486014,-584902962158,-35812849681,0,203470738873,700275494458,11033527989,90691095519,-314428264554,98222981928,15476992282,2320946942,16370496988⟩:=by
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
   linarith only[h.cz,h.q.hr,h.q.hi,y,h.q.hc,h.pay.pos,x,t,l,ezr,erz,ut,re,A]
  ·linarith only[h.pay.pos,t,y,ue,l,x,h.q.hr,qz,A,re,h.q.hi,h.q.hc,ezr,erz]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[um,h.q.hL,h.q.ha,h.q.hc,h.pay.pos,erz,t,h.q.hi,h.q.hr,pp1,lev,h.q.hv.1,h.q.hX,y,h.cz,h.q.he.1]
   ·linarith only[A,h.q.hv.2,pp1,h.q.hc,rb,t,re,um,h.limit,h.q.hL,y,h.q.he.2,h.q.hX,h.q.hi,lev,h.cz]
   ·linarith only[y,h.q.hL,h.q.hX,t,um,h.cz,erz,h.limit,h.q.he.1,pp3,A,h.q.hr,h.q.hi,h.q.hv.1,h.q.hc,lev]
   ·linarith only[A,t,ezr,h.q.he.2,y,pp3,re,h.q.hc,h.cz,h.q.hi,h.limit,h.q.hL,erz,h.q.hX,h.q.hv.2,lev]
   ·linarith only[h.q.ha,h.q.he.2,y,pp0,az,h.q.hc,ut,h.q.hX,h.cz,h.q.hv.1,pp3,t,h.q.hL,erz,h.q.hv.2,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·rcases h.noGPay with bx1t0|⟨bx1t0,bx1t1⟩|bx1t0
     ·linarith only[bx0t0,ez,pp3,erz,h.q.hL,h.limit,h.cz,h.q.hc,re,ut,lev,pp0,h.q.hX,t,y,bx1t0]
     ·linarith only[pp0,bx1t0]
     ·linarith only[ut,t,h.q.hc,h.q.hi,bx1t0,pp3,h.q.hX,pp0,y,h.cz,h.q.hv.1,h.limit,h.q.hL,re,erz,lev]
    ·linarith only[h.q.hc,h.cz,h.pay.pos,A,bx0t1,h.q.he.1,bx0t0,ezr,h.q.hL,h.q.hi,pp3,t,y,un,h.q.hX,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·rcases h.noGPay with bx1t0|⟨bx1t0,bx1t1⟩|bx1t0
     ·linarith only[erz,h.cz,h.q.he.2,t,h.q.hL,bx1t0,h.q.hc,pp3,h.q.hX,lev,pp0,y,h.limit,re,ut,bx0t0]
     ·linarith only[bx1t0,pp0]
     ·linarith only[h.q.hv.1,y,re,h.q.hc,h.q.hX,h.cz,bx1t0,h.limit,erz,ut,pp0,lev,pp3,t,h.q.hL,h.q.hi]
    ·linarith only[bx0t1,erz,h.q.hi,h.q.hL,ezr,un,h.q.he.1,h.q.hX,y,h.cz,pp3,t,h.q.hc,lev,A,bx0t0]
  ·linarith only[h.q.hv.2,um,erz,h.q.hr,h.q.hc,h.q.hL,h.q.hX,A,t,h.q.he.2,y,rb,qz,h.q.hv.1,lev]
  ·linarith only[h.q.hv.2,rb,h.q.hc,t,h.cz,h.q.hr,y,um,A,h.q.hv.1,erz,h.q.he.2,h.q.hX,lev,h.q.hL]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·have tv0:=h.pay.pole.2.2.1 (by clear * - pp0;omega)
    rcases splitGap53 h.q.hp (by decide) (3) with bx0t0|bx0t0
    ·linarith only[kwz,h.q.hv.1,lev,t,ez,bx0t0]
    ·linarith only[h.q.he.2,h.q.hc,t,h.q.hL,h.cz,y,h.q.hi,tv0,bx0t0,h.pay.pos,um,lev,uk,pp0,x]
   ·rcases splitGap53 h.q.hp (by decide) (3) with bx0t0|bx0t0
    ·linarith only[t,lev,h.q.hv.1,ez,bx0t0,kwz]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with bx1t0|bx1t0
     ·rcases h.vCases with bx2t0|⟨bx2t0,bx2t1,bx2t2,bx2t3,bx2t4,bx2t5⟩
      ·linarith only[h.pay.pos,ut,pp0,h.q.hi,lev,h.cz,x,h.b0,h.q.hc,bx2t0,bx0t0,h.q.hL,h.so,t,h.q.he.2,y]
      ·linarith only[h.q.hL,ez,A,h.cz,y,t,x,kz,h.q.hc,h.q.hi,bx2t5,h.pay.pos,bx2t0,bx0t0,lev]
     ·rcases h.vCases with bx2t0|⟨bx2t0,bx2t1,bx2t2,bx2t3,bx2t4,bx2t5⟩
      ·linarith only[h.so,h.q.hi,bx2t0,x,bx0t0,t,h.b0,h.q.hc,h.q.hL,h.cz,y,pp0,h.q.he.2,lev,h.pay.pos,ut]
      ·linarith only[bx1t0,ya,bx2t1]
   ·linarith only[h.q.hX,h.q.hv.2,um,h.q.he.2,h.cz,h.pay.pos,pp2,h.so,pp1,t,h.b0,h.q.hL,h.q.hc,lev,y,h.q.hi,A]
   ·linarith only[t,h.q.hX,h.q.hi,pp1,h.q.he.2,h.pay.pos,y,h.b0,h.q.hc,h.cz,h.so,pp2,h.q.hL,A,um,h.q.hv.2,lev]
   ·linarith only[h.q.hc,h.pay.pos,h.q.hX,h.cz,h.q.hL,um,h.q.hv.2,h.so,pp1,h.q.hi,pp2,y,t,A,lev,h.b0,h.q.he.2]
   ·linarith only[h.q.hX,h.q.ha,t,um,pp3,h.q.he.2,h.so,h.cz,h.q.hv.2,h.q.hc,h.q.hL,y,A,pp2,h.b0,pp1,lev]
   ·linarith only[h.q.hc,A,h.cz,um,pp2,h.so,h.q.ha,h.q.hX,h.q.he.2,y,pp1,h.q.hL,h.q.hv.2,t,h.b0,pp3,lev]
  ·linarith only[h.pay.pos,h.q.hv.2,h.q.hi,h.q.hL,A,h.q.hc,h.q.hX,um,qz,t,h.so,kwz,y,h.q.he.2,h.b0,lev]
  ·linarith only[h.q.hL,h.q.he.2,A,h.so,h.cz,h.b0,h.q.hv.2,um,y,kwz,h.q.hc,t,h.q.hX,h.q.hi,h.pay.pos,lev]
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
   ·linarith only[h.q.hv.2,um,h.so,h.q.hi,h.q.hL,h.q.hX,y,h.cz,hg,h.b0,h.q.hK,A,h.pay.pos,h.q.he.1,h.q.hc,s0,lev]
   ·linarith only[h.q.ha,y,h.pay.pos,h.cz,t,h.so,A,h.q.hv.1,s0,h.q.hc,ie,h.q.hL,hg,h.q.hi,h.b0,h.q.hX,um,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.pay.pos,h.q.hv.2,h.q.hX,h.b0,h.q.hL,h.q.hi,hg,ie,um,s0,h.q.hc,y,h.cz,t,h.so,A,lev]
   ·linarith only[h.q.hv.1,h.pay.pos,h.q.hc,ie,y,h.q.hi,s0,h.q.hL,h.q.hX,h.so,A,hg,h.q.ha,h.cz,j,um,h.b0,lev]
  ·rcases hf with s0|s0
   ·linarith only[s0,h.q.hi,h.cz,h.q.hv.2,hg,h.b0,h.pay.pos,h.q.hc,t,h.so,A,ie,y,l,um,h.q.hX,lev]
   ·linarith only[h.so,h.b0,ut,y,t,h.q.hv.2,hg,h.q.hX,l,h.pay.pos,h.q.hi,h.cz,h.q.hc,gr,h.q.he.1,um,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hX,h.so,h.q.hc,hg,h.q.hK,y,h.q.he.1,h.b0,h.q.hL,h.cz,h.q.hv.2,h.q.hi,um,A,h.pay.pos,s0,lev]
   ·linarith only[hw,h.q.he.1,um,h.q.hi,h.q.ha,h.q.hv.2,h.q.hL,h.pay.floor,h.q.hX,h.b0,gr,h.cz,y,A,t,h.q.hc,h.so,lev]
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
    ·linarith only[lmu,xmu,h.q.hi,t,h.q.he.1,hg,h.q.ha,h.pay.pos,um,s0,h.b0,y,hk,h.so,h.q.hv.2,A,h.cz,h.q.hc,lev]
    ·linarith only[um,h.q.hv.2,hg,h.q.he.1,h.pay.pos,h.cz,y,h.so,hk,h.q.hc,lmu,A,xmu,h.q.hi,t,s0,h.b0,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hv.2,h.b0,t,h.cz,h.q.hc,h.pay.pos,hk,s0,A,y,h.q.ha,h.q.he.1,h.q.hi,um,xmu,hg,l,h.so,lev]
    ·linarith only[h.pay.pos,hk,l,s0,A,xmu,y,h.q.hi,h.b0,h.so,um,h.cz,h.q.hc,h.q.he.1,h.q.hv.2,hg,t,lev]
   ·rcases nu with s0|s0
    ·linarith only[xmu,hk,hg,h.q.hc,h.so,h.pay.pos,s0,t,h.cz,h.b0,h.q.ha,A,um,y,lmu,h.q.hv.2,h.q.he.1,h.q.hi,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hc,hk,h.so,lmu,h.cz,xmu,hg,h.b0,y,s0,h.q.he.1,h.q.hi,A,s1,t,um,h.pay.pos,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[lmu,t,h.pay.pos,y,s0,hg,h.q.hc,hk,h.cz,h.so,s16,h.b0,h.q.hi,xmu,s15,A,s1,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hr,h.q.hK,h.cz,h.so,l,h.q.hc,x,h.pay.pos,h.q.hi,h.b0,uk,s0,g,ut,h.q.he.1,y,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.q.hc,s05,l,A,h.b0,g,hk,s06,s07,h.q.hi,s0,h.pay.pos,h.cz,h.so,y,x,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.hi,h.so,av,h.q.hv.1,h.cz,g,s0,ut,h.pay.pos,cm,xmu,y,lmu,ie,re,h.b0,hk,h.q.ha,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.pay.pos,lmu,um,g,cm,xmu,s1,s0,h.q.he.1,h.q.hi,h.so,h.b0,h.cz,y,A,hk,h.q.hv.2,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[h.q.hr,h.pay.pos,h.q.hK,h.q.hi,h.q.hv.2,A,y,xmu,s1,h.q.he.1,g,h.b0,h.cz,um,s21,s0,h.so,lev]
     ·linarith only[h.b0,s2,uk,s1,y,hk,h.cz,s0,ur,h.pay.pos,h.so,h.q.hi,re,ut,xmu,ie,cm,lev]
     ·linarith only[uv,h.so,h.pay.pos,h.b0,h.q.hr,ut,h.cz,h.q.hi,h.q.hK,s21,s1,cm,h.q.hv.2,s0,h.q.he.1,xmu,y,lev]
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
   ·linarith only[high.eq,t,hw,h.q.hv.2,h.q.hv.1,h.so,hg,h.q.ha,h.b0,lev]
   ·linarith only[h.q.ha,h.b0,h.q.hv.2,t,high.eq,hw,h.so,h.q.hv.1,hg,lev]
   ·linarith only[hw,high.eq,h.cz,l,h.pay.pos,y,h.so,h.q.hv.1,h.b0,ie,t,h.q.hX,um,h.q.ha,A,hg,h.q.hc,lev]
   ·linarith only[h.q.hv.2,h.q.hc,y,h.pay.pos,h.q.ha,h.q.hi,high.eq,um,h.q.hX,hg,h.b0,h.q.he.1,h.cz,t,h.q.hL,h.so,A,lev]
   ·linarith only[h.so,um,h.q.hX,h.pay.pos,high.eq,l,h.q.he.1,h.q.hi,h.q.hc,t,h.b0,h.q.hv.2,h.q.ha,y,A,h.cz,hg,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·have tp4:4≤T+2*u:=by have pole:=h.pay.pole;clear * - pole pp0;omega
     linarith only[x,h.cz,t,av,h.pay.pos,tp4,h.q.hL,h.q.hi,y,h.b0,h.so,hg,h.q.hc,h.q.hv.1,lev,h.q.ha,h.q.he.1,high.eq]
    ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with bx1t0|bx1t0
      ·rcases splitGap53 h.q.hp (by decide) (10) with bx2t0|bx2t0
       ·linarith only[h.so,high.eq,t,h.q.hv.1,lev,h.b0,h.q.he.2,h.q.ha,hg,bx2t0,h.q.hv.2]
       ·rcases step53 e (0) with bx3t0|bx3t0
        ·linarith only[ie,h.so,lev,high.eq,bx1t0,h.q.hv.1,h.q.ha,bx3t0,h.b0,t,hg]
        ·linarith only[h.q.hc,h.q.hi,h.cz,h.b0,t,ut,y,x,h.q.hL,g,h.so,lev,bx0t0,h.pay.pos,bx3t0,bx2t0,pp0]
      ·linarith only[h.q.hc,bx1t0,h.q.hL,y,h.so,h.cz,ut,h.q.he.1,bx0t0,pp0,g,h.pay.pos,x,t,h.b0,h.q.hi,lev]
     ·rcases splitGap53 h.q.hp (by decide) (11) with bx1t0|bx1t0
      ·linarith only[h.q.hv.2,h.so,bx0t1,bx1t0,hg,lev,t,h.b0,high.eq,h.q.he.2,bx0t0]
      ·linarith only[bx0t0,h.q.hi,h.q.hc,A,x,bx1t0,h.q.hL,bx0t5,ie,y,t,h.cz,bx0t1,high.eq,g,h.pay.floor,lev]
    ·linarith only[um,A,hg,h.q.hc,h.q.he.2,h.q.hi,pp2,x,h.q.hv.1,h.pay.pos,h.so,h.b0,t,y,h.q.hL,high.eq,lev,h.cz]
    ·linarith only[A,pp1,h.q.hL,h.cz,h.so,h.q.hc,hg,t,x,high.eq,h.b0,h.q.hv.1,h.q.hv.2,pp3,y,h.q.he.1,um,lev]
    ·linarith only[h.q.hv.1,h.q.he.1,x,h.q.hL,h.b0,t,h.q.hv.2,high.eq,pp3,pp1,h.q.hc,h.so,h.cz,A,um,y,hg,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[h.cz,hg,um,h.q.hX,h.q.hc,lev,h.q.hv.1,h.q.he.2,t,h.pay.pos,high.eq,h.q.ha,high.w2,pp1,bx0t0,l,y]
      ·linarith only[h.q.hX,t,ie,g,l,lm,h.pay.floor,high.eq,h.cz,bx0t0,h.q.he.1,y,av,s0,pp1,h.q.hc,lev]
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[high.w2,h.cz,pp3,h.q.hX,h.q.hv.1,lev,h.q.hc,bx0t0,t,high.eq,y,h.q.he.2,l,g,h.q.ha,ut,pp0]
      ·linarith only[h.q.hi,h.q.hc,pp1,l,pp3,y,pp0,h.q.hX,t,h.cz,ut,h.q.he.1,g,high.eq,bx0t0,s0,lev]
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[h.q.hv.1,bx0t0,pp1,lev,high.eq,hg,h.q.he.2,h.q.ha,high.w2]
      ·linarith only[ut,l,pp1,t,bx0t0,pp0,h.q.hc,h.q.hi,h.q.hX,y,g,h.cz,pp3,s0,lev,high.eq,lm]
     ·linarith only[g,um,t,lm,h.q.hX,y,A,pp3,h.q.ha,h.q.he.1,high.eq,h.q.hc,h.q.hv.2,s0,h.cz,l,lev]
     ·linarith only[um,y,h.q.ha,high.eq,A,pp3,g,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,s0,t,l,h.q.hc,lev,lm]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[A,t,high.eq,s01,high.w2,l,s05,h.q.hX,h.q.hi,s0,s06,h.q.hc,pp3,h.cz,lev,y,g]
     ·linarith only[pp2,high.w2,h.q.hi,s0,s01,h.q.he.2]
     ·linarith only[pp1,high.w2,s0,s01,h.q.hv.2,s06]
     ·linarith only[pp1,h.q.hv.2,s0,s01,high.w2,s06]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hi,h.cz,h.q.hX,high.eq,A,high.w2,h.q.he.1,um,y,h.q.hv.1,h.b0,t,g,h.q.hL,h.so,h.pay.floor,lev,h.q.hc]
    ·linarith only[A,h.so,h.q.hi,h.pay.floor,h.q.hv.1,h.q.hc,g,h.b0,um,y,h.cz,h.q.he.1,h.q.hL,ge8,high.eq,h.q.hX,high.w2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.hL,high.w2,um,h.q.hX,h.b0,h.q.he.1,h.q.ha,h.so,h.q.hv.1,h.pay.pos,y,h.q.hi,high.eq,g,h.cz,A,cg,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.hi,cm,h.pay.pos,h.q.hL,h.q.hX,h.cz,h.q.he.1,um,g,y,high.eq,A,h.b0,high.w2,h.so,lev,h.q.ha,h.q.hv.1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.he.1,h.cz,h.q.hi,high.w2,um,A,y,cg,h.b0,h.q.hL,h.q.ha,h.so,h.q.hX,g,h.q.hv.1,high.eq,h.pay.pos,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
