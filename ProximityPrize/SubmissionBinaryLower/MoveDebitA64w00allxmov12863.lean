import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitA64w00allxmov128 {P:ℤ} (hp:128≤P):Rules53 .a P ⟨772112821119,686598192804,-721404242393,213195385423,382879804238,-323289909575,-220,0,220634796437,0,10844727066,93684167849,-351342149117,106619443296,18449681884,3664937851,17769907216⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   linarith only[h.q.hc,h.bi,h.q.hK,h.cz,h.q.hi,l,h.q.he.1,y,h.so,h.q.hr,h.pay.pos,ezr,un,A,x]
  ·linarith only[h.q.hi,h.q.hr,ezr,h.q.hc,A,qz,x,h.bi,y,l,h.q.he.1,h.q.hK,un,h.pay.pos,h.so]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.hr,h.cz,h.q.hL,h.q.ha,h.q.hc,h.bi,y,h.q.hv.1,um,h.q.hX,h.q.he.1,erz,t,lev,pp1,h.q.hi,h.pay.pos]
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.q.hc,A,h.bi,h.cz,h.limit,h.q.he.2,pp1,t,re,rb,y,h.q.hL,lev,um]
   ·linarith only[pp3,y,h.q.hX,h.q.hL,h.q.hi,h.q.hr,ut,h.limit,h.q.hv.1,erz,h.q.hc,h.q.he.1,t,pp0,h.bi,h.cz,lev]
   ·linarith only[h.q.hL,h.q.hX,erz,h.q.hv.2,A,h.cz,h.q.hr,h.bi,h.q.hc,y,h.limit,h.q.hi,t,pp3,h.q.he.1,ezr,lev]
   ·linarith only[erz,az,h.bi,h.cz,h.q.hv.2,y,pp3,h.q.hL,t,h.q.hX,A,h.q.hc,h.q.hr,h.q.hv.1,av,lev,h.q.he.1]
   ·linarith only[A,rb,h.q.hv.2,h.bi,h.q.hc,un,h.limit,t,h.q.hX,pp3,h.cz,ez,y,h.q.hL,ezr,h.q.hi,lev]
   ·linarith only[h.q.hX,h.q.hi,h.bi,h.q.hv.2,h.limit,h.pay.pos,y,ezr,h.q.he.2,A,h.q.hL,h.q.hc,t,pp3,h.cz,h.q.hr,lev]
  ·linarith only[qz,rb,h.bi,h.q.hc,A,h.q.hX,erz,h.q.he.1,h.q.hr,um,h.q.hv.1,y,h.q.hL,t,h.q.hv.2,lev]
  ·linarith only[h.q.hr,h.cz,h.q.hv.1,um,erz,t,h.q.hL,h.q.hX,h.q.hv.2,h.q.hc,y,A,h.q.he.1,h.bi,rb,lev]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.b0,uv,h.q.hi,h.q.hL,pp1,uk,y,t,h.pay.pos,lev,h.cz,h.q.hc,h.so,ez,av,kwz,x]
   ·linarith only[h.so,h.bi,h.cz,pp0,t,h.q.hi,kwz,h.pay.pos,ut,ez,x,kz,h.q.hL,h.q.hc,lev,y]
   ·linarith only[h.q.hi,h.q.hv.2,h.q.hc,pp2,h.pay.pos,A,h.bi,t,um,h.q.hX,h.cz,h.q.he.2,y,h.q.hL,pp1,lev,h.so]
   ·linarith only[h.q.he.2,h.q.hc,h.b0,pp3,A,h.q.hv.2,y,h.so,h.q.hL,h.cz,h.q.hX,pp1,t,um,h.q.hi,pp2,lev]
   ·linarith only[h.b0,h.q.hX,um,h.q.ha,h.q.hv.2,h.q.he.2,h.so,pp1,h.q.hL,pp2,h.q.hc,h.pay.floor,t,y,h.cz,A,lev]
   ·linarith only[h.b0,y,um,A,h.q.ha,h.so,h.cz,t,pp2,pp3,h.q.hL,h.q.hX,h.q.hi,h.q.hc,h.q.he.2,pp1,lev]
   ·linarith only[um,h.q.hc,h.q.hX,A,y,h.so,h.b0,h.q.hL,pp3,h.cz,t,pp2,h.q.hi,h.q.he.2,h.q.ha,pp1,lev]
  ·linarith only[h.bi,h.q.hc,h.q.hX,h.pay.pos,h.q.hv.2,A,kwz,h.so,um,h.q.he.2,t,qz,h.q.hi,h.q.hL,y,lev]
  ·linarith only[h.cz,t,h.q.hc,h.so,y,h.q.hX,h.q.hi,h.q.he.2,h.pay.pos,kwz,um,h.q.hL,h.bi,h.q.hv.2,A,lev]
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
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[h.pay.pos,h.bi,h.q.hK,h.so,h.q.hi,hg,h.q.hL,um,h.q.hv.2,A,h.cz,h.q.hc,h.q.he.2,s0,h.q.hX,y,lev]
   ·linarith only[h.so,t,s0,h.q.hL,h.q.hv.2,A,um,hg,h.q.ha,y,h.q.he.2,h.b0,h.cz,h.q.hX,h.pay.pos,h.q.hc,h.q.hi,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,s0,hg,h.pay.pos,h.cz,h.q.hL,h.q.he.2,A,h.q.hX,y,t,um,h.so,h.q.hc,h.bi,h.b0,lev]
   ·linarith only[hg,y,h.q.hL,h.q.hc,h.pay.pos,h.q.he.2,h.b0,h.q.hX,s0,h.q.hi,h.cz,h.q.ha,A,h.q.hv.2,j,um,h.so,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.bi,h.q.he.2,um,y,h.q.hX,s0,h.so,h.b0,hg,l,h.pay.pos,h.cz,h.q.hc,A,t,h.q.hv.2,lev]
   ·linarith only[h.so,h.b0,um,s0,hg,h.q.he.2,l,t,h.pay.pos,h.q.hv.2,y,h.q.hX,h.q.ha,h.cz,h.q.hi,h.q.hc,A,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,s0,um,h.q.he.2,h.q.hi,h.cz,h.q.hc,h.bi,hg,h.q.hK,A,h.q.hX,h.so,h.q.hv.2,h.pay.pos,h.q.hL,lev]
   ·linarith only[t,h.q.hc,h.cz,um,h.q.ha,h.q.hL,h.q.hX,h.pay.floor,gr,h.q.he.2,y,h.q.hi,hg,h.q.hv.2,A,h.so,h.b0,lev]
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
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[um,y,hk,h.cz,A,h.q.hv.2,h.q.ha,s0,xmu,h.b0,lmu,t,h.pay.pos,h.q.hc,h.q.he.2,h.so,h.q.hi,hg,lev]
    ·linarith only[h.pay.pos,um,h.q.hc,A,s0,y,h.q.he.2,h.q.hv.2,h.q.hi,xmu,hk,h.cz,t,h.so,h.bi,hg,lmu,lev]
   ·rcases nu with s0|s0
    ·linarith only[l,h.q.hv.2,h.so,y,h.pay.pos,h.q.hc,h.cz,h.q.ha,hg,h.q.hi,xmu,h.b0,h.q.he.2,um,s0,t,hk,A,lev]
    ·linarith only[h.pay.pos,xmu,h.q.hi,h.cz,h.so,um,y,hg,h.q.hc,h.q.he.2,t,h.q.hv.2,s0,A,hk,l,h.bi,lev]
   ·rcases nu with s0|s0
    ·linarith only[y,h.q.ha,hg,A,s0,h.q.hv.2,lmu,um,h.q.hi,h.pay.pos,h.q.hc,xmu,h.cz,h.b0,h.q.he.2,t,h.so,hk,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.cz,A,um,xmu,s1,h.q.he.2,h.bi,s0,t,h.so,h.q.hc,y,h.pay.pos,h.q.hi,hg,hk,lmu,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[hg,y,hk,s0,s15,s1,h.pay.pos,lmu,h.q.he.2,A,h.cz,t,h.b0,h.so,xmu,h.q.hc,h.bi,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[s0,h.q.hK,h.q.hr,h.q.hi,g,h.pay.pos,h.so,x,l,uk,ut,re,h.q.hc,h.bi,h.cz,y,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[l,h.bi,h.q.hc,s05,A,h.so,hk,s0,s07,x,h.q.hi,y,g,h.cz,h.pay.pos,h.q.he.2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hk,g,h.q.he.2,h.q.hv.2,y,h.pay.pos,s0,h.so,lmu,h.b0,h.cz,h.q.ha,cm,av,xmu,ut,h.q.hr,lev,h.q.hi]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[um,h.cz,xmu,cm,A,y,h.q.hv.2,s1,g,h.q.he.2,lmu,h.so,h.pay.pos,h.bi,s0,hk,h.q.hi,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[re,y,h.q.hv.2,h.so,g,A,h.q.he.2,h.bi,h.pay.pos,s21,s0,s1,h.q.hX,um,h.q.hK,h.q.hi,h.cz,lev]
     ·linarith only[xmu,A,h.bi,h.cz,y,ut,ue,h.q.hi,h.so,h.q.he.2,rv,s2,hk,cm,s11,h.pay.pos,s1,lev]
     ·linarith only[h.pay.pos,h.q.hX,h.q.hK,s21,cm,ut,h.q.he.2,h.bi,h.so,s0,s1,re,h.q.hv.2,h.cz,y,uv,h.q.hi,lev]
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
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.ha,t,h.q.hv.1,h.b0,hw,high.eq,h.so,hg,h.q.hv.2,lev]
   ·linarith only[h.q.hv.1,high.eq,hw,hg,h.b0,h.q.hv.2,t,h.so,h.q.ha,lev]
   ·linarith only[h.q.he.2,h.q.hc,h.pay.pos,high.eq,t,h.so,h.cz,y,h.q.hX,h.q.ha,l,A,um,h.b0,hw,h.q.hv.1,hg,lev]
   ·linarith only[h.q.hL,h.b0,h.so,high.eq,h.q.hc,h.pay.pos,y,h.q.hv.2,h.q.he.2,h.q.ha,t,A,um,h.q.hX,h.cz,h.q.hi,hg,lev]
   ·linarith only[h.so,h.q.hv.2,h.pay.pos,hg,um,high.eq,h.q.hi,l,h.q.ha,h.q.hc,t,h.b0,h.q.hX,h.q.he.2,h.cz,A,y,lev]
   ·linarith only[h.q.hc,av,hg,x,h.b0,h.q.he.2,t,high.eq,ut,la,h.cz,h.pay.pos,h.q.ha,A,y,h.q.hi,h.q.hL,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[lev,h.pay.pos,av,h.bi,y,h.q.hv.1,high.w5,g,high.eq,h.q.he.2,h.q.hi,h.cz,high.w2,h.q.hX,t,l,pp1,h.q.hc]
     ·linarith only[g,h.cz,h.q.hX,h.q.he.2,lm,h.q.hv.2,pp0,pp3,ut,y,t,h.bi,l,h.q.ha,high.eq,lev,h.q.hc,s0]
     ·linarith only[h.cz,pp3,high.eq,lm,s0,y,pp0,h.q.ha,t,ut,h.q.he.2,l,h.bi,h.q.hi,h.q.hX,h.q.hc,lev,g]
     ·linarith only[lm,t,l,h.bi,pp3,um,A,h.q.ha,g,h.q.hX,h.q.he.1,y,high.eq,h.q.hc,h.q.hv.2,h.cz,s0,lev]
     ·linarith only[lm,l,h.bi,high.eq,h.cz,y,t,h.q.he.1,h.q.hv.2,h.q.ha,h.q.hX,pp3,A,h.q.hc,um,s0,lev,g]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[lev,s01,h.q.he.2,s0,s05,y,h.q.hi,A,t,pp3,h.bi,g,l,high.eq,h.q.hX,h.cz,h.q.hc,high.w2]
     ·linarith only[pp2,h.q.he.2,high.w2,s0,s01,h.q.hi]
     ·linarith only[pp1,h.q.hv.2,s01,high.w2,s06,s0]
     ·linarith only[h.q.hv.2,s06,s01,s0,pp1,high.w2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.he.2,high.w2,um,high.eq,h.bi,h.q.hL,A,g,h.q.hi,h.q.hX,h.q.hv.1,t,y,h.q.hc,h.pay.floor,h.cz,h.q.ha,lev]
    ·linarith only[high.eq,h.pay.floor,h.q.ha,h.q.hi,h.q.hc,A,y,h.q.hL,h.q.hX,ge8,h.q.he.2,high.w2,g,h.cz,h.q.hv.1,um,h.bi,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[y,A,h.q.he.2,h.q.hX,h.q.hL,high.w2,h.so,h.pay.pos,h.b0,h.q.hv.1,high.eq,g,h.cz,cg,h.q.ha,h.q.hi,lev,um]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[um,y,h.q.he.2,h.b0,h.pay.pos,h.so,h.q.hX,h.cz,g,h.q.ha,h.q.hi,h.q.hL,h.q.hv.1,A,high.w2,high.eq,cm,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.ha,h.q.hX,A,h.b0,h.q.hv.1,h.cz,y,h.pay.pos,h.so,h.q.hi,high.w2,cg,g,um,h.q.hL,h.q.he.2,high.eq,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
