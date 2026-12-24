import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG256w01allxhiY {P:ℤ} (hp:256≤P):Rules53 .g P ⟨765901591004,747101248852,-739257986360,179245016519,431521864457,-610766879874,-126374463572,0,34618258782,0,11111848726,75235872776,-230031557381,0,22586323924,15233766144,10531205280⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   linarith only[h.pay.pos,t,h.bi,h.q.hv.1,y,erz,x,h.q.hc,h.q.hi,re,h.so,ezr,ut,l]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.he.1,h.q.hL,h.q.hX,erz,h.q.hv.1,h.bi,h.pay.floor,pp1,lev,h.q.hc,y,h.q.ha,t,um,h.q.hr,h.q.hv.2]
   ·linarith only[h.q.hv.2,t,pp1,pp0,h.q.hc,h.limit,h.q.he.2,h.q.hL,re,rb,h.q.hi,h.bi,h.q.hX,lev,y,um]
   ·linarith only[h.q.hc,h.q.hr,h.limit,h.bi,t,pp3,pp0,h.q.hv.1,h.q.hL,y,ut,h.q.he.1,h.q.hX,h.q.hi,erz,lev]
   ·linarith only[pp3,h.q.hc,h.q.hi,h.q.hX,t,erz,A,h.q.he.2,y,h.q.hr,h.q.hv.2,h.limit,h.bi,h.q.hL,ezr,lev]
   ·linarith only[pp3,h.bi,ez,av,A,h.q.hc,az,t,erz,h.q.hv.2,y,h.q.hv.1,ut,h.q.hX,h.q.hL,lev]
   ·linarith only[y,pp3,h.q.hi,h.q.hL,re,h.q.hc,ez,ezr,h.bi,h.q.hX,A,un,rb,h.limit,t,lev]
   ·linarith only[h.q.hi,ezr,erz,y,t,h.q.hv.2,pp3,A,h.bi,h.q.hL,h.q.he.2,h.q.hc,h.q.hX,h.q.hr,h.limit,lev]
  ·linarith only[h.q.hv.2,h.pay.pos,h.q.hv.1,h.q.hr,um,h.q.hc,erz,h.q.hX,rb,y,h.q.hL,h.bi,h.q.he.2,t,lev]
  ·linarith only[h.pay.pos,h.q.hr,erz,h.q.hX,t,h.q.hc,um,h.q.hv.2,rb,h.q.he.2,h.q.hL,y,h.q.hv.1,h.bi,lev]
  ·linarith only[kwz,h.pay.pos,t,h.q.hc,h.q.hX,A,y,h.q.he.2,h.q.hL,h.b0,h.q.hv.2,um,h.so,h.q.hi,lev]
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
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,hi,y⟩|⟨t,hi,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[h.bi,h.q.hv.2,h.q.hL,h.pay.pos,h.so,A,h.q.hK,h.q.he.2,h.q.hi,hg,s0,h.q.hX,um,h.q.hc,y,lev]
   ·linarith only[hg,s0,h.q.hL,h.q.hc,h.q.he.2,um,y,h.q.hX,A,h.q.hv.2,h.b0,h.so,h.pay.pos,t,h.q.hi,h.q.ha,lev]
  ·rcases hf with s0|s0
   ·linarith only[A,h.pay.pos,h.q.hL,h.so,h.b0,um,y,h.q.hX,h.q.hc,t,hg,h.q.hi,h.q.hv.2,s0,h.q.he.2,lev]
   ·linarith only[y,A,h.q.hc,h.pay.pos,h.q.he.2,h.q.hL,h.q.hi,s0,h.so,h.q.hv.2,um,h.b0,h.q.hX,h.q.ha,t,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hL,t,h.q.he.2,h.q.hc,h.so,y,h.q.hv.2,h.q.hX,h.q.hi,um,s0,A,h.b0,hg,h.pay.pos,lev]
   ·linarith only[h.q.hL,gr,hg,h.q.hc,h.q.hi,h.q.hX,h.so,s0,h.b0,A,h.q.hv.2,h.q.ha,h.pay.pos,y,um,h.q.he.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hL,h.q.hi,t,s0,h.bi,hg,h.q.hX,h.q.hv.2,um,y,h.pay.floor,h.q.he.2,h.q.ha,h.q.hc,A,hw,lev]
   ·linarith only[h.q.he.2,um,h.q.hL,hw,h.q.hi,h.bi,A,y,hg,h.pay.floor,h.q.ha,h.q.hX,t,h.q.hv.2,gr,h.q.hc,lev]
  ·rcases hf with s0|s0
   ·linarith only[hg,um,h.q.hL,h.q.hv.2,h.q.hi,t,hw,s0,A,h.q.hX,h.q.ha,h.q.he.2,h.q.hc,h.pay.floor,y,h.bi,lev]
   ·linarith only[h.q.hL,h.q.hi,A,y,hg,gr,um,h.q.hc,h.q.hv.2,h.q.he.2,h.q.ha,h.pay.floor,h.q.hX,t,hw,h.bi,lev]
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
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[t,h.pay.pos,um,hg,h.q.hc,h.b0,s0,lmu,h.q.hi,xmu,h.q.hv.2,A,h.q.ha,h.so,y,h.q.he.2,lev,hk]
    ·linarith only[hg,t,h.q.hv.2,h.b0,y,h.q.hi,h.so,h.q.he.2,h.pay.pos,A,hk,um,xmu,s0,h.q.hc,lmu,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.he.2,um,hg,xmu,h.so,l,hk,y,h.q.ha,h.pay.pos,h.q.hc,t,h.b0,A,s0,h.q.hi,h.q.hv.2,lev]
    ·linarith only[xmu,s0,um,l,h.so,h.q.hv.2,h.q.hc,t,h.q.he.2,hk,h.pay.pos,h.q.hi,hg,A,h.b0,lev,y]
   ·rcases nu with s0|s0
    ·linarith only[h.b0,A,hk,hg,h.q.hi,t,h.q.hv.2,lmu,h.so,s0,um,y,h.q.hc,xmu,h.q.he.2,h.q.ha,h.pay.pos,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.so,xmu,t,h.pay.pos,A,hk,h.q.hc,um,h.b0,h.q.hi,lmu,hg,y,s0,s1,h.q.he.2,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[s15,hk,A,s0,h.q.hc,t,y,lmu,hg,h.so,s1,h.q.he.2,xmu,h.pay.pos,h.q.hi,h.b0,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[ue,h.q.hi,h.b0,y,h.q.he.2,x,s0,hk,l,h.so,h.pay.pos,h.q.hc,re,g,A,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.b0,s07,h.pay.pos,A,h.q.hc,hk,y,x,l,g,h.q.hi,s05,h.so,h.q.he.2,s0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[s0,h.q.hv.1,g,hL,av,h.b0,h.q.he.2,y,hk,h.q.hi,ut,cm,lmu,xmu,h.pay.pos,h.q.ha,h.so,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.so,cm,xmu,s0,h.pay.pos,y,hk,h.q.hv.2,h.q.he.2,g,um,s1,A,h.b0,lmu,h.q.hi,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[h.b0,h.q.he.2,s0,y,h.pay.pos,hk,g,h.q.hi,h.q.hv.2,re,xmu,h.so,s21,A,um,s1,lev]
     ·linarith only[y,s2,h.so,re,um,s0,h.pay.pos,h.q.hv.2,xmu,cm,h.b0,h.q.hi,A,h.q.he.2,hk,s1,lev]
     ·linarith only[h.so,hk,y,um,re,h.q.he.2,s21,s0,s2,xmu,s1,A,h.q.hv.2,h.pay.pos,h.q.hi,h.b0,lev]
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
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[hg,h.q.hv.2,h.q.hv.1,h.q.ha,h.b0,h.so,t,hw,high.eq,lev]
   ·linarith only[h.b0,h.q.hv.1,h.so,high.eq,hw,t,h.q.hv.2,hg,h.q.ha,lev]
   ·linarith only[um,hg,high.eq,h.q.he.2,hw,h.q.hv.1,t,h.so,h.q.hc,h.q.hX,h.b0,h.q.ha,l,y,A,h.pay.pos,lev]
   ·linarith only[h.q.hX,h.pay.pos,h.q.hv.1,h.b0,h.q.hi,h.q.he.2,hg,high.eq,t,h.q.ha,la,h.q.hc,ut,av,h.q.hL,lev,y]
   ·linarith only[t,h.pay.pos,h.q.ha,l,h.q.hi,A,hg,h.so,h.q.hv.2,h.q.he.2,um,high.eq,y,h.b0,h.q.hX,h.q.hc,lev]
   ·linarith only[av,h.q.hL,la,h.q.hc,h.pay.pos,y,h.q.hv.1,high.eq,x,h.q.he.2,hg,t,ut,h.b0,h.q.hi,h.q.ha,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.bi,l,h.pay.floor,lm,h.q.he.2,h.q.hv.2,y,t,pp1,high.eq,h.q.hc,h.q.hX,lev,av,h.q.ha,g,s0]
     ·linarith only[y,h.bi,pp0,lm,h.q.ha,ut,h.q.hv.2,g,high.eq,h.q.hc,pp3,h.q.he.2,t,s0,l,h.q.hX,lev]
     ·linarith only[lm,s0,high.eq,h.q.hX,h.q.hi,h.bi,g,l,ut,pp3,h.q.he.2,h.q.ha,pp0,t,lev,h.q.hc,y]
     ·linarith only[h.bi,pp3,h.q.hv.2,h.q.he.1,um,t,y,s0,h.q.hc,h.q.hX,l,A,high.eq,h.q.ha,g,lm,lev]
     ·linarith only[h.q.he.1,h.q.hv.2,h.q.hX,lm,g,A,um,l,h.q.ha,high.eq,t,pp3,h.q.hc,s0,h.bi,y,lev]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[s01,h.q.hi,h.bi,s0,s05,high.eq,y,pp3,lev,h.q.hX,h.q.hc,l,high.w2,h.q.he.2,t,A,g]
     ·linarith only[pp2,high.w2,h.q.he.2,h.q.hi,s0,s01]
     ·linarith only[pp1,s0,h.q.hv.2,high.w2,s06,s01]
     ·linarith only[s06,h.q.hv.2,s01,s0,pp1,high.w2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[high.w5,h.q.hv.1,high.eq,h.bi,h.q.hi,t,y7,g,um,h.pay.pos,h.q.hX,pp1,high.w2,lev,h.q.hL,h.q.he.2,h.q.hc]
     ·linarith only[pp0,h.q.hi,high.w2,y7,h.q.he.2,high.w5,high.eq,ut,h.q.hX,h.q.hc,pp3,h.q.hv.1,t,g,h.q.hL,h.bi,lev]
     ·linarith only[t,lm,h.q.hL,h.q.hi,g,h.q.hv.2,high.eq,um,A,h.q.hX,y7,h.q.ha,pp3,h.bi,h.q.hc,h.q.he.2,lev]
     ·linarith only[pp1,A,h.bi,h.q.hv.2,h.q.he.1,lm,y,g,high.eq,h.q.hv.1,h.q.hc,um,h.q.hL,t,h.q.hX,pp3,lev]
     ·linarith only[pp3,h.q.he.1,A,h.bi,h.q.hv.2,um,y,h.q.hX,high.eq,g,pp1,h.q.hL,h.q.hc,lm,h.q.hv.1,t,lev]
    ·linarith only[h.q.he.2,g,h.q.hX,h.q.hv.2,ut,h.bi,um,high.eq,high.w5,high.w2,h.q.hv.1,h.q.hc,h.q.hL,ge8,y,h.pay.floor,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[cg,g,h.q.he.2,h.pay.pos,h.b0,y,h.q.hi,high.eq,h.q.hX,lm,ut,h.q.hL,av,A,la,high.w2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.ha,h.q.he.2,g,h.b0,h.q.hX,high.eq,h.q.hL,A,h.q.hi,h.pay.pos,high.w2,cm,h.q.hv.1,um,h.so,y,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,h.q.hX,high.eq,cg,h.q.hL,um,g,h.b0,h.q.ha,h.q.hi,y,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,high.w2,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
