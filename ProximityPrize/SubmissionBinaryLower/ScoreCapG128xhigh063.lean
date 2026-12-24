import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capG128xhigh0 {P:ℤ} (hp:128≤P):Rules53 .g P ⟨103608637587,79969008866,-224349924906,49183795728,62991167816,-41590744630,-30785211697,10614011145,3943585440,0,0,5000000000030,-32439414665,0,3002249513,103652453,2271598573⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   linarith only[h.q.hr,y,x,l,h.q.hc,erz,ezr,yn,h.q.he.1,un,A,h.so,h.b0,h.q.hi]
  ·linarith only[h.q.hi,t,h.q.hr,A,un,yn,h.bi,h.q.hc,h.q.he.1,ezr,h.q.hL,erz,h.q.hX,lev,y]
  ·linarith only[erz,h.q.hv.2,yn,h.q.hL,y,h.q.hc,h.q.hi,h.q.hr,h.bi,t,h.q.he.1,A,h.q.hX,um,lev]
  ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.hr,y,um,h.q.hi,h.bi,A,t,yn,h.q.he.1,h.q.hL,erz,lev]
  ·linarith only[h.q.hi,A,yn,y,h.q.hv.2,um,h.q.he.2,h.b0,h.q.hc,t,h.q.hX,kwz,h.q.hL,h.so,lev]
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
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,hi,y⟩|⟨t,hi,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[h.q.hL,h.bi,h.q.hK,h.q.he.2,h.q.hX,y,um,hg,h.q.hv.2,A,h.so,s0,h.q.hc,h.q.hi,yn,lev]
   ·linarith only[h.q.ha,h.q.hX,h.q.hi,h.q.he.2,h.q.hL,hg,s0,um,t,h.so,y,A,h.q.hv.2,h.q.hc,yn,h.b0,lev]
  ·rcases hf with s0|s0
   ·linarith only[s0,h.q.hv.2,h.q.he.2,h.q.hX,h.q.hi,h.q.hc,h.so,um,h.q.hL,hg,t,h.b0,y,A,lev,yn]
   ·linarith only[h.q.hc,h.q.hv.2,y,s0,h.b0,h.q.hL,h.q.hX,h.q.he.2,h.so,t,yn,A,h.q.hi,h.q.ha,av,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,h.q.hi,h.q.hv.2,um,h.q.he.2,h.q.hL,s0,A,t,h.q.hc,yn,h.q.hX,hg,h.b0,h.so,lev]
   ·linarith only[h.q.he.2,h.q.hi,av,un,h.q.hL,hg,h.q.hc,h.so,A,h.q.hX,h.q.hv.2,s0,yn,y,gr,h.b0,lev]
  ·rcases hf with s0|s0
   ·linarith only[t,h.q.hL,hw,h.q.hi,um,hg,h.bi,h.q.hv.2,yn,y,s0,h.q.hc,A,h.q.hX,lev,h.q.he.2]
   ·linarith only[h.q.hc,h.q.hL,hg,A,h.q.hX,hw,gr,ut,h.q.hi,h.so,h.q.hv.2,y,h.q.he.2,yn,h.b0,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hX,h.q.hc,h.q.hv.2,h.q.he.2,h.so,h.q.hi,hg,hw,A,h.b0,um,s0,h.q.hL,yn,y,lev]
   ·linarith only[h.q.hX,h.q.hr,gr,h.q.hi,t,yn,hw,ut,h.q.hv.2,y,cm,h.q.he.2,h.q.hL,h.bi,A,lev]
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
    ·linarith only[um,h.q.hv.2,yn,t,h.q.ha,hk,hg,h.q.hi,h.so,A,y,h.q.hc,lmu,h.q.he.2,h.b0,xmu,s0,lev]
    ·linarith only[h.q.hv.2,t,hg,hk,h.q.hc,yn,xmu,lmu,um,A,y,h.b0,h.q.he.2,h.so,s0,h.q.hi,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hc,um,A,l,y,hk,xmu,h.so,hg,yn,h.b0,s0,h.q.hv.2,h.q.ha,t,h.q.hi,h.q.he.2,lev]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.so,hk,xmu,h.b0,l,s0,y,um,hg,t,yn,A,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.so,yn,h.q.hi,t,s0,h.q.hc,xmu,h.b0,A,h.q.ha,um,lmu,hg,hk,y,h.q.he.2,h.q.hv.2,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[hg,lmu,s0,h.q.hc,h.b0,t,um,y,h.q.hr,yn,h.so,hk,A,s1,xmu,h.q.he.2,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[h.b0,y,hk,A,s15,h.so,t,h.q.hc,hg,xmu,yn,s1,s0,lmu,h.q.he.2,h.q.hv.2,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[g,h.q.hi,h.q.hc,h.q.hr,yn,x,h.so,y,s0,hk,A,re,h.b0,ut,l,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[l,s07,h.q.hi,h.q.hc,h.b0,g,s0,yn,x,A,h.so,h.q.he.2,hk,y,s05,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[g,h.q.hv.2,h.q.ha,A,ut,hk,h.q.hr,h.q.hi,h.q.he.2,h.so,hL,cm,yn,s0,h.b0,y,h.q.hX,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[s0,s1,lmu,g,xmu,cm,h.q.he.2,yn,y,A,h.so,h.q.hi,hk,h.b0,um,h.q.hv.2,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[h.q.hr,h.so,re,h.q.hi,h.q.hv.2,g,h.b0,xmu,s0,s21,hk,A,um,y,s1,yn,lev]
     ·linarith only[y,hk,h.q.hv.2,h.so,s1,h.q.hi,cm,A,h.q.hr,xmu,um,yn,h.b0,s0,s2,re,lev]
     ·linarith only[s0,re,h.q.hv.2,s2,h.so,xmu,h.b0,s1,um,yn,hk,h.q.hi,A,h.q.hr,y,s21,lev]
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
   ·linarith only[h.b0,h.q.hv.2,h.q.ha,high.eq,hg,hw,h.so,h.q.hv.1,t,lev]
   ·linarith only[t,high.eq,h.b0,h.q.ha,hw,h.q.hv.2,h.so,hg,h.q.hv.1,lev]
   ·linarith only[hw,hg,h.q.hc,t,h.q.he.2,A,h.so,h.q.hX,high.eq,h.b0,um,h.q.hv.2,yn,y,l,h.q.ha,lev]
   ·linarith only[h.q.hX,h.q.hL,h.b0,h.q.hi,h.so,hg,h.q.hc,av,un,h.q.he.2,h.q.hv.2,yn,y,A,t,high.eq,lev]
   ·linarith only[h.q.hi,um,h.q.ha,h.q.hv.2,h.q.he.2,A,high.eq,h.b0,h.q.hX,l,hg,h.q.hc,yn,h.so,t,y,lev]
   ·linarith only[h.q.he.2,h.so,yn,av,h.q.hL,high.eq,h.b0,h.q.hi,x,hg,y,h.q.hc,A,t,h.q.hv.2,un,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[A,h.bi,s0,yn,lm,h.q.hc,h.q.he.2,y,h.q.ha,ut,t,h.q.hX,g,high.eq,l,h.q.hv.2,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[t,high.w2,A,y,l,h.bi,high.eq,h.q.he.2,yn,s0,h.q.hi,h.q.hX,s05,g,h.q.hc,s01,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[high.w5,ut,h.bi,t,A,h.q.hi,h.q.hL,ay,g,yn,h.q.hc,h.q.he.2,high.w2,h.q.hX,y7,high.eq,lev]
    ·linarith only[h.q.hL,h.q.hv.2,h.q.hi,A,high.w5,h.q.hX,g,ge8,h.q.he.2,ut,h.q.hc,y,h.bi,yn,high.w2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.b0,h.q.hX,high.w2,ut,g,cg,yn,h.so,y,A,h.q.he.2,av,h.q.hi,high.eq,h.q.hv.2,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[g,cm,high.eq,um,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,A,y,h.q.hL,h.q.hi,high.w2,yn,h.so,h.q.ha,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.b0,g,h.q.he.2,high.w2,A,h.q.hL,h.q.ha,cg,y,h.q.hi,yn,h.q.hv.2,um,high.eq,h.so,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
