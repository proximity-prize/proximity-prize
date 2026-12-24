import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capP128xvariation0 {P:ℤ} (hp:128≤P):Rules53 .p P ⟨686255159432,559098567206,-1372510313722,340457005746,345798152206,-346583633010,-218641560019,0,38544957289,0,0,5000000000030,-167520817589,1986821754,7423591372,14847182744,15998764785⟩:=by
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
   linarith only[h.q.hc,h.b0,h.cz,l,x,y,t,erz,ezr,un,A,h.q.hr,h.so,h.q.hi]
  ·linarith only[qz,x,h.so,re,un,h.q.hc,h.b0,ez,ezr,erz,A,h.q.hi,y,lev,l]
  ·linarith only[h.q.hX,h.q.hr,erz,A,h.q.hL,ezr,h.q.hi,y,t,un,h.q.hc,h.bi,h.q.he.1,h.cz,lev]
  ·linarith only[y,h.q.hL,h.q.hv.2,h.q.hr,um,h.q.hi,qz,h.bi,erz,h.q.he.1,h.q.hX,h.q.hc,A,t,lev]
  ·linarith only[h.q.hv.2,h.q.hi,um,h.q.he.1,y,h.q.hc,h.q.hr,h.cz,h.q.hL,t,A,h.q.hX,h.bi,erz,lev]
  ·linarith only[h.q.he.2,kwz,h.q.hL,h.q.hi,h.q.hX,h.q.hc,h.cz,um,t,y,h.b0,h.so,A,h.q.hv.2,lev]
  ·linarith only[h.b0,um,h.q.hL,h.q.he.2,t,y,h.q.hi,kwz,qz,h.q.hX,h.q.hc,h.q.hv.2,A,h.so,lev]
  ·linarith only[kwz,t,h.q.hv.2,y,h.q.hL,h.q.hX,A,ut,h.q.he.2,h.cz,h.q.hi,h.q.hc,h.b0,lev,h.so]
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
   ·linarith only[um,h.cz,A,hg,h.q.he.2,h.q.hc,h.so,y,h.q.hX,h.q.hv.2,s0,h.q.hi,h.q.hK,h.b0,h.q.hL,lev]
   ·linarith only[h.q.ha,y,hg,h.q.hL,h.q.hX,h.q.hi,um,t,h.so,h.q.hc,h.q.he.2,A,h.b0,s0,h.cz,h.q.hv.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hc,h.b0,h.q.hi,h.q.hX,hg,hw,h.so,h.q.hL,s0,h.q.he.2,um,h.q.hv.2,y,A,h.cz,lev]
   ·linarith only[A,hg,um,h.q.hc,h.cz,h.q.hL,h.b0,h.q.hv.2,y,j,h.so,h.q.ha,h.q.hi,s0,h.q.hX,h.q.he.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[hg,y,h.q.hv.2,h.b0,t,h.q.hc,A,l,h.cz,h.q.hX,h.so,h.q.hi,s0,um,h.q.he.2,lev]
   ·linarith only[h.so,l,h.cz,h.q.hv.2,hg,y,h.q.he.2,h.b0,t,h.q.hc,s0,h.q.hX,h.q.hi,un,A,av,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,hg,h.b0,hw,h.q.hX,A,s0,h.q.hL,h.q.hv.2,h.q.hc,um,h.q.hi,h.q.he.2,h.cz,h.so,lev]
   ·linarith only[gr,hw,h.q.hX,t,um,A,h.q.hc,h.q.hv.2,y,h.bi,h.so,h.cz,h.q.hi,h.q.he.2,h.q.hL,lev]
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
    ·linarith only[h.q.hv.2,hk,y,h.cz,h.b0,h.q.hc,A,h.q.hi,h.q.he.2,h.so,xmu,hg,um,s0,t,lmu,h.q.ha,lev]
    ·linarith only[s0,h.q.hv.2,t,hg,hk,xmu,h.q.hc,h.so,lmu,y,A,h.cz,h.b0,um,h.q.he.2,h.q.hi,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.he.2,h.q.hv.2,um,xmu,h.so,hg,h.cz,hk,A,y,s0,h.q.hc,t,h.b0,l,h.q.ha,h.q.hi,lev]
    ·linarith only[A,h.so,xmu,h.q.hv.2,h.q.hi,hg,um,h.b0,h.q.hc,t,y,h.q.he.2,hk,s0,l,h.cz,lev]
   ·rcases nu with s0|s0
    ·linarith only[hg,h.cz,h.q.hi,h.q.he.2,h.q.hc,s0,t,xmu,A,y,h.q.hv.2,h.q.ha,hk,lmu,um,h.so,h.b0,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hc,h.q.hr,um,hk,hg,h.b0,h.cz,lmu,s1,t,h.q.he.2,A,h.so,y,s0,xmu,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[lmu,h.q.hv.2,h.so,h.q.he.2,s1,hk,xmu,t,s0,y,h.cz,s15,h.q.hc,h.b0,A,hg,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[um,h.q.hi,h.q.he.2,h.so,h.b0,y,x,h.q.hc,g,A,re,hk,s0,h.cz,l,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[y,l,h.so,hk,h.cz,h.q.he.2,h.q.hc,h.b0,s0,h.q.hi,A,x,s07,g,s05,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.cz,A,hk,h.q.hX,y,h.so,cm,hL,s0,h.q.hv.2,h.q.hr,h.q.he.2,h.q.ha,h.q.hi,h.b0,ut,g,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[um,h.q.he.2,lmu,h.q.hi,s0,h.b0,s1,h.so,y,g,cm,xmu,h.q.hv.2,h.cz,hk,A,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[hk,h.b0,h.q.hv.2,s0,h.q.hi,h.cz,xmu,s1,um,y,A,h.q.he.2,s21,h.so,g,re,lev]
     ·linarith only[A,hk,um,s1,h.so,y,xmu,h.q.he.2,h.cz,re,h.q.hv.2,h.q.hi,h.b0,s2,s0,cm,lev]
     ·linarith only[um,s0,h.q.hi,re,h.so,A,xmu,s2,y,h.cz,hk,h.b0,s21,h.q.he.2,s1,h.q.hv.2,lev]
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
   ·linarith only[t,h.q.hv.2,hg,hw,high.eq,h.b0,h.so,h.q.hv.1,h.q.ha,lev]
   ·linarith only[t,h.so,h.q.ha,h.q.hv.1,hg,h.b0,high.eq,hw,h.q.hv.2,lev]
   ·linarith only[t,l,high.eq,h.so,y,A,hg,h.q.hv.2,hw,h.q.ha,ut,h.q.hX,h.q.hc,h.q.he.2,h.b0,h.cz,lev]
   ·linarith only[h.q.he.2,t,h.cz,av,h.q.ha,y,high.eq,h.q.hX,h.q.hL,h.q.hc,h.q.hi,hg,h.q.hv.2,h.so,h.b0,A,lev]
   ·linarith only[h.q.hc,high.eq,un,h.cz,y,av,h.q.hv.2,l,h.so,A,hg,h.q.he.2,t,h.b0,h.q.hi,x,lev]
   ·linarith only[h.q.hv.2,t,h.b0,h.q.hL,high.eq,un,h.q.hc,h.q.hi,h.cz,x,hg,A,h.so,av,y,h.q.he.2,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.he.2,g,high.w2,s0,h.q.hc,A,h.cz,l,h.q.hX,h.bi,y,h.q.hi,high.w5,t,ut,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[s05,t,h.bi,h.q.he.2,h.cz,h.q.hc,g,A,h.q.hX,high.eq,high.w2,l,s0,y,h.q.hi,s01,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.bi,ut,h.q.he.2,h.q.hX,h.cz,A,t,h.q.hi,y,h.q.hv.2,high.w5,g,high.w2,h.q.hc,h.q.hL,lev]
    ·linarith only[h.cz,h.q.hi,h.q.hL,h.q.hv.2,high.w5,h.q.hX,high.w2,h.q.hc,A,ge8,h.bi,y,ut,h.q.he.2,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[A,h.q.hv.2,h.q.he.2,h.so,cg,ut,h.b0,high.w2,h.q.hX,h.q.ha,y,high.eq,h.q.hL,h.q.hi,h.cz,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.b0,un,high.eq,h.so,cm,g,h.q.hL,A,h.cz,h.q.he.2,high.w2,y,h.q.hi,av,h.q.hv.2,h.q.hX,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y,h.q.hL,h.so,h.q.hX,high.eq,h.q.hi,cg,ut,h.b0,A,h.q.ha,high.w2,h.q.hv.2,h.q.he.2,h.cz,cm,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
