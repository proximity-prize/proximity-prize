import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capG128xvolume0 {P:ℤ} (hp:128≤P):Rules53 .g P ⟨633913032426,408728946354,-570949024841,208613691267,263635296465,-472248986631,-127457539272,0,16238390392,0,0,5000000000030,-138395328767,0,13527475727,581722267,9365625583⟩:=by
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
   linarith only[erz,h.bi,y,ut,l,re,t,h.q.hK,h.q.hc,A,h.q.hi,x,h.q.hv.1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hr,erz,ut,h.q.hv.1,re,A,h.q.hc,y,t,h.q.hi,h.bi,lev]
  ·linarith only[h.q.hi,h.q.hr,h.bi,A,h.q.hX,erz,h.q.hv.1,t,h.q.he.2,y,h.q.hL,h.q.hc,um,lev]
  ·linarith only[A,h.q.hr,h.q.hL,t,h.q.hX,h.q.hv.1,um,h.q.he.2,h.bi,y,h.q.hi,erz,h.q.hc,lev]
  ·linarith only[h.q.hv.2,um,kwz,h.bi,h.q.hX,A,t,y,h.so,h.q.hi,h.q.hc,h.q.hL,h.q.he.2,lev]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,A,h.bi,h.so,h.q.hK,hg,h.q.hv.2,h.q.hL,s0,y,h.q.hX,lev,um]
   ·linarith only[h.q.hv.1,s0,h.q.ha,h.q.hc,um,A,t,h.b0,y,hg,h.bi,h.so,h.q.hX,h.q.he.2,h.q.hL,lev]
  ·rcases hf with s0|s0
   ·linarith only[um,h.so,hg,s0,h.q.hv.2,h.q.he.2,h.q.hc,t,h.q.hL,h.q.hX,A,h.q.hi,y,h.bi,lev]
   ·linarith only[h.so,h.b0,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.q.hL,t,h.bi,y,h.q.hc,s0,hg,A,ut,lev]
  ·rcases hf with s0|s0
   ·linarith only[t,hg,h.so,h.q.hv.2,y,h.b0,um,s0,h.q.he.2,A,h.bi,h.q.hX,h.q.hc,h.q.hL,lev]
   ·linarith only[t,h.so,A,s0,h.bi,h.q.he.2,h.q.hL,ef,av,y,h.q.ha,h.q.hX,her,cm,h.q.hi,lev]
  ·rcases hf with s0|s0
   ·linarith only[hw,um,s0,h.q.hc,hg,h.q.hi,A,h.q.hX,h.q.hL,h.q.he.2,y,t,lev,h.q.hv.2,h.bi]
   ·linarith only[h.q.hX,h.so,h.q.hL,ut,gr,h.q.he.2,hg,h.q.hc,y,hw,h.q.hv.2,A,h.q.hi,h.bi,lev]
  ·rcases hf with s0|s0
   ·linarith only[s0,hg,h.q.hL,t,h.bi,h.q.he.2,A,h.q.hc,y,um,h.q.hX,h.q.hv.2,hw,h.q.hi,lev]
   ·linarith only[ut,h.bi,y,cm,h.q.hX,hw,h.q.hv.2,gr,h.q.hi,A,h.q.he.2,her,t,h.q.hL,lev]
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
    ·linarith only[h.q.ha,um,xmu,y,h.so,hg,h.q.hc,h.b0,h.q.he.2,hk,h.bi,h.q.hv.1,A,s0,lmu,t,lev]
    ·linarith only[s0,um,h.q.he.2,h.q.hv.2,hg,t,A,lmu,h.q.hc,xmu,y,h.q.hi,hk,h.so,h.bi,lev]
   ·rcases nu with s0|s0
    ·linarith only[um,A,h.bi,s0,l,h.q.ha,xmu,h.q.hc,h.q.hv.1,hg,hk,h.so,t,y,h.q.he.2,h.b0,lev]
    ·linarith only[s0,xmu,h.q.hc,l,hk,um,y,h.q.he.2,t,hg,A,h.q.hi,h.so,h.bi,h.q.hv.2,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.b0,h.q.he.2,h.q.hv.1,h.so,um,h.q.hc,hg,t,s0,xmu,hk,h.bi,lmu,A,y,h.q.ha,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[y,h.bi,um,lmu,t,hg,hk,h.so,A,h.q.hc,s1,xmu,h.q.hr,s0,h.q.he.2,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[h.q.hv.2,h.so,t,s15,xmu,h.q.he.2,lmu,h.bi,s1,h.q.hc,A,hk,y,s0,hg,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hi,h.so,x,l,hk,y,h.q.he.2,A,re,s0,ut,h.bi,h.q.hc,g,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.so,y,g,s07,A,s0,h.q.hi,hk,h.q.hc,l,h.bi,s05,x,h.q.he.2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[A,hL,h.bi,h.q.ha,hk,h.so,s0,cm,ut,lmu,h.q.hv.1,h.q.hi,y,h.q.he.2,xmu,g,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[cm,s0,um,h.q.hv.2,xmu,h.so,hk,h.bi,lmu,A,y,s1,h.q.he.2,g,h.q.hi,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[h.q.he.2,hk,h.q.hv.2,re,y,s1,h.so,h.bi,um,xmu,A,s21,h.q.hi,s0,g,lev]
     ·linarith only[h.q.hv.2,re,s0,s1,um,xmu,h.so,hk,A,cm,h.q.he.2,h.bi,h.q.hi,s2,y,lev]
     ·linarith only[s0,s21,h.so,h.q.hi,A,s1,re,s2,hk,h.q.hv.2,h.bi,um,h.q.he.2,xmu,y,lev]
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
   ·linarith only[h.so,h.q.ha,high.eq,t,h.q.hv.2,hw,h.q.hv.1,h.b0,hg,lev]
   ·linarith only[t,high.eq,hw,h.q.ha,h.q.hv.2,h.so,h.q.hv.1,h.b0,hg,lev]
   ·linarith only[h.q.hv.1,A,high.eq,t,hg,hw,h.q.ha,h.q.he.2,h.q.hc,h.q.hX,h.bi,um,y,h.so,l,lev]
   ·linarith only[h.q.hi,h.b0,la,hg,t,h.q.hv.1,y,high.eq,h.so,A,h.q.hL,ut,h.q.hc,h.q.hX,h.q.he.2,lev]
   ·linarith only[um,h.q.he.2,h.bi,hg,y,l,h.q.hv.1,h.q.hX,h.q.ha,high.eq,h.so,h.q.hi,h.q.hc,t,A,lev]
   ·linarith only[ut,la,A,t,h.so,h.q.hi,h.q.hc,h.q.he.2,hg,y,x,h.b0,h.q.hv.1,h.q.hL,high.eq,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.bi,g,h.q.he.2,lm,h.q.hi,h.q.hc,high.eq,s0,A,y,l,h.q.hX,t,h.q.ha,ut,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[s05,t,s0,high.w2,A,h.q.he.2,g,h.q.hc,h.bi,h.q.hX,y,l,s01,h.q.hi,high.eq,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t,g,h.q.hX,h.q.hc,h.bi,h.q.he.2,h.q.hv.1,y7,ut,high.w5,h.q.hi,A,h.q.hL,high.w2,lev]
    ·linarith only[h.q.hX,y,h.q.hc,h.q.hL,h.q.hv.1,high.w2,A,h.bi,g,h.q.hi,h.q.he.2,ut,ge8,high.w5,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.so,h.q.hX,cg,h.q.hi,ut,lm,h.q.he.2,A,high.eq,high.w2,y,h.q.hL,g,h.bi,la,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[cm,A,high.eq,g,h.bi,um,h.so,h.q.hv.1,high.w2,h.q.ha,y,h.q.hL,h.q.hX,h.q.hi,h.q.he.2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.w2,um,y,h.q.hi,h.q.hv.1,g,cg,h.q.hL,h.q.ha,high.eq,A,h.so,h.bi,h.q.he.2,h.q.hX,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
