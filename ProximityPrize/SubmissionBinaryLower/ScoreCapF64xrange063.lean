import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capF64xrange0:Rules53 .f 64 ⟨100972026619,33011854818,-173526656631,47026732101,56888012530,1378338258,-19642462629,0,16950227129,0,0,5000000000030,-39273071458,0,2755673280,0,941679285⟩:=by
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
   linarith only[t,h.q.he.1,un,A,h.q.hr,h.bi,h.q.hc,ezr,l,h.so,y,rk]
  ·linarith only[h.q.hv.2,y,erz,h.q.hc,h.q.hr,ezr,t,h.q.hL,h.bi,A,h.q.he.1,lev,h.q.hv.1]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[low,h.q.hL,kz,h.q.he.1,kwz,h.q.hv.1,ut,A,h.q.hv.2,h.bi,y,h.q.hc,lev]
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
   ·linarith only[h.q.he.1,hg,h.q.hv.2,h.so,h.q.hc,h.q.ha,h.q.hL,h.b0,um,x,y,A,h.bi,t,lev]
   ·linarith only[y,h.q.hv.2,h.b0,h.q.hL,hg,h.bi,um,h.q.hc,ie,A,h.so,t,x,lev]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·linarith only[t,ie,um,s0,hg,h.q.hc,h.q.hL,A,h.bi,y,h.so,h.b0,h.q.hv.2,lev]
    ·linarith only[hg,s0,h.q.ha,h.q.hL,y,h.q.hc,um,A,ie,h.so,h.bi,a1,h.q.hv.2,h.b0,lev]
   ·rcases hf with s0|s0
    ·linarith only[l,a1,h.q.hc,s0,ie,A,h.bi,h.so,y,h.b0,hg,um,h.q.hv.2,lev]
    ·linarith only[s0,um,h.q.hv.2,h.q.hc,h.q.he.1,y,A,h.so,gr,l,hg,h.q.hi,h.q.ha,h.bi,lev]
   ·rcases hf with s0|s0
    ·linarith only[h.q.hv.2,s0,h.q.hc,um,h.bi,hg,h.so,h.q.hi,A,h.q.hL,h.q.he.1,a1,y,lev]
    ·linarith only[h.bi,y,h.q.hi,um,h.q.hv.2,a1,h.q.hc,h.q.he.1,hg,A,h.q.hL,gr,h.so,lev]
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
    ·linarith only[t,ie,h.so,h.q.ha,h.bi,hk,lmu,h.q.hi,h.q.hc,hg,A,y,um,s0,h.q.hv.2,lev]
    ·linarith only[h.q.hv.2,h.q.hi,lmu,y,t,h.q.he.1,A,h.so,h.bi,hk,um,hg,h.q.hc,s0,lev]
   ·rcases nu with s0|s0
    ·linarith only[A,s0,h.so,h.bi,hg,y,h.q.hi,h.q.ha,h.q.hc,um,l,hk,h.q.hv.2,t,ie,lev]
    ·linarith only[t,h.q.hc,l,y,um,h.bi,h.so,hk,hg,A,h.q.hv.2,h.q.hi,s0,h.q.he.1,lev]
   ·rcases nu with s0|s0
    ·linarith only[t,s0,y,h.q.hi,A,hk,h.bi,ie,h.q.hc,um,hg,h.q.ha,lmu,h.so,h.q.hv.2,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.bi,A,hk,lmu,s1,y,ie,s0,h.q.hc,ut,h.q.hv.2,h.so,hg,t,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[s16,A,hg,s1,t,h.bi,h.so,y,h.q.hc,hk,s15,s0,lmu,h.q.hv.2,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[ut,g,h.q.hr,l,re,s0,y,h.q.hK,ie,h.bi,A,h.q.hc,h.so,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s0,h.so,s06,l,h.q.hv.2,h.bi,y,h.q.hc,s07,A,hk,s05,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hL,av,g,hk,s0,h.q.hv.2,h.so,cm,re,h.bi,ie,y,h.q.ha,A,h.q.hi,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[s0,cm,um,h.so,lmu,A,hk,s1,g,h.q.he.1,h.q.hi,h.bi,h.q.hv.2,y,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[h.q.hv.2,h.q.hi,h.so,s0,h.q.hK,h.q.he.1,y,h.q.hr,s1,h.bi,A,s21,g,um,lev]
     ·linarith only[s2,s0,ut,ie,rv,cm,A,s1,re,h.bi,h.so,hk,s11,y,lev]
     ·linarith only[s1,h.q.hi,h.q.hv.2,h.so,h.q.hK,ut,h.q.he.1,s0,y,cm,h.bi,s21,A,h.q.hr,lev]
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
   ·linarith only[t,h.so,hg,hw,h.q.hv.1,h.q.ha,h.b0,high.eq,h.q.hv.2,lev]
   ·linarith only[hg,h.q.ha,h.so,high.eq,h.q.hv.2,t,h.b0,h.q.hv.1,hw,lev]
   ·linarith only[h.so,A,um,h.q.ha,h.bi,y,h.q.hc,hg,h.q.he.2,h.b0,ie,t,l,high.eq,lev]
   ·linarith only[h.q.hL,h.q.he.1,um,A,y,h.so,h.bi,h.q.ha,high.eq,h.q.hc,h.q.hv.2,t,h.q.hi,hg,lev]
   ·linarith only[h.so,h.q.he.1,A,h.q.ha,h.bi,high.eq,h.b0,t,h.q.hv.2,um,h.q.hc,l,hg,y,lev]
   ·linarith only[h.q.hL,A,h.q.hv.1,h.bi,h.q.hc,av,ie,la,h.so,ut,y,t,hg,high.eq,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[ie,h.bi,y,l,h.q.he.2,A,t,ut,h.q.hc,high.eq,g,lm,high.w2,h.q.hv.1,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[t,h.q.hv.2,high.w2,s01,h.bi,y,g,l,s06,A,s0,s05,h.q.hc,high.eq,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y,A,ie,h.q.he.2,ut,h.bi,h.q.hc,h.q.hv.1,h.q.hL,h.so,t,g,high.w2,lev]
    ·linarith only[h.q.hv.2,h.q.hv.1,g,um,h.so,h.bi,A,ge8,y,h.q.hL,high.w2,h.q.he.1,h.q.hc,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[cg,g,high.eq,A,h.q.he.1,high.w2,h.so,h.q.hv.1,h.bi,h.q.hv.2,y,h.q.ha,h.q.hL,um,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.ha,cm,A,um,high.w2,h.bi,h.so,h.q.he.1,h.q.hv.1,g,h.q.hL,high.eq,h.q.hv.2,y,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.bi,um,g,h.q.hL,h.q.hv.2,h.so,y,h.q.hv.1,A,high.eq,high.w2,h.q.he.1,h.q.ha,cg,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
