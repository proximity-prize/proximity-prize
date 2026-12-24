import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capF32xrange0:Rules53 .f 32 ⟨87865910227,27627759507,-147074630020,40627210011,50718319269,-45909558053,-18622639708,0,13942030207,17145086979,0,5000000000030,-32115084933,0,2329568133,0,759893754⟩:=by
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
   linarith only[rk,l,y,h.q.hc,t,ezr,h.bi,un,re,A,h.q.hr,h.so]
  ·linarith only[h.q.hc,h.q.hr,h.q.hv.2,h.q.hv.1,t,A,ut,y,h.bi,h.q.hL,erz,lev,h.q.he.1]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[A,h.q.hL,h.q.hc,h.so,ez,y,h.q.he.1,low,h.bi,kwz,ut,kz,lev]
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
   ·linarith only[h.q.hv.1,h.q.hc,hg,t,um,x,h.so,h.q.hL,h.q.ha,h.q.he.2,y,A,h.bi,h.q.hv.2,lev]
   ·linarith only[h.q.he.2,h.bi,h.q.hL,h.q.hv.2,t,y,hg,h.so,h.b0,h.q.hc,x,A,lev,um]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·linarith only[um,h.so,h.b0,h.q.he.2,A,s0,t,h.q.hL,h.bi,h.q.hc,y,hg,lev,h.q.hv.2]
    ·linarith only[h.q.hv.2,h.q.hL,s0,h.bi,um,y,hg,h.so,a1,h.q.hc,h.q.hv.1,A,h.q.ha,h.q.he.2,lev]
   ·rcases hf with s0|s0
    ·linarith only[l,s0,a1,y,um,h.bi,h.b0,h.q.hc,h.so,h.q.he.2,A,hg,h.q.hv.2,lev]
    ·linarith only[h.so,h.bi,um,h.q.hv.2,h.q.ha,h.q.he.2,hg,s0,A,y,l,h.q.hc,gr,lev,h.q.hi]
   ·rcases hf with s0|s0
    ·linarith only[h.bi,y,a1,um,h.q.hi,s0,h.q.hv.2,A,h.so,h.q.hc,h.q.he.2,h.q.hL,hg,lev]
    ·linarith only[a1,hg,h.q.hL,um,gr,y,h.q.he.2,h.q.hv.2,h.q.hi,h.so,h.q.hc,h.bi,A,lev]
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
    ·linarith only[h.bi,um,h.q.ha,h.so,t,y,A,hk,lmu,h.q.hv.2,s0,h.q.hv.1,hg,h.q.hc,h.q.he.2,lev]
    ·linarith only[lmu,h.q.hi,y,h.q.hv.2,s0,um,hg,h.q.hc,h.q.he.2,h.bi,t,h.so,hk,A,lev]
   ·rcases nu with s0|s0
    ·linarith only[l,h.q.hc,hk,h.q.ha,h.so,s0,h.q.hv.2,hg,um,t,A,h.bi,y,h.q.he.2,h.q.hv.1,lev]
    ·linarith only[hk,h.q.hv.2,A,h.q.hi,s0,hg,h.q.he.2,y,h.bi,um,t,h.so,h.q.hc,l,lev]
   ·rcases nu with s0|s0
    ·linarith only[t,y,um,hk,h.q.he.2,h.so,h.q.ha,s0,A,h.q.hc,h.q.hv.1,lmu,hg,h.bi,h.q.hv.2,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.he.2,ut,s1,h.bi,A,s0,t,h.so,y,hk,lmu,h.q.hv.2,h.q.hc,hg,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[h.q.he.2,hk,y,h.so,s0,lmu,h.q.hv.2,A,h.bi,t,s1,h.q.hc,hg,s15,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[s0,l,h.bi,ut,ie,h.q.hc,h.q.hr,y,A,g,re,h.q.hK,h.so,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s0,g,A,h.bi,s05,l,h.q.hv.2,h.q.he.2,h.q.hc,s07,hk,y,h.so,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[ut,h.b0,g,h.q.hr,hk,hL,y,h.bi,h.q.hv.2,h.so,s0,A,h.q.he.2,h.q.ha,cm,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.so,h.bi,lmu,A,g,h.q.hi,hk,cm,y,h.q.hv.2,h.q.he.2,s0,s1,lev,um]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[g,h.q.hv.2,s21,h.bi,h.q.hK,A,s0,h.so,y,re,h.q.hi,h.q.hr,um,s1,lev]
     ·linarith only[y,h.bi,s1,s11,cm,ut,s2,rv,h.q.he.2,h.q.hv.2,re,h.so,A,hk,lev]
     ·linarith only[h.bi,h.so,ut,y,s0,h.q.hv.2,s1,s21,re,h.q.hi,cm,h.q.hr,A,h.q.hK,lev]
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
   ·linarith only[h.q.hv.1,high.eq,t,h.b0,h.q.ha,hg,h.so,h.q.hv.2,hw,lev]
   ·linarith only[h.q.hv.2,hw,t,h.b0,h.so,h.q.ha,hg,high.eq,h.q.hv.1,lev]
   ·linarith only[um,h.q.ha,t,h.q.hv.1,l,high.eq,h.q.hv.2,h.bi,A,h.so,y,hg,h.q.he.2,h.q.hc,lev]
   ·linarith only[h.q.hL,h.q.he.2,A,h.so,h.q.hv.2,h.q.hv.1,t,high.eq,h.q.hc,um,h.bi,y,hg,h.q.ha,lev]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.hc,high.eq,t,h.q.ha,y,h.so,l,h.bi,h.q.he.2,hg,A,um,lev]
   ·linarith only[h.q.hv.1,la,h.q.hc,high.eq,hg,ut,h.q.he.2,h.so,ie,h.q.hL,t,A,y,h.q.ha,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[y,A,h.q.hv.2,ut,high.w2,t,lm,h.bi,g,h.q.hv.1,h.q.hc,high.eq,l,h.q.he.2,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[h.q.hv.2,s01,h.bi,s0,A,s05,y,g,h.q.hc,l,high.w2,t,h.q.he.2,high.eq,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.bi,h.b0,h.q.he.2,g,h.q.ha,y7,A,lm,h.q.hc,high.eq,ut,h.q.hL,h.q.hv.2,t,lev]
    ·linarith only[ge8,um,h.q.hL,h.q.hv.1,h.q.hc,g,h.bi,h.q.hv.2,A,y,high.w2,h.so,h.q.he.2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[cg,g,h.q.ha,A,h.so,h.q.hL,y,high.w2,h.q.he.2,h.q.hv.2,um,high.eq,h.bi,h.q.hv.1,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.hL,h.q.he.2,h.so,h.bi,cm,high.eq,y,h.q.hv.1,h.q.hv.2,h.q.ha,um,high.w2,g,A,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g,h.q.hv.1,A,h.q.he.2,high.w2,high.eq,h.q.ha,um,cg,y,h.bi,h.q.hv.2,h.q.hL,h.so,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
