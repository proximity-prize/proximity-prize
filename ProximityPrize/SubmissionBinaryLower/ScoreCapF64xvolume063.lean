import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capF64xvolume0:Rules53 .f 64 ⟨579838923386,377357648398,-541524743049,193870064954,254041220718,-447911284570,-83017302607,0,70186543627,0,0,5000000000030,-166853294554,0,12268727166,0,4022087650⟩:=by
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
   linarith only[ut,h.q.hv.1,l,h.bi,h.q.hc,h.q.hi,h.so,t,y,re,erz,A]
  ·linarith only[h.q.hi,erz,h.bi,h.q.hc,A,h.q.hL,y,re,t,h.q.hv.1,lev,ut,h.q.hr]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[h.q.hi,A,h.q.he.2,h.q.hc,ez,h.bi,low,h.q.hL,y,ut,kwz,h.so,lev]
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
   ·linarith only[x,h.so,hg,h.q.hL,h.q.hc,h.bi,h.q.hv.1,h.q.he.2,um,y,h.q.hi,t,A,h.q.ha,lev]
   ·linarith only[x,h.q.he.2,h.b0,h.so,h.bi,h.q.hL,A,um,y,t,h.q.hv.2,hg,h.q.hc,lev]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·linarith only[h.bi,h.q.hv.2,A,h.b0,h.q.hc,h.q.hL,s0,t,um,hg,y,h.so,h.q.he.2,lev]
    ·linarith only[h.q.he.2,um,s0,h.q.hL,h.so,h.q.hv.1,h.q.hc,hg,h.b0,y,h.bi,a1,h.q.ha,A,lev]
   ·rcases hf with s0|s0
    ·linarith only[h.bi,a1,s0,h.q.he.2,h.b0,l,h.q.hv.2,h.so,y,um,hg,A,h.q.hc,lev]
    ·linarith only[h.q.ha,h.so,um,hg,h.q.he.2,A,s0,h.q.hv.2,l,h.bi,h.q.hc,y,h.q.hi,gr,lev]
   ·rcases hf with s0|s0
    ·linarith only[h.q.hi,s0,um,h.q.hc,h.q.he.2,h.q.hv.2,y,h.bi,h.q.hL,hg,a1,A,h.so,lev]
    ·linarith only[hg,h.q.hc,a1,h.q.hi,y,gr,h.q.he.2,A,h.so,h.q.hL,um,h.bi,h.q.hv.2,lev]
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
    ·linarith only[h.so,h.b0,lmu,A,y,h.q.hc,h.bi,um,hk,h.q.ha,t,h.q.he.2,s0,hg,h.q.hv.1,lev]
    ·linarith only[h.q.hc,h.q.hv.2,h.so,h.q.hi,y,t,h.bi,lmu,A,h.q.he.2,hg,hk,s0,um,lev]
   ·rcases nu with s0|s0
    ·linarith only[l,hg,h.bi,h.so,h.b0,y,h.q.hv.1,hk,s0,um,h.q.he.2,h.q.hc,A,h.q.ha,t,lev]
    ·linarith only[h.q.hv.2,hk,l,A,um,h.q.he.2,y,t,h.q.hi,h.so,s0,h.q.hc,hg,h.bi,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.ha,hk,s0,h.so,h.q.hc,t,A,h.b0,um,h.bi,y,lmu,hg,h.q.hv.1,h.q.he.2,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[um,h.bi,A,h.so,hk,s0,h.q.he.2,y,h.q.hv.2,lmu,h.q.hc,t,s1,hg,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[s1,h.so,y,h.q.he.2,s15,A,h.q.hc,hk,s0,h.bi,lmu,h.q.hv.2,hg,t,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[g,A,ut,h.q.he.2,y,hk,l,h.so,re,s0,h.bi,h.q.hc,h.q.hi,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.so,h.q.hi,l,h.q.he.2,s07,h.q.hc,s0,A,y,hk,g,s05,h.bi,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.so,s0,h.q.hv.1,lmu,h.q.he.2,A,cm,ut,h.q.hr,h.bi,y,h.q.ha,hk,h.q.hi,g,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[hk,y,g,h.q.hi,h.bi,lmu,A,cm,h.so,s1,um,s0,h.q.he.2,h.q.hv.2,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[um,h.so,h.q.hi,s21,h.bi,y,h.q.hK,h.q.hv.2,s1,A,g,s0,h.q.he.2,re,lev]
     ·linarith only[A,rv,h.bi,h.q.hi,s1,s11,re,h.q.he.2,h.so,cm,y,s2,ut,hk,lev]
     ·linarith only[re,cm,A,ut,h.bi,h.so,s0,h.q.hK,h.q.hi,h.q.hv.2,s21,h.q.he.2,s1,y,lev]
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
   ·linarith only[high.eq,h.so,h.q.ha,h.b0,t,h.q.hv.2,hw,hg,h.q.hv.1,lev]
   ·linarith only[h.q.hv.2,h.q.ha,hw,h.b0,h.so,high.eq,t,hg,h.q.hv.1,lev]
   ·linarith only[y,h.so,h.q.he.2,hw,um,hg,A,l,h.bi,t,h.q.hv.1,h.q.ha,h.q.hc,high.eq,lev]
   ·linarith only[h.q.he.2,t,h.q.hL,h.so,A,h.bi,um,h.q.hc,high.eq,h.q.hi,y,h.q.hv.1,hg,h.q.ha,lev]
   ·linarith only[hg,h.q.ha,h.q.hv.1,high.eq,h.q.he.2,y,h.q.hc,A,l,t,um,h.so,h.bi,h.q.hi,lev]
   ·linarith only[h.q.hv.1,la,h.q.ha,A,hg,h.q.he.2,h.q.hL,h.q.hi,h.q.hc,ut,h.b0,y,high.eq,t,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hc,y,ut,l,h.bi,h.q.he.2,lm,t,s0,A,g,high.eq,h.q.ha,h.b0,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[t,high.eq,h.q.hi,high.w2,h.q.he.2,s01,h.q.hc,l,s05,h.bi,g,A,s0,y,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hi,A,h.q.he.2,h.q.hL,h.q.hv.1,ut,h.so,h.bi,g,y,t,high.w2,lev]
    ·linarith only[um,A,y,g,h.q.he.2,h.q.hi,ge8,h.so,h.bi,high.w2,h.q.hL,h.q.hc,h.q.hv.1,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[cg,h.so,high.w2,high.eq,g,y,h.q.he.2,h.q.hv.1,h.q.ha,h.q.hi,h.bi,A,um,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.bi,A,cm,high.w2,h.q.ha,high.eq,h.so,h.q.hv.1,h.q.hi,g,h.q.he.2,h.q.hL,um,y,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.bi,h.q.hi,um,h.q.hL,g,high.w2,h.q.ha,h.so,A,h.q.he.2,y,h.q.hv.1,high.eq,cg,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
