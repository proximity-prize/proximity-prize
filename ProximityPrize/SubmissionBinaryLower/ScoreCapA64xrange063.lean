import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capA64xrange0:Rules53 .a 64 ⟨93704957989,29511250341,-166517349865,48650525146,51087512130,-53747427141,-12095708898,0,28364683779,50299122433,0,5000000000030,-44429162771,13786708225,2597885611,0,2269174702⟩:=by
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
   linarith only[A,h.q.hr,un,l,re,h.cz,t,ezr,h.so,y,h.bi,rk,h.q.hc]
  ·linarith only[h.q.hr,re,ez,h.bi,h.so,un,A,ezr,h.q.hc,l,qz,t,y,lev]
  ·linarith only[h.q.hv.1,h.q.hc,erz,h.bi,y,t,A,h.q.he.1,h.q.hr,h.q.hL,h.q.hv.2,ezr,h.cz,lev]
  ·linarith only[h.q.hL,qz,h.q.hc,h.bi,h.q.hr,h.q.he.1,um,t,h.q.hi,h.q.hv.2,y,A,erz,lev]
  ·linarith only[h.q.hr,t,um,h.q.he.1,h.bi,y,h.q.hL,erz,h.q.hv.2,h.q.hi,h.q.hc,h.cz,A,lev]
  ·linarith only[h.so,h.q.he.1,t,h.cz,h.bi,kwz,kz,ut,A,h.q.hc,ez,h.q.hL,y,lev]
  ·linarith only[t,h.q.hv.2,h.q.he.2,um,h.q.hc,y,h.q.hL,h.q.hi,kwz,A,h.so,h.bi,qz,lev]
  ·linarith only[t,um,h.q.hc,h.bi,A,h.cz,kwz,h.q.hv.2,h.q.hL,y,h.q.he.2,h.q.hi,h.so,lev]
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
   ·linarith only[h.q.hL,h.q.hc,h.q.he.2,um,A,h.bi,h.cz,h.q.hK,hg,h.q.hi,y,h.so,h.q.hv.2,s0,lev]
   ·linarith only[um,h.q.ha,y,h.bi,h.so,h.q.he.2,h.b0,hg,h.q.hv.2,h.q.hL,A,s0,t,h.q.hc,h.cz,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hc,um,s0,h.cz,hg,h.b0,A,h.q.he.2,h.so,y,h.bi,h.q.hL,t,h.q.hv.2,lev]
   ·linarith only[h.q.hc,y,h.cz,um,hg,h.bi,h.q.he.2,h.b0,h.q.ha,h.q.hv.2,s0,h.q.hL,h.so,A,j,lev]
  ·rcases hf with s0|s0
   ·linarith only[um,h.so,hg,h.q.hv.2,s0,h.q.he.2,h.q.hc,t,h.b0,h.bi,y,l,h.cz,lev,A]
   ·linarith only[h.bi,h.q.hc,t,y,l,h.so,h.q.he.2,A,um,h.cz,gr,h.q.hi,h.q.hv.2,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,hg,h.q.hv.2,h.q.hc,um,h.q.hK,h.so,h.cz,s0,A,h.q.he.2,h.bi,h.q.hL,h.q.hi,lev]
   ·linarith only[t,h.q.hv.2,h.q.he.2,A,y,h.q.hi,h.so,um,hw,gr,h.cz,h.bi,h.q.hL,h.q.hc,lev]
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
    ·linarith only[h.q.hv.2,h.so,h.q.he.2,A,t,um,y,hk,s0,h.cz,lmu,h.q.hc,h.q.hi,hg,h.q.ha,h.bi,lev]
    ·linarith only[h.q.hv.2,h.q.hc,hk,t,h.bi,lmu,A,y,s0,h.cz,hg,um,h.so,h.q.he.2,h.q.hi,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.ha,l,h.q.hv.2,h.q.he.2,h.q.hi,A,hg,h.q.hc,y,h.cz,s0,h.so,t,um,h.bi,hk,lev]
    ·linarith only[l,h.q.hi,h.q.hc,hk,A,h.bi,h.q.he.2,um,h.cz,h.q.hv.2,y,t,hg,h.so,lev,s0]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hi,t,hg,lmu,h.q.hv.2,s0,h.q.hc,h.cz,h.q.he.2,h.bi,h.so,y,A,um,hk,h.q.ha,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[um,s0,h.bi,s1,t,h.so,lmu,h.q.hv.2,A,hg,hk,y,h.cz,h.q.he.2,h.q.hc,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[hk,h.q.he.2,h.so,s0,h.bi,A,h.q.hv.2,y,h.q.hc,s15,s1,hg,t,h.cz,lmu,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hc,ie,h.so,re,A,h.q.hK,y,s0,l,ut,h.bi,h.cz,g,h.q.hr,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.so,l,g,h.cz,h.q.hc,h.q.he.2,s0,hk,h.bi,s07,h.q.hv.2,s05,y,A,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[A,y,hk,h.cz,s0,h.so,h.q.hv.2,h.q.hr,h.q.ha,cm,h.bi,hL,h.q.he.2,ut,h.b0,g,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.bi,y,hk,h.so,h.q.hv.2,um,h.q.he.2,s1,lmu,s0,cm,A,h.cz,g,h.q.hi,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[h.bi,A,h.cz,s21,s1,h.q.hv.2,h.q.hr,um,h.q.hK,h.so,h.q.hi,s0,y,re,g,lev]
     ·linarith only[ut,s0,s11,re,ie,h.so,rv,s1,A,s2,h.cz,h.bi,y,hk,cm,lev]
     ·linarith only[h.so,cm,y,ut,s1,re,s0,h.cz,h.q.hv.2,h.q.hr,h.bi,h.q.hi,h.q.hK,s21,A,lev]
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
   ·linarith only[h.q.hv.2,h.so,high.eq,hw,h.q.ha,h.q.hv.1,h.b0,t,hg,lev]
   ·linarith only[t,high.eq,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,h.b0,hw,hg,lev]
   ·linarith only[high.eq,h.q.ha,l,A,h.q.hc,h.q.hv.2,h.bi,t,um,hw,y,h.q.he.2,h.so,hg,h.cz,lev]
   ·linarith only[h.cz,h.q.hv.2,hg,h.q.ha,um,h.so,h.q.hc,A,y,h.q.hL,h.bi,high.eq,t,h.q.he.2,h.q.hi,lev]
   ·linarith only[h.q.hi,h.so,h.cz,h.q.he.2,h.q.ha,y,h.q.hv.2,hg,h.bi,high.eq,t,um,A,l,h.q.hc,lev]
   ·linarith only[h.q.hL,h.q.hv.2,av,h.b0,ut,t,h.cz,y,hg,A,high.eq,h.q.hc,ie,la,h.q.ha,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[y,high.eq,l,t,h.cz,ie,h.q.hv.1,A,g,h.bi,ut,lm,h.q.he.2,h.q.hc,high.w2,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[h.cz,t,s05,g,high.eq,l,h.bi,s0,high.w2,h.q.hv.2,h.q.hc,s01,y,h.q.he.2,A,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.cz,h.q.he.2,A,h.so,um,high.w2,h.q.hv.1,t,h.q.hL,h.q.hv.2,h.bi,y,g,h.q.hc,lev]
    ·linarith only[h.q.he.2,ge8,h.bi,high.w2,g,h.q.hc,A,um,h.cz,y,h.q.hv.2,h.q.hL,h.q.hv.1,h.so,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.bi,h.q.ha,cg,h.q.hL,high.eq,A,h.cz,h.so,high.w2,g,h.q.hv.2,y,h.q.he.2,um,h.q.hv.1,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[g,h.so,h.bi,h.q.ha,h.q.he.2,h.cz,high.w2,h.q.hL,high.eq,A,cm,h.q.hv.1,h.q.hv.2,um,y,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.w2,h.q.hL,h.q.hv.1,y,g,high.eq,h.so,A,h.q.hv.2,h.q.ha,h.cz,cg,h.q.he.2,h.bi,um,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
