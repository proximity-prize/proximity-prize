import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capA64xvolume0:Rules53 .a 64 ⟨506703406920,283691944819,-450436913375,204035112161,170935735510,-374970846570,-79656831218,0,25864559753,0,0,5000000000030,-127562800648,19830500882,11347776052,14133763461,2848368711⟩:=by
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
   linarith only[y,ut,t,A,erz,x,h.q.hc,re,h.bi,h.q.hv.1,h.cz,h.so,l,h.q.hi]
  ·linarith only[l,h.q.hi,qz,h.bi,h.so,erz,um,t,y,x,h.q.hv.1,h.q.hc,A,lev,re]
  ·linarith only[h.q.hL,A,h.q.hr,h.bi,h.q.hv.1,ut,re,y,t,h.q.hX,h.q.hi,h.cz,erz,lev,h.q.hc]
  ·linarith only[um,h.q.hi,A,h.q.hL,erz,qz,h.q.hX,h.q.he.2,h.bi,h.q.hc,h.q.hv.1,t,y,h.q.hr,lev]
  ·linarith only[t,y,h.cz,h.q.hX,h.q.hr,h.q.hc,erz,h.q.hi,um,A,h.q.hL,h.bi,h.q.hv.1,h.q.he.2,lev]
  ·linarith only[x,h.q.hL,kwz,h.bi,h.cz,h.q.he.2,h.q.hv.1,y,ut,h.q.hc,A,t,h.so,ez,lev]
  ·linarith only[A,h.bi,y,h.q.he.2,kwz,ut,ez,h.q.hL,h.so,h.q.hv.1,h.q.hX,t,qz,h.q.hc,lev]
  ·linarith only[y,kwz,h.q.he.2,h.q.hv.2,h.bi,t,A,h.cz,h.q.hc,h.q.hL,h.q.hX,um,h.q.hv.1,h.so,lev]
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
   ·linarith only[s0,h.q.hv.2,h.q.hi,h.so,h.q.he.2,h.bi,h.q.hX,h.q.hc,hg,A,h.q.hK,um,h.cz,y,h.q.hL,lev]
   ·linarith only[h.q.ha,h.q.hc,um,h.q.hL,y,h.q.hX,A,h.q.he.2,s0,h.q.hv.1,h.bi,h.so,h.b0,t,h.cz,hg,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.cz,h.q.hc,t,h.q.he.2,h.bi,hg,s0,h.so,um,h.q.hL,A,h.q.hv.1,h.q.hX,y,h.q.hv.2,lev]
   ·linarith only[h.q.ha,h.so,y,j,h.cz,h.b0,A,h.bi,s0,um,h.q.hL,h.q.hv.1,h.q.hX,hg,h.q.he.2,h.q.hc,lev]
  ·rcases hf with s0|s0
   ·linarith only[hg,A,h.q.hv.2,h.so,s0,h.q.hv.1,t,h.bi,y,l,um,h.q.hc,h.q.he.2,h.q.hX,h.cz,lev]
   ·linarith only[h.so,y,h.cz,h.q.hi,hg,h.bi,gr,h.q.hv.2,l,h.q.he.2,um,A,h.q.hc,h.q.hX,t,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,A,h.q.hX,h.q.hv.2,h.bi,um,hg,h.so,h.q.he.2,h.q.hi,h.q.hK,h.cz,s0,h.q.hL,h.q.hc,lev]
   ·linarith only[gr,hw,h.q.hX,h.q.he.2,t,um,h.q.hv.2,y,A,h.q.hc,h.bi,h.cz,h.q.hL,h.q.hi,h.so,lev]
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
    ·linarith only[xmu,h.q.hc,t,y,A,h.bi,h.q.hv.1,um,hg,hk,h.q.ha,h.cz,lmu,h.b0,h.q.he.2,h.so,s0,lev]
    ·linarith only[h.cz,lmu,t,hk,h.q.hc,h.q.hv.2,h.bi,h.q.hv.1,s0,hg,xmu,y,A,um,h.q.he.2,h.so,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.so,h.b0,h.q.hv.1,s0,hk,h.q.he.2,h.q.ha,hg,y,xmu,l,um,h.q.hc,t,h.cz,A,h.bi,lev]
    ·linarith only[l,s0,h.q.hv.1,h.cz,A,h.so,hg,h.q.hc,y,h.q.he.2,um,t,xmu,h.q.hv.2,h.bi,hk,lev]
   ·rcases nu with s0|s0
    ·linarith only[lmu,y,xmu,h.q.he.2,t,h.cz,hk,h.q.hv.1,h.b0,h.so,hg,h.q.ha,A,h.bi,s0,um,h.q.hc,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lmu,um,t,h.q.hv.2,xmu,h.bi,A,hg,h.cz,y,h.q.he.2,h.q.hv.1,h.so,h.q.hc,s0,hk,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[h.bi,h.q.hv.2,h.q.he.2,s0,h.cz,A,xmu,hk,y,t,hg,h.so,lmu,s1,s15,h.q.hc,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[re,h.q.hc,x,l,hk,h.q.hi,h.so,A,h.q.he.2,s0,y,h.bi,h.cz,g,ut,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[y,hk,h.q.hc,s0,l,h.so,h.cz,g,h.bi,h.q.he.2,s07,A,h.q.hi,s05,x,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hk,ut,lmu,cm,y,h.q.he.2,A,h.cz,h.q.ha,hL,s0,h.bi,xmu,h.so,g,h.q.hi,h.q.hv.1,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.bi,s0,xmu,A,hk,h.q.hv.2,um,s1,g,h.cz,cm,y,h.q.hv.1,h.q.he.2,lmu,h.so,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[xmu,h.bi,s1,h.cz,A,h.q.he.2,g,h.q.hv.2,s21,re,y,s0,h.so,h.q.hi,ut,h.q.hK,lev]
     ·linarith only[A,h.q.hi,h.cz,ut,h.bi,rv,h.q.he.2,s11,s2,y,xmu,cm,hk,h.so,re,s1,lev]
     ·linarith only[cm,xmu,h.bi,h.cz,y,h.q.hv.2,s1,A,h.q.hK,h.so,s0,h.q.hi,re,h.q.he.2,s21,ut,lev]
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
   ·linarith only[high.eq,h.q.ha,hg,h.q.hv.2,h.so,hw,h.q.hv.1,t,h.b0,lev]
   ·linarith only[t,hw,h.q.hv.1,high.eq,h.q.ha,h.b0,h.so,hg,h.q.hv.2,lev]
   ·linarith only[h.q.ha,h.q.hX,hg,high.eq,h.cz,l,t,y,h.q.hv.1,um,h.q.he.2,h.bi,h.q.hc,A,h.so,hw,lev]
   ·linarith only[h.q.ha,h.q.hc,um,h.q.hL,h.q.hX,h.cz,y,h.so,t,h.q.he.2,hg,A,h.q.hv.1,h.bi,high.eq,h.q.hi,lev]
   ·linarith only[h.q.hi,high.eq,h.so,h.bi,um,h.q.ha,l,h.q.hc,A,hg,y,h.q.hv.1,h.q.he.2,h.q.hX,h.cz,t,lev]
   ·linarith only[t,h.q.hv.1,A,h.b0,h.cz,hg,h.q.hc,la,ut,h.q.hL,h.q.hi,h.so,y,high.eq,h.q.he.2,x,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[l,y,h.q.hv.2,s0,t,h.q.he.2,ut,h.cz,h.q.ha,g,A,h.q.hc,lm,h.q.hX,h.bi,high.eq,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[t,s0,high.eq,high.w2,h.cz,h.q.hi,h.bi,h.q.hc,l,h.q.he.2,y,s05,A,h.q.hX,s01,g,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hv.2,ut,A,y,g,h.cz,t,high.eq,h.q.ha,h.q.he.2,h.q.hc,h.bi,h.b0,h.q.hL,high.w5,h.q.hX,lev]
    ·linarith only[h.q.hv.1,ge8,h.q.he.2,h.so,h.q.hi,um,h.q.hX,h.cz,y,h.q.hc,A,h.q.hL,high.w2,h.bi,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.bi,h.cz,h.q.hX,h.q.hi,cg,h.q.hv.1,g,high.w2,um,h.so,h.q.ha,h.q.hL,y,A,high.eq,h.q.he.2,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.hX,g,h.q.hi,h.bi,h.cz,h.q.hL,high.eq,high.w2,h.so,cm,h.q.ha,h.q.he.2,A,um,h.q.hv.1,y,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y,A,g,h.q.hL,h.q.hi,h.so,h.q.he.2,h.q.hX,h.q.ha,high.eq,h.bi,h.cz,h.q.hv.1,um,cg,high.w2,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
