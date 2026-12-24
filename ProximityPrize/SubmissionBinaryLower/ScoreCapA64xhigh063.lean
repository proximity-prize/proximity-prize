import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capA64xhigh0:Rules53 .a 64 ⟨24200945711,24200945711,-81816386468,19409894392,21498299933,-16707250073,-4791049879,0,11772878442,31571788781,0,5000000000030,-18468063016,5650981650,1085152274,0,941830275⟩:=by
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
   linarith only[h.b0,h.q.hr,y,kz,l,h.q.hi,h.cz,ezr,h.so,h.q.he.1,A,un,h.q.hc]
  ·linarith only[un,y,A,h.so,h.q.he.1,h.b0,kz,h.q.hi,h.q.hr,qz,l,ezr,h.q.hc]
  ·linarith only[ezr,h.q.hc,h.q.hr,A,y,t,h.q.he.1,lev,un,erz,h.q.hL,h.q.hi,h.cz]
  ·linarith only[erz,t,qz,um,h.q.hL,h.q.hc,A,h.q.hr,h.q.hv.2,h.q.hi,y,h.q.he.1,lev]
  ·linarith only[h.q.he.1,y,h.cz,h.q.hi,h.q.hr,um,A,h.q.hL,h.q.hv.2,erz,h.q.hc,t,lev]
  ·linarith only[y,A,h.q.hL,h.q.hi,kwz,ut,h.q.hv.2,h.q.hc,t,ez,h.cz,kz,lev]
  ·linarith only[h.q.he.2,um,kwz,qz,y,A,h.so,t,h.q.hv.2,h.b0,h.q.hc,h.q.hL,h.q.hi,lev]
  ·linarith only[um,y,kwz,h.q.hi,h.q.hc,h.q.hv.2,t,h.cz,h.q.hL,A,h.b0,h.q.he.2,h.so,lev]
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
   ·linarith only[h.q.hi,s0,h.q.hv.2,y,h.q.hc,h.q.hL,h.q.hK,um,h.b0,A,h.so,h.q.he.1,h.cz,hg,lev]
   ·linarith only[h.b0,ie,A,y,hg,h.q.hv.2,h.so,h.q.hc,h.q.ha,um,h.cz,h.q.hi,t,h.q.hL,s0,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,h.b0,ie,A,t,h.q.hc,h.cz,h.q.hi,h.so,h.q.hv.2,um,hg,h.q.hL,s0,lev]
   ·linarith only[um,A,ie,y,h.cz,j,h.b0,h.q.hi,h.so,s0,h.q.hL,h.q.hv.2,hg,h.q.hc,h.q.ha,lev]
  ·rcases hf with s0|s0
   ·linarith only[y,h.q.hi,l,s0,um,h.cz,h.so,h.q.hc,ie,h.b0,t,h.q.hv.2,lev,A,hg]
   ·linarith only[y,h.q.hi,h.q.hv.2,h.q.he.1,h.q.hc,gr,A,h.so,hg,h.b0,t,h.cz,l,um,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.he.1,h.q.hc,um,y,h.q.hK,h.so,A,hg,h.q.hv.2,h.q.hL,h.q.hi,s0,h.b0,h.cz,lev]
   ·linarith only[um,h.b0,h.q.he.1,h.q.hv.2,A,h.cz,t,gr,hw,y,h.so,h.q.hi,h.q.hL,h.q.hc,lev]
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
    ·linarith only[h.b0,h.q.hv.2,t,A,y,hg,h.q.hi,um,s0,hk,h.q.ha,h.so,h.cz,lmu,h.q.hc,ie,lev]
    ·linarith only[um,hg,t,s0,h.q.hv.2,lmu,h.cz,y,h.q.hc,h.q.hi,h.q.he.1,hk,h.so,h.b0,A,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.cz,h.q.hi,l,A,h.so,h.q.ha,hg,h.b0,um,y,ie,hk,h.q.hc,s0,t,h.q.hv.2,lev]
    ·linarith only[y,h.q.he.1,l,h.q.hi,A,h.q.hc,h.q.hv.2,um,hk,hg,t,h.b0,h.so,s0,h.cz,lev]
   ·rcases nu with s0|s0
    ·linarith only[s0,h.q.ha,h.b0,h.q.hv.2,um,y,h.q.hi,h.cz,ie,h.so,t,hg,h.q.hc,A,hk,lmu,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[A,lmu,s1,h.q.hc,h.b0,h.q.hv.2,hg,um,s0,y,hk,h.cz,t,h.so,h.q.he.1,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[h.b0,h.so,h.cz,t,hg,y,s16,A,lmu,h.q.hc,s1,s15,s0,hk,h.q.hv.2,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[s0,h.q.hK,ut,g,A,h.b0,h.q.hi,h.so,h.q.he.1,h.q.hc,l,h.q.hr,y,h.cz,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.b0,s06,y,h.q.hc,l,s0,hk,A,h.so,s07,s05,h.cz,h.q.hi,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hk,y,h.q.hi,h.q.hv.2,re,h.so,s0,av,hL,h.q.ha,g,A,ie,cm,h.b0,h.cz,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[s0,A,g,h.q.he.1,h.q.hv.2,h.b0,h.so,lmu,h.cz,hk,um,cm,h.q.hi,y,s1,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[s0,A,um,s1,h.q.hv.2,h.q.he.1,g,h.b0,h.cz,h.q.hi,h.so,y,h.q.hK,s21,h.q.hr,lev]
     ·linarith only[y,re,h.b0,cm,hk,s1,s0,h.cz,rv,A,ut,ie,s2,h.so,h.q.hi,lev]
     ·linarith only[h.q.hi,h.b0,y,s0,h.q.hr,h.q.hK,ut,cm,h.q.he.1,h.so,h.q.hv.2,A,s21,h.cz,s1,lev]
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
   ·linarith only[h.so,h.q.ha,h.q.hv.1,h.b0,hw,hg,t,high.eq,h.q.hv.2,lev]
   ·linarith only[t,h.b0,h.q.hv.1,hg,h.q.hv.2,high.eq,h.so,hw,h.q.ha,lev]
   ·linarith only[t,h.q.ha,hw,l,h.b0,ie,hg,A,y,h.q.hc,h.so,h.q.he.2,high.eq,h.cz,um,lev]
   ·linarith only[t,y,h.q.hv.2,high.eq,h.q.hc,h.q.hi,h.so,um,h.b0,h.q.ha,h.cz,h.q.he.1,h.q.hL,hg,A,lev]
   ·linarith only[h.so,hg,t,A,h.cz,um,high.eq,h.b0,l,h.q.ha,h.q.hc,h.q.he.1,h.q.hv.2,h.q.hi,y,lev]
   ·linarith only[t,h.b0,A,h.q.hL,hg,h.q.he.1,ie,y,un,h.cz,h.so,h.q.hv.1,av,high.eq,h.q.hc,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hc,s0,high.w2,h.q.hi,y,t,h.cz,h.q.he.1,A,l,lm,high.eq,ut,g,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[h.q.hi,s05,l,h.cz,t,high.eq,h.q.hc,high.w2,A,s06,s01,s0,y,g,lev]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t,h.b0,h.q.hi,high.w2,h.q.hv.1,A,g,h.cz,um,h.so,h.q.he.1,y,h.q.hc,h.q.hL,lev]
    ·linarith only[h.q.hi,high.w2,ge8,y,h.q.hc,um,h.q.hv.1,h.so,A,h.cz,h.b0,h.q.hL,g,h.q.he.1,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.he.1,high.eq,h.q.hi,A,um,h.cz,h.q.hL,cg,h.so,high.w2,y,h.q.ha,h.q.hv.2,g,h.b0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[um,g,h.q.hv.2,y,h.q.he.1,high.w2,h.so,h.q.ha,cm,A,h.cz,h.q.hi,h.b0,h.q.hL,high.eq,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.so,h.q.he.1,A,h.q.hv.2,g,h.b0,y,high.eq,h.q.hi,h.q.hL,h.q.ha,um,h.cz,cg,high.w2,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
