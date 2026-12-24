import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capP32brange00:Rules53 .p 32 ⟨47221844478,14763147999,-59153699170,25361517444,26258933956,-14813704136,-18826802558,0,3566257546,25077123760,0,5000000000030,-10307658280,5162257027,83737876,701502202,1311366729⟩:=by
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
   linarith only[h.so,rk,l,x,y,t,ezr,un,h.cz,A,re,h.q.hr,h.q.hc,h.bi]
  ·linarith only[re,h.q.hv.1,h.q.hv.2,h.q.hr,x,A,um,h.bi,l,h.q.hc,h.so,erz,qz,lev,y]
  ·linarith only[h.q.hX,erz,t,h.cz,h.q.hL,h.q.hc,h.q.hr,A,y,h.bi,h.q.hv.2,h.q.he.1,ut,h.q.hv.1,lev]
  ·linarith only[qz,h.q.hL,h.q.hv.2,h.q.hr,um,h.q.hc,h.q.hX,h.bi,erz,y,t,h.q.he.1,A,lev,h.q.hv.1]
  ·linarith only[h.q.he.1,h.q.hL,h.q.hv.1,A,h.q.hv.2,h.q.hX,y,h.q.hr,um,erz,h.bi,t,h.cz,h.q.hc,lev]
  ·linarith only[h.q.he.2,um,kwz,h.q.hv.1,h.q.hL,h.q.hX,h.q.hc,t,h.q.hv.2,A,h.so,y,h.bi,h.cz,lev]
  ·linarith only[h.so,t,um,h.q.hL,h.q.hc,h.bi,y,h.q.he.2,kwz,h.q.hX,qz,A,h.q.hv.1,h.q.hv.2,lev]
  ·linarith only[h.q.hX,h.q.hv.2,ez,h.cz,t,h.q.hv.1,h.bi,h.q.hL,h.so,kwz,A,y,uk,h.q.hc,lev]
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
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hL,h.so,h.bi,h.q.hX,h.q.hc,um,h.cz,s0,hg,y,A,h.q.hK,lev]
   ·linarith only[h.q.hv.1,ie,h.q.ha,h.so,h.q.hX,h.q.hL,A,h.q.hc,h.bi,s0,hg,h.cz,t,um,y,h.q.hv.2,lev]
  ·rcases hf with s0|s0
   ·linarith only[hw,ie,um,h.q.hL,h.cz,hg,h.q.hX,h.so,h.q.hc,s0,y,h.q.hv.2,h.bi,h.q.hv.1,A,lev]
   ·linarith only[y,h.q.hX,hg,h.cz,h.bi,ie,h.q.hc,h.so,um,s0,h.q.hv.2,h.q.ha,A,h.q.hL,j,h.q.hv.1,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.1,t,s0,h.bi,hg,A,h.q.hX,um,ie,y,h.so,h.q.hc,h.q.hv.2,l,h.cz,lev]
   ·linarith only[hg,gr,h.so,A,h.cz,h.q.hX,h.q.hv.2,h.q.hv.1,h.q.he.1,t,h.bi,y,ut,l,h.q.hc,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.so,h.q.hX,h.q.hc,h.q.hL,s0,A,h.q.hv.2,h.cz,h.bi,hg,um,y,hw,h.q.hv.1,h.q.he.1,lev]
   ·linarith only[h.q.hc,hg,y,h.bi,h.q.he.1,h.q.hL,hw,A,h.q.hv.2,ut,h.q.hX,h.q.hv.1,gr,h.cz,h.so,lev]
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
    ·linarith only[s0,h.q.hc,h.cz,lmu,t,y,h.q.hv.2,h.so,A,ie,h.q.hv.1,h.bi,um,xmu,hg,hk,h.q.ha,lev]
    ·linarith only[h.q.hv.1,h.q.hc,lmu,s0,h.bi,y,h.q.hv.2,A,h.so,hg,h.cz,um,t,xmu,h.q.he.1,hk,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.bi,l,h.q.ha,y,hg,s0,h.q.hc,h.so,h.q.hv.1,ie,hk,h.q.hv.2,h.cz,t,A,um,xmu,lev]
    ·linarith only[um,l,h.bi,h.q.hc,h.so,s0,y,hk,xmu,h.q.hv.1,hg,h.q.hv.2,t,A,h.q.he.1,h.cz,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hc,h.q.hv.1,hg,A,um,h.so,xmu,hk,h.cz,lmu,h.bi,h.q.ha,s0,ie,h.q.hv.2,y,t,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[t,hg,h.cz,h.q.he.1,um,hk,y,h.q.hc,s0,h.bi,h.q.hv.1,h.so,lmu,A,xmu,h.q.hv.2,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[y,h.so,h.bi,A,h.cz,hk,s15,xmu,h.q.hv.2,s0,h.q.hc,s1,t,s16,hg,lmu,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[re,A,h.q.hc,x,h.q.hr,h.bi,h.cz,l,h.so,h.q.hv.1,y,g,ut,hk,ie,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[h.q.hv.2,h.bi,h.cz,s0,s05,g,h.q.hc,A,x,s07,h.so,hk,s06,y,l,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[cm,lmu,s0,g,av,ie,xmu,hk,y,hL,h.q.ha,h.q.he.2,A,h.so,h.bi,h.q.hv.1,h.cz,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[cm,xmu,g,A,y,s0,um,h.q.hv.1,h.so,s1,lmu,h.q.he.1,h.cz,h.q.hv.2,hk,h.bi,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[g,s2,lev]
     ·linarith only[xmu,h.q.hv.1,h.q.hv.2,h.q.he.1,hk,um,A,s21,s1,h.bi,h.cz,s0,y,h.q.hr,g,h.so,lev]
     ·linarith only[s1,xmu,h.q.hv.1,um,s0,h.q.hr,y,h.so,h.q.hv.2,A,s2,hk,cm,h.q.he.1,h.cz,h.bi,lev]
     ·linarith only[s0,xmu,s1,A,s2,h.bi,y,hk,h.q.hv.1,s21,h.cz,h.q.hv.2,h.so,h.q.hr,um,h.q.he.1,lev]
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
   ·linarith only[hw,h.q.hv.1,high.eq,h.so,h.b0,hg,h.q.ha,t,h.q.hv.2,lev]
   ·linarith only[h.b0,h.so,hg,t,h.q.hv.2,h.q.ha,h.q.hv.1,high.eq,hw,lev]
   ·linarith only[um,l,h.q.ha,A,t,h.q.hX,h.q.hc,hg,hw,h.so,high.eq,h.q.he.2,h.q.hv.1,ie,h.cz,y,lev]
   ·linarith only[h.q.hc,h.q.he.1,t,h.cz,high.eq,h.q.ha,hg,A,h.q.hL,h.so,h.q.hX,y,h.q.hv.1,h.q.hv.2,h.bi,um,lev]
   ·linarith only[hg,ut,h.q.hv.1,h.q.ha,x,l,la,h.bi,h.q.hc,h.cz,h.so,t,high.eq,A,ie,y,lev]
   ·linarith only[A,h.so,h.q.hc,ut,la,t,high.eq,h.q.hv.1,h.q.ha,h.cz,h.bi,h.q.hL,ie,y,x,hg,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[high.w5,h.cz,l,h.q.hX,h.bi,h.q.ha,h.q.hc,s0,t,g,h.q.he.2,high.eq,ie,y,ut,A,lev]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[t,A,high.eq,l,h.q.hX,h.q.hc,s06,s05,h.cz,s01,h.q.hv.2,h.bi,g,y,s0,lev,high.w2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[A,h.q.hc,ie,h.q.he.2,y,h.bi,h.q.hX,h.q.hL,g,lm,ut,h.b0,high.w2,high.eq,h.cz,t,lev]
    ·linarith only[high.w5,h.q.hc,A,y,ut,h.q.ha,h.q.he.1,h.bi,ge8,h.q.hv.2,high.eq,h.b0,h.q.hX,g,h.cz,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.cz,h.q.hv.1,g,y,high.eq,um,h.so,h.q.hv.2,h.q.hX,h.q.ha,h.q.he.1,h.bi,high.w2,A,h.q.hL,cg,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.hL,h.cz,g,h.so,lm,ut,h.bi,h.q.hv.1,A,la,y,h.q.he.2,ie,high.eq,h.q.hX,cm,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hv.2,high.w2,y,h.q.hv.1,high.eq,h.q.he.1,ut,h.q.hX,h.bi,h.q.hL,cm,h.cz,h.q.ha,cg,A,h.so,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
