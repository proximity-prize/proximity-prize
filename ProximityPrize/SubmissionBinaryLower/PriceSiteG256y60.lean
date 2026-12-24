import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rG256y60p0 {P:ℤ} (hp:256≤P):Rules53 .g P ⟨1379528681,1379528681,-1331708218,322538383,777461857,-637134172,-227833198,0,34394842,171948838,20000000,135916846,-416367200,2120,40790127,27310403,19030846⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.hv.2
  have K:=h.cz
  have M:=h.q.hr
  have N:=h.pay.floor
  have Q:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,B,A,ur,ue,yn,D,K,ezr,erz,kz,l,x,y,h.oddLimit]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[lev,J,M,B,D,N,K,F,I,ez,ezr,erz,az,ar,t,y,s01]
   ·linarith only[lev,M,Q,B,A,ur,D,rb,K,F,I,ezr,erz,ar,t,y,s01]
   ·linarith only[lev,J,M,Q,B,ut,D,K,F,I,ezr,erz,az,ar,t,y,s03]
   ·linarith only[lev,M,Q,A,ur,yn,D,rb,K,F,I,ezr,erz,ar,t,y,h.oddLimit,s03]
   ·linarith only[lev,J,M,B,ut,D,K,F,I,ezr,erz,az,ar,t,y,s02,s03]
   ·linarith only[lev,h.q.hi,J,A,un,D,rb,K,F,I,ez,ezr,erz,ar,t,y,s03]
   ·linarith only[lev,h.q.hi,J,A,un,D,rb,K,F,I,ez,ezr,erz,ar,t,y,s03]
  ·linarith only[lev,J,B,ut,D,N,rb,K,F,I,ez,ezr,erz,az,ar,t,y]
  ·linarith only[lev,M,Q,B,ut,ur,D,rb,K,F,I,ezr,erz,az,ar,t,y]
  ·linarith only[lev,h.q.he.2,B,A,uv,uk,ue,D,N,K,F,I,kz,kwz,az,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.pay.pos
  have F:=h.q.he.2
  have I:=h.q.ha
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.b0
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,h.q.hi,M,h.q.hv.2,h.q.hK,I,F,h.so,A,uv,h.q.hc,B,N,J,K,her,lf,y,s0]
   ·linarith only[lev,M,I,F,h.so,D,A,uv,av,uk,h.q.hc,cm,B,N,J,K,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·linarith only[lev,h.q.hi,M,I,h.so,D,A,uv,h.q.hc,cm,B,N,J,ef,gr,her,t,y,x]
   ·linarith only[lev,M,I,F,h.so,D,A,uv,cm,B,N,J,K,ef,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,M,I,F,D,A,uv,ue,cm,B,N,K,ef,gr,her,lf,z2,y2,l]
   ·linarith only[lev,M,I,F,D,A,uv,ue,cm,B,N,J,K,ef,gr,her,lf,z3,y]
  ·linarith only[lev,M,I,F,D,A,uv,ue,cm,B,N,J,K,ef,gr,her,lf,t,y]
  ·linarith only[lev,M,I,F,D,A,uv,ue,cm,B,N,J,K,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  have N:=h.pay.floor
  have Q:=h.q.hi
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,I,R,D,J,B,A,uv,uk,ue,F,N,K,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,I,D,J,B,A,uv,ue,F,rb,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,R,D,J,B,A,uv,ue,F,N,rb,K,hs,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,I,D,J,B,A,uv,ue,F,rb,K,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,R,D,J,B,A,uv,ue,cm,rb,K,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,I,D,J,B,A,uv,ue,F,rb,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,Q,I,J,B,A,uv,ur,ue,cm,K,hs,rv,l,x,y,g,s1]
     ·have s16:1≤e:=by have:=Q;omega
      have s17:=hv s1
      linarith only[lev,Q,I,D,J,B,A,ut,ue,cm,K,hs,rv,l,x,y,g,s17]
    ·linarith only[lev,Q,I,J,B,uv,uk,ue,cm,rb,K,hs,rv,l,x,y,g,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,I,R,D,J,B,A,uv,ue,F,cm,N,K,hs,hL,hX,lmu,g,y,s0]
   ·linarith only[lev,I,D,J,B,A,uv,ue,F,rb,K,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hX
  have F:=h.q.he.2
  have I:=h.pay.floor
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.q.ha
  have N:=h.b0
  have Q:=h.q.hi
  have R:=h.q.hv.2
  have S:=h.mains60
  have U:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[lev,N,A,B,ut,uv,av,ue,U,K,hg,high.eq,lm,la,lb,y,t,l,x]
   ·linarith only[lev,N,F,A,B,ut,uv,av,ue,U,I,K,J,hg,high.eq,la,y,t,x]
   ·linarith only[lev,N,F,A,B,ut,uv,av,U,I,K,D,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,Q,N,h.q.hv.1,M,F,h.q.hs,A,ut,av,U,K,J,D,hg,high.eq,la,y,t]
   ·linarith only[lev,N,F,A,B,ut,uv,av,U,I,K,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,Q,N,h.q.hv.1,M,F,A,ut,av,U,K,J,hg,high.eq,lm,la,y,t,x]
   ·rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[lev,M,F,A,av,cm,I,K,D,high.w2,high.w5,lm,g,y,t,l,s01,s1]
     ·linarith only[lev,R,F,av,cm,I,K,D,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s11]
    ·linarith only[lev,M,ut,av,cm,K,D,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s02,s03]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,Q,F,ut,av,cm,K,D,high.eq,high.w5,lm,g,y,t,l,s0,s03,s1]
     ·have s16:1≤e:=by have:=Q;omega
      linarith only[lev,Q,F,ut,cm,K,D,high.eq,high.w2,high.w5,g,y,t,l,s03,s1,s11,s15]
    ·linarith only[lev,R,M,A,ut,av,cm,K,D,high.w2,high.w5,lm,g,y,t,l,s03,s04]
    ·linarith only[lev,A,ut,uv,av,cm,K,D,ie,high.w2,high.w5,lm,g,y,t,l,s03,s04]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,N,M,F,A,uv,cm,I,K,J,D,high.w2,high.w5,lm,la,g,y7,eq7,s01]
     ·linarith only[lev,N,A,B,ut,uv,av,cm,K,J,D,high.w2,high.w5,la,g,y7,eq7,s02,s03]
     ·linarith only[lev,F,A,ut,uv,av,cm,I,K,J,D,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,N,M,A,ut,av,cm,K,J,D,high.w2,high.w5,lm,la,g,y7,eq7,s02,s04]
     ·linarith only[lev,M,A,ut,av,cm,I,K,J,D,high.w2,high.w5,lm,g,y7,eq7,s03,s04]
    ·linarith only[lev,R,M,F,A,ut,av,cm,I,K,J,D,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,F,A,ut,uv,av,K,J,D,high.eq,lm,la,g,cg,y,s0,s01,s1]
    ·linarith only[lev,N,F,A,ut,uv,av,K,D,high.eq,lm,la,g,cg,y,s0,s01,s1,s12]
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[lev,M,F,A,av,I,K,J,D,high.w2,high.w5,lm,g,cg,y,s01,s1,s2]
     ·linarith only[lev,R,F,av,I,K,J,D,high.eq,high.w2,high.w5,lm,g,cg,y,s01,s1,s21]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,A,B,ut,uv,av,K,J,D,high.eq,lm,la,g,cg,y,s02,s03,s1]
    ·linarith only[lev,N,M,A,B,uv,av,K,D,high.eq,lm,la,g,cg,y,s02,s03,s1,s12]
    ·linarith only[lev,M,ut,av,K,J,D,high.eq,high.w2,high.w5,lm,g,cg,y,s01,s02,s03,s1]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,M,F,A,B,uv,av,I,K,J,D,high.eq,lm,la,g,cg,y,s1]
    ·linarith only[lev,N,M,F,A,B,uv,av,I,K,D,high.eq,lm,la,g,cg,y,s1,s12]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,Q,F,ut,av,K,J,D,high.eq,high.w5,lm,g,cg,y,s0,s03,s1,s2]
     ·have s26:1≤e:=by have:=Q;omega
      linarith only[lev,Q,F,ut,K,J,D,high.eq,high.w2,high.w5,g,cg,y,s03,s1,s2,s21,s25]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,A,B,ut,uv,av,K,J,D,high.eq,lm,la,g,cg,y,s02,s04,s1]
    ·linarith only[lev,N,M,A,B,uv,av,K,D,high.eq,lm,la,g,cg,y,s02,s03,s1,s12]
    ·linarith only[lev,R,M,A,ut,av,K,J,D,high.w2,high.w5,lm,g,cg,y,s03,s04,s1]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,A,B,ut,uv,av,K,J,D,high.eq,lm,la,g,cg,y,s02,s03,s1]
    ·linarith only[lev,N,M,A,B,uv,av,K,D,high.eq,lm,la,g,cg,y,s02,s03,s1,s12]
    ·linarith only[lev,Q,A,ut,uv,av,K,J,D,high.w2,high.w5,lm,g,cg,y,s03,s04,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[lev,N,F,A,ut,uv,av,K,J,D,high.eq,lm,la,g,cg,y,s0,s01,s1]
    ·linarith only[lev,N,M,F,A,uv,av,ue,K,high.w5,lm,la,g,cg,y,s0,s01,s12,s13]
    ·linarith only[lev,N,F,A,uv,av,cm,K,J,D,high.w2,high.w5,lm,la,g,y,s0,s01,s1]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[lev,N,M,A,B,ut,av,K,J,D,high.eq,lm,la,g,cg,y,s02,s03,s1]
    ·linarith only[lev,N,M,A,B,uv,av,ue,K,high.eq,lm,la,cg,y,s02,s03,s1,s12,s13]
    ·linarith only[lev,N,M,A,ut,av,cm,K,J,D,high.w2,high.w5,lm,la,g,y,s02,s03,s1]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[lev,N,F,A,B,ut,uv,av,I,K,J,D,high.eq,lm,la,g,cg,y,s1]
    ·linarith only[lev,N,M,F,A,B,uv,ue,I,K,high.w2,high.w5,lm,la,g,cg,y,s12,s13]
    ·linarith only[lev,N,F,A,B,ut,av,cm,I,K,J,D,high.w2,high.w5,lm,la,g,y,s1]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[lev,N,A,B,ut,uv,av,K,J,D,high.eq,lm,la,g,cg,y,s02,s03,s1]
    ·linarith only[lev,N,A,B,ut,uv,av,ue,K,high.w2,lm,la,cg,y,s02,s04,s1,s12,s13]
    ·linarith only[lev,N,M,A,ut,av,cm,K,J,D,high.w2,high.w5,lm,la,g,y,s02,s04,s1]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[lev,N,A,B,ut,uv,av,K,J,D,high.eq,lm,la,g,cg,y,s02,s03,s1]
    ·linarith only[lev,N,A,B,ut,av,ue,I,K,high.w2,lm,la,g,cg,y,s03,s1,s12,s13]
    ·linarith only[lev,Q,N,M,A,ut,av,cm,K,J,D,high.w2,high.w5,lm,la,g,y,s03,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,N,M,F,A,B,uv,ue,I,K,J,D,high.w2,high.w5,lm,la,g,cg,y]
theorem rG256y60p1 {P:ℤ} (hp:256≤P):Rules53 .g P ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,B,J,A,un,ue,yn,D,K,ezr,erz,kwz,t,l,x,y]
  ·linarith only[lev,B,J,A,un,ue,yn,D,K,F,I,ezr,erz,kwz,t,y,h.oddLimit]
  ·linarith only[lev,B,J,A,un,yn,D,K,F,I,ez,ezr,erz,kz,kwz,t,y]
  ·linarith only[lev,B,J,A,un,yn,D,K,F,I,ez,ezr,erz,kz,kwz,t,y]
  ·linarith only[lev,B,J,h.q.he.2,A,yn,D,K,F,I,ez,ezr,erz,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hX
  have I:=h.q.hi
  have J:=h.q.hv.2
  have K:=h.so
  have M:=h.cz
  have N:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,N,J,h.q.hK,B,K,A,un,uv,yn,h.q.hc,M,D,F,hg,her,y,s0]
   ·linarith only[lev,N,J,h.q.hK,h.q.ha,B,K,A,un,uv,ue,yn,h.q.hc,M,D,F,hg,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,I,N,K,A,un,uv,ue,yn,cm,M,D,her,t,y,x,h.oddLimit,s0]
    ·linarith only[lev,I,h.b0,J,h.q.ha,B,K,A,un,av,yn,h.q.hc,M,D,hg,t,y,x,s0]
   ·linarith only[lev,I,N,B,K,A,un,uv,yn,cm,M,D,F,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,I,N,B,K,A,un,uv,yn,cm,M,D,F,ef,gr,her,y2,l]
   ·linarith only[lev,I,N,B,K,A,un,uv,ue,yn,cm,M,D,F,gr,her,z3,y]
  ·linarith only[lev,I,N,B,K,A,un,uv,ue,yn,cm,M,D,F,ef,gr,her,y]
  ·linarith only[lev,I,N,J,B,K,A,uv,yn,cm,M,D,F,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hv.2
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=D;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,K,Q,B,I,A,uv,yn,N,J,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,F,K,B,I,A,un,uv,yn,N,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,Q,B,I,A,uv,yn,N,cm,J,hs,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,D,F,K,B,I,A,uv,yn,N,J,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,Q,B,I,A,uv,ue,yn,cm,J,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,D,F,B,I,A,uv,ue,yn,cm,J,hs,rv,lmu,xmu,t,y,g,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·linarith only[lev,D,F,B,I,ut,uv,av,ue,ay,cm,J,hs,rv,l,x,y,g,s0]
    ·linarith only[lev,F,re,I,uv,ue,yn,cm,J,hs,rv,hL,l,x,y,g,s0,s01]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,K,Q,B,I,A,un,uv,yn,N,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0]
   ·linarith only[lev,D,F,B,I,A,un,uv,yn,cm,J,hs,rv,hL,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.hi
  have M:=h.so
  have N:=h.b0
  have Q:=h.bi
  have R:=h.q.hc
  have S:=h.vCases
  have U:=h.mains60
  have V:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[lev,N,D,B,M,A,uv,ay,R,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,N,D,B,M,A,uv,ay,R,J,I,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,N,D,B,M,A,uv,ay,R,J,F,hg,high.eq,hw,high.w2,la,y,t,l]
   ·rcases splitGap53 V (by decide) (115) with s0|s0
    ·linarith only[lev,N,D,B,M,ut,uv,av,yn,R,J,I,F,hg,high.eq,la,y,t,s0]
    ·rcases step53 k (143) with s1|s1
     ·linarith only[lev,N,D,B,M,ut,uv,av,yn,R,J,I,F,hg,high.eq,la,y,t,s0,s1]
     ·rcases splitGap53 V (by decide) (116) with s2|s2
      ·linarith only[lev,N,D,B,M,A,un,uv,ay,R,J,I,F,hg,high.eq,la,y,t,s1,s2]
      ·rcases step53 k (144) with s3|s3
       ·linarith only[lev,N,D,B,M,ut,uv,av,yn,R,J,I,F,hg,high.eq,la,y,t,s2,s3]
       ·rcases splitGap53 V (by decide) (117) with s4|s4
        ·linarith only[lev,K,N,D,B,M,A,uv,ay,R,J,I,F,hg,high.eq,la,y,t,s3,s4]
        ·rcases step53 k (145) with s5|s5
         ·linarith only[lev,N,D,B,M,A,uv,ay,R,J,I,F,hg,high.eq,high.w2,la,y,t,s4,s5]
         ·rcases splitGap53 V (by decide) (118) with s6|s6
          ·linarith only[lev,N,D,B,M,A,un,uv,ay,R,J,I,F,hg,high.eq,la,y,t,s5,s6]
          ·linarith only[lev,N,D,B,M,A,un,uv,ay,R,J,I,F,hg,high.eq,high.w2,la,y,t,s6]
   ·linarith only[lev,K,N,D,B,M,A,uv,ay,R,J,hg,high.eq,high.w2,la,y,t,l,x]
   ·rcases S with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,N,D,B,M,A,uv,yn,R,J,I,hg,high.eq,high.w2,la,y,t,x,s0]
    ·have s06:1≤e:=by have:=K;omega
     rcases splitGap53 V (by decide) (89) with s1|s1
     ·linarith only[lev,K,N,D,B,M,A,uv,ay,R,J,I,hg,high.eq,la,y,t,x,s1]
     ·linarith only[lev,K,N,D,B,M,A,uv,ay,R,J,I,hg,high.eq,high.w2,la,y,t,x,s1]
   ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[lev,K,Q,D,B,uv,ay,cm,J,F,high.eq,high.w2,high.w5,g,y,t,l,s0,s1]
     ·linarith only[lev,Q,D,B,av,yn,cm,J,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s11]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,Q,ut,av,ay,cm,J,F,ie,high.eq,high.w2,high.w5,g,y,t,l,s01,s02,s1]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,ut,ay,cm,J,F,high.eq,high.w2,g,y,t,l,s02,s1,s11,s15]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,Q,B,ut,av,yn,cm,J,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,ut,ay,cm,J,F,high.eq,high.w2,high.w5,g,y,t,l,s1,s11,s15]
    ·linarith only[lev,K,Q,ut,ay,cm,J,F,ie,high.eq,high.w2,lm,g,y,t,l,s0,s01,s02]
    ·linarith only[lev,K,Q,ut,ay,cm,J,F,ie,high.eq,high.w2,lm,g,y,t,l,s0,s01,s02]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·rcases h.fix with s1|⟨s1,s11,s12⟩
      ·linarith only[lev,K,Q,D,B,uv,ay,cm,J,I,F,high.eq,high.w2,high.w5,g,y7,eq7,s0,s1]
      ·linarith only[lev,Q,D,B,av,yn,cm,J,I,F,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s11]
     ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·linarith only[lev,Q,ut,uv,av,ay,cm,J,I,F,ie,high.eq,high.w2,high.w5,g,y7,eq7,s02,s1]
      ·have s16:1≤e:=by have:=K;omega
       linarith only[lev,K,Q,B,ut,ay,cm,J,I,F,high.eq,high.w2,g,y7,eq7,s02,s1,s11,s15]
     ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·linarith only[lev,Q,B,ut,av,yn,cm,J,I,F,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·have s16:1≤e:=by have:=K;omega
       linarith only[lev,K,Q,B,ut,ay,cm,J,I,F,high.eq,high.w2,high.w5,g,y7,eq7,s1,s11,s15]
     ·linarith only[lev,K,Q,ut,ay,cm,J,I,F,ie,high.eq,high.w2,lm,g,y7,eq7,s0,s01,s02]
     ·linarith only[lev,K,Q,ut,ay,cm,J,I,F,ie,high.eq,high.w2,lm,g,y7,eq7,s0,s01,s02]
    ·linarith only[lev,K,Q,B,M,A,un,uv,ay,cm,J,I,F,high.eq,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,D,B,M,un,uv,ay,J,I,F,high.eq,high.w2,la,g,cg,y,s0,s1]
    ·linarith only[lev,N,D,B,M,un,uv,ay,J,F,high.eq,high.w2,la,g,cg,y,s0,s1,s12]
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[lev,K,Q,D,B,uv,ay,J,I,F,high.eq,high.w2,high.w5,g,cg,y,s0,s1,s2]
     ·linarith only[lev,Q,D,B,av,yn,J,I,F,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s21]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,D,B,M,A,un,uv,ay,J,I,F,high.eq,high.w2,la,g,cg,y,s1]
    ·linarith only[lev,K,N,D,B,M,A,uv,ay,J,F,high.eq,high.w2,la,g,cg,y,s1,s12]
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,Q,ut,av,ay,J,I,F,ie,high.eq,high.w2,high.w5,g,cg,y,s01,s02,s1,s2]
     ·have s26:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,ut,ay,J,I,F,high.eq,high.w2,g,cg,y,s02,s1,s2,s21,s25]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,D,B,M,A,un,uv,ay,J,I,F,high.eq,high.w2,la,g,cg,y,s1]
    ·linarith only[lev,K,N,D,B,M,A,uv,ay,J,F,high.eq,high.w2,la,g,cg,y,s1,s12]
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,Q,B,ut,av,yn,J,I,F,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s2]
     ·have s26:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,ut,ay,J,I,F,high.eq,high.w2,high.w5,g,cg,y,s1,s2,s21,s25]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,D,M,A,uv,yn,J,I,F,high.eq,high.w2,lm,la,g,cg,y,s02,s1]
    ·linarith only[lev,N,D,M,A,uv,yn,J,F,high.eq,high.w2,lm,la,g,cg,y,s02,s1,s12]
    ·linarith only[lev,K,Q,ut,ay,J,I,F,ie,high.eq,high.w2,lm,g,cg,y,s0,s01,s02,s1]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,D,M,A,uv,yn,J,I,F,high.eq,high.w2,lm,la,g,cg,y,s02,s1]
    ·linarith only[lev,N,D,M,A,uv,yn,J,F,high.eq,high.w2,lm,la,g,cg,y,s02,s1,s12]
    ·linarith only[lev,K,Q,ut,ay,J,I,F,ie,high.eq,high.w2,lm,g,cg,y,s0,s01,s02,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[lev,N,D,B,M,un,uv,ay,J,I,F,high.eq,high.w2,la,g,cg,y,s0,s1]
    ·linarith only[lev,K,Q,B,M,uv,av,ay,cm,J,high.eq,high.w2,la,g,y,s0,s1,s12,s13]
    ·linarith only[lev,K,Q,B,M,uv,ay,cm,J,I,F,high.eq,high.w2,lm,la,g,y,s0,s1]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[lev,K,N,D,B,M,A,uv,ay,J,I,F,high.eq,high.w2,la,g,cg,y,s1]
    ·linarith only[lev,K,Q,B,M,ut,uv,ay,cm,J,high.eq,high.w2,la,g,y,s0,s1,s12,s13]
    ·linarith only[lev,K,D,B,M,A,uv,ay,cm,J,I,F,high.eq,high.w2,la,g,y,s02,s1]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[lev,K,N,D,B,M,A,uv,ay,J,I,F,high.eq,high.w2,la,g,cg,y,s1]
    ·linarith only[lev,K,Q,B,M,ut,uv,ay,cm,J,high.eq,high.w2,la,y,s0,s02,s1,s12,s13]
    ·linarith only[lev,K,Q,B,M,A,uv,ay,cm,J,I,F,high.eq,high.w2,lm,la,g,y,s1]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[lev,N,D,M,A,uv,yn,J,I,F,high.eq,high.w2,lm,la,g,cg,y,s02,s1]
    ·linarith only[lev,N,D,M,ut,uv,av,yn,J,high.eq,high.w2,lm,la,cg,y,s02,s1,s12,s13]
    ·linarith only[lev,Q,D,M,A,uv,ay,cm,J,I,F,high.eq,high.w2,lm,la,g,y,s02,s1]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[lev,N,D,M,A,uv,yn,J,I,F,high.eq,high.w2,lm,la,g,cg,y,s02,s1]
    ·linarith only[lev,N,D,M,ut,uv,av,yn,J,high.eq,high.w2,lm,la,cg,y,s02,s1,s12,s13]
    ·linarith only[lev,Q,D,M,A,uv,ay,cm,J,I,F,high.eq,high.w2,lm,la,g,y,s02,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,K,N,B,M,A,uv,ue,ay,J,I,F,high.eq,hw,high.w2,la,g,cg,y]
theorem rG256a62p0 {P:ℤ} (hp:256≤P):Rules53 .g P ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.hv.2
  have K:=h.cz
  have M:=h.q.hr
  have N:=h.pay.floor
  have Q:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[A,B,D,K,h.bi,h.so,re,ue,yn,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[B,D,F,I,J,K,N,h.q.hv.1,h.bi,h.limit,re,ay,lev,ez,ezr,az,t,y,s01]
   ·linarith only[A,B,D,F,I,J,K,h.bi,h.limit,re,yn,rb,lev,ez,ezr,erz,t,y,s01]
   ·linarith only[B,D,F,I,J,K,h.bi,h.limit,ut,ay,lev,ez,erz,az,t,y,s0,s02,s03]
   ·linarith only[B,D,F,I,J,K,M,h.bi,h.limit,ut,ay,lev,ez,ezr,erz,t,y,s02,s03]
   ·linarith only[B,D,F,I,J,K,h.bi,h.limit,ut,ay,lev,ez,erz,az,t,y,s0,s02,s03]
   ·linarith only[A,D,F,I,J,K,h.q.hi,h.bi,h.limit,un,ay,rb,lev,ez,ezr,erz,t,y,s03]
   ·linarith only[A,B,D,F,I,J,K,M,h.bi,h.limit,ut,ay,lev,ez,ezr,erz,t,y,s03]
  ·linarith only[D,F,I,J,K,N,h.q.hv.1,h.bi,h.limit,re,ut,ay,rb,lev,ez,ezr,az,t,y]
  ·linarith only[B,D,F,I,J,K,h.bi,h.limit,re,ut,ay,rb,lev,ez,ezr,erz,az,t,y]
  ·linarith only[B,D,F,I,K,N,h.q.he.2,h.bi,h.so,ut,av,yn,rb,lev,ez,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.pay.pos
  have F:=h.q.he.2
  have I:=h.q.ha
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.b0
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[A,B,F,J,K,N,h.q.hc,h.q.hv.2,h.q.hK,h.bi,h.so,uv,av,uk,yn,lev,her,lf,y,s0]
   ·linarith only[hg,A,D,F,I,J,K,N,h.q.hc,h.q.hK,h.bi,h.so,re,av,yn,lev,her,lf,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·linarith only[B,D,F,J,N,h.q.hv.2,h.bi,h.so,re,ut,uv,av,ay,cm,lev,ef,gr,her,y,x]
   ·linarith only[B,D,F,J,K,N,h.q.hv.2,h.bi,h.so,ut,uv,av,ay,cm,lev,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[B,D,F,K,N,h.q.hv.2,h.bi,h.so,re,ut,uv,av,ay,cm,lev,gr,her,y,l,y2]
   ·linarith only[B,D,F,J,K,N,h.q.hv.2,h.bi,h.so,re,ut,uv,av,ay,cm,lev,gr,her,y,z3]
  ·linarith only[B,D,F,J,K,N,h.q.hv.2,h.bi,h.so,re,ut,uv,av,ay,cm,lev,ef,gr,her,y]
  ·linarith only[B,D,F,J,K,N,h.q.hv.2,h.bi,h.so,ut,uv,av,ay,cm,lev,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  have N:=h.pay.floor
  have Q:=h.q.hi
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[hg,hs,A,B,D,F,J,K,R,h.bi,re,av,yn,rb,lev,rv,lmu,xmu,t,y,s0]
    ·linarith only[hg,hs,B,D,F,J,K,h.q.hv.2,h.bi,ut,uv,av,ue,ay,lev,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[hs,A,B,D,F,J,K,R,h.bi,re,av,yn,cm,rb,lev,rv,xmu,t,l,y,s0]
    ·linarith only[hg,hs,B,D,F,J,K,h.bi,re,ut,uv,av,ue,ay,lev,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[hs,A,B,D,J,K,h.q.hL,h.q.hX,h.bi,re,ut,av,yn,cm,rb,lev,rv,lmu,t,y,s0]
    ·linarith only[hg,hs,B,D,F,J,K,h.bi,re,ut,uv,av,ue,ay,lev,rv,lmu,xmu,t,y,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[hs,A,B,D,J,K,h.bi,re,ut,ue,yn,cm,lev,rv,g,l,x,y,s1]
     ·have s16:1≤e:=by have:=Q;omega
      have s17:=hv s1
      linarith only[hs,B,D,J,K,Q,h.bi,ut,av,ue,ay,cm,lev,rv,g,l,x,y,s11,s17]
    ·linarith only[hk,B,D,J,K,h.q.hv.2,h.bi,re,ut,av,ue,ay,cm,lev,g,l,x,y,s01,s02]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hs,hL,hX,A,B,D,F,J,K,R,h.bi,re,av,yn,rb,lev,rv,xmu,g,y,s0]
   ·linarith only[hs,hX,B,D,F,J,K,h.q.hv.2,h.bi,re,ut,av,ue,ay,lev,rv,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hX
  have F:=h.q.he.2
  have I:=h.pay.floor
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.q.ha
  have N:=h.b0
  have Q:=h.q.hi
  have R:=h.q.hv.2
  have S:=h.mains60
  have U:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[A,F,I,K,U,h.bi,re,ut,av,ay,lev,hg,lm,la,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,F,J,K,U,h.bi,re,ut,av,ay,lev,hg,lm,la,lb,t,x,y,high.eq,high.w2]
   ·linarith only[A,D,F,K,M,U,h.bi,re,ut,av,yn,lev,hg,lm,la,lb,t,l,y,high.eq]
   ·linarith only[A,D,F,I,J,K,M,N,U,h.q.hv.1,h.q.hs,ut,av,yn,lev,hg,la,t,y,high.eq]
   ·linarith only[A,B,F,I,K,U,h.bi,ut,av,yn,lev,hg,lm,la,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,F,I,J,K,M,N,Q,U,h.q.hv.1,ut,av,yn,lev,hg,la,t,x,y,high.eq]
   ·rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[A,D,F,K,M,R,h.bi,av,yn,cm,lev,lm,g,t,l,y,s01,s1,high.w2,high.w5]
     ·linarith only[D,F,I,K,M,R,h.bi,av,yn,cm,lev,lm,g,t,l,y,s01,high.eq,high.w2,high.w5]
    ·linarith only[D,K,M,R,h.bi,ut,av,yn,cm,lev,g,t,l,y,s01,s02,s03,high.eq,high.w2,high.w5]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[D,F,K,h.bi,ut,ay,cm,lev,lm,g,t,l,y,s0,s01,s03,s1,high.eq,high.w2,high.w5]
     ·have s16:1≤e:=by have:=Q;omega
      linarith only[D,F,K,R,h.bi,ut,av,ay,cm,lev,lm,g,t,l,y,s03,s1,s11,high.w2,high.w5]
    ·linarith only[A,D,K,M,R,h.bi,ut,av,yn,cm,lev,lm,g,t,l,y,s03,s04,high.w2,high.w5]
    ·linarith only[A,D,K,M,R,h.bi,ut,av,yn,cm,lev,lm,g,t,l,y,s03,s04,high.w2,high.w5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[A,D,F,J,K,M,R,h.bi,av,yn,cm,lev,lm,la,g,t,y7,s01,high.w2,high.w5]
     ·linarith only[D,F,J,K,M,R,h.bi,ut,av,yn,cm,lev,lm,la,g,t,y7,s02,s03,high.w5]
     ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,cm,lev,lm,g,t,y7,s03,high.w2,high.w5]
     ·linarith only[A,D,J,K,M,R,h.bi,ut,av,yn,cm,lev,lm,la,g,t,y7,s03,high.w2,high.w5]
     ·linarith only[A,D,J,K,M,R,h.bi,ut,av,yn,cm,lev,lm,la,g,t,y7,s03,high.w2,high.w5]
    ·linarith only[A,D,F,I,J,K,M,R,h.bi,ut,av,yn,cm,lev,lm,g,y,ge8,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s01,s1,high.eq]
    ·linarith only[A,D,F,K,M,R,h.bi,re,ut,av,yn,lev,lm,la,g,cg,y,s01,s12,high.w5]
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[A,D,F,J,K,M,R,h.bi,av,yn,lev,lm,la,g,cg,y,s01,s1,high.w2,high.w5]
     ·linarith only[A,D,F,J,K,M,R,h.bi,av,yn,lev,lm,la,g,cg,y,s01,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,J,K,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.eq]
    ·linarith only[A,B,D,F,K,R,h.bi,re,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,s12]
    ·linarith only[A,D,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s02,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,D,F,J,K,R,h.bi,ut,av,ay,lev,lm,la,g,cg,y,s03,s1,high.eq,high.w2]
    ·linarith only[A,D,F,K,R,h.bi,re,ut,av,ay,lev,lm,la,cg,y,s03,s1,s12,high.eq,high.w2]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,lev,lm,g,cg,y,s03,s1,high.w2,high.w5]
     ·have s26:1≤e:=by have:=Q;omega
      linarith only[A,D,F,J,K,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,s21,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.eq]
    ·linarith only[A,D,F,K,M,R,h.bi,re,ut,av,yn,lev,lm,la,g,cg,y,s03,s12,high.w5]
    ·linarith only[A,D,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.eq]
    ·linarith only[A,D,F,K,M,R,h.bi,re,ut,av,yn,lev,lm,la,g,cg,y,s03,s12,high.w5]
    ·linarith only[A,D,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s01,s1,high.eq]
    ·linarith only[A,F,K,R,h.bi,re,ut,uv,av,ay,lev,lm,la,cg,y,s01,s1,s12,s13,high.w5]
    ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s01,s1,high.w5]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[A,B,D,F,J,K,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.eq]
    ·linarith only[A,F,K,M,R,h.bi,re,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,s12,s13]
    ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.w5]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[A,D,F,J,K,R,h.bi,ut,av,ay,lev,lm,la,g,cg,y,s03,s1,high.eq,high.w2]
    ·linarith only[A,F,I,K,h.bi,re,ut,av,ay,lev,lm,la,cg,y,s03,s1,s12,s13,high.eq,high.w2]
    ·linarith only[A,B,D,F,J,K,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.w2]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.eq]
    ·linarith only[A,F,K,M,R,h.bi,re,ut,av,yn,lev,lm,la,g,cg,y,s03,s12,s13,high.w5]
    ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.w5]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.eq]
    ·linarith only[A,F,K,M,R,h.bi,re,ut,av,yn,lev,lm,la,g,cg,y,s03,s12,s13,high.w5]
    ·linarith only[A,D,F,J,K,M,R,h.bi,ut,av,yn,lev,lm,la,g,cg,y,s03,s1,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,B,D,F,J,K,h.bi,re,ut,av,yn,cm,lev,lm,la,lb,cg,y,high.eq,high.w2]
theorem rG256a62p1 {P:ℤ} (hp:256≤P):Rules53 .g P ⟨6484184,6495140,-6630655,1600477,3872598,-5472954,-1137902,0,188723,4594379,100000,676540,-2070099,109721,201757,134869,95385⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.hv.2
  have K:=h.cz
  have M:=h.q.hr
  have N:=h.pay.floor
  have Q:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[A,B,D,K,h.q.hi,h.b0,un,ue,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[B,D,F,I,J,K,N,h.b0,h.limit,re,lev,ez,ezr,erz,az,t,y,s01]
   ·linarith only[B,D,F,I,K,N,h.b0,h.limit,re,ut,ue,lev,ez,ezr,erz,t,y,s01]
   ·linarith only[B,D,F,I,K,h.q.he.2,h.b0,h.limit,re,ut,lev,ez,ezr,erz,az,t,y,s03]
   ·linarith only[A,D,F,I,K,h.q.he.2,h.q.hi,h.b0,h.limit,re,ue,rb,lev,ezr,erz,t,y,s03]
   ·linarith only[B,D,F,I,K,h.q.he.2,h.b0,h.limit,re,ut,lev,ez,ezr,erz,az,t,y,s03]
   ·linarith only[A,D,F,I,K,h.q.hi,h.b0,h.limit,re,un,rb,lev,ez,ezr,erz,t,y,s03]
   ·linarith only[A,D,F,I,K,h.q.he.2,h.q.hi,h.b0,h.limit,ue,rb,lev,ez,ezr,erz,t,y,s03]
  ·linarith only[B,D,F,I,K,N,h.b0,h.limit,re,ut,rb,lev,ez,ezr,erz,az,t,y]
  ·linarith only[B,D,F,I,K,N,h.b0,h.limit,re,ut,ue,rb,lev,ezr,erz,az,t,y]
  ·linarith only[D,F,I,K,N,h.q.he.2,h.q.hs,h.b0,ut,av,uk,lev,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.pay.pos
  have F:=h.q.he.2
  have I:=h.q.ha
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.b0
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[hg,A,B,J,K,M,N,h.q.hc,h.q.hv.2,h.q.hK,h.so,uv,av,uk,lev,her,lf,y,s0]
   ·linarith only[hg,ie,A,B,D,I,J,K,M,N,h.q.hc,h.q.hs,h.so,av,lev,her,lf,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·linarith only[ie,B,D,J,M,N,h.q.hc,h.q.hs,h.so,ut,uv,av,ur,lev,gr,her,t,y,x]
   ·linarith only[B,D,J,K,M,N,h.q.hc,h.so,ut,uv,av,cm,lev,ef,gr,her,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[ie,B,D,K,M,N,h.q.hc,h.so,h.limit,ut,uv,av,lev,gr,her,lf,y,l,y2]
   ·linarith only[ie,B,D,J,K,M,N,h.q.hc,h.limit,ut,uv,av,lev,ef,gr,her,lf,y,z3]
  ·linarith only[ie,B,D,J,K,M,N,h.q.hc,h.limit,ut,uv,av,lev,ef,gr,her,lf,t,y]
  ·linarith only[ie,hw,B,D,J,K,M,N,h.q.hc,ut,uv,av,lev,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  have N:=h.pay.floor
  have Q:=h.q.hi
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[hg,hs,A,B,D,F,I,J,K,R,h.q.hs,re,av,rb,lev,lmu,xmu,t,y,s0]
    ·linarith only[hg,hs,B,D,F,I,J,K,N,ut,uv,av,ue,lev,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[hs,A,B,F,I,J,K,R,h.q.hs,re,av,rb,lev,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[hg,hs,B,F,I,J,K,N,ut,uv,av,ur,ue,lev,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[hs,A,B,I,J,K,h.q.hL,h.q.hX,h.q.hs,re,ut,av,cm,rb,lev,rv,lmu,t,y,s0]
    ·linarith only[hg,hs,B,F,I,J,K,N,ut,uv,av,ur,ue,lev,rv,lmu,xmu,t,y,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[hs,A,B,I,J,K,Q,h.oddLimit,ur,ue,yn,cm,rb,lev,rv,g,l,x,y]
     ·have s16:1≤e:=by have:=Q;omega
      have s17:=hv s1
      linarith only[hs,B,I,J,K,N,ut,av,ur,ue,cm,rb,lev,rv,g,l,x,y,s17]
    ·linarith only[hs,B,I,J,K,N,h.q.hs,h.oddLimit,av,ur,ue,yn,cm,lev,rv,g,l,x,y,s02]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hg,hs,hL,hX,A,B,F,I,J,K,R,h.q.hs,re,av,rb,lev,rv,g,y,s0]
   ·linarith only[hs,hX,B,F,I,J,K,N,ut,av,ur,ue,rb,lev,rv,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hX
  have F:=h.q.he.2
  have I:=h.pay.floor
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.q.ha
  have N:=h.b0
  have Q:=h.q.hi
  have R:=h.q.hv.2
  have S:=h.mains60
  have U:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[A,B,K,N,U,h.q.hs,h.so,av,lev,hg,lm,la,lb,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,B,J,K,M,N,U,h.q.hs,h.so,av,lev,hg,la,lb,t,x,y,high.eq,high.w2]
   ·linarith only[A,B,D,I,K,M,N,U,h.q.hs,h.so,av,lev,hg,lm,la,t,l,y,high.eq]
   ·linarith only[A,D,I,J,K,M,N,U,h.q.he.1,h.q.hv.1,h.so,ut,av,lev,hg,la,t,y,high.eq]
   ·linarith only[A,B,I,K,M,N,U,h.so,ut,av,lev,hg,lm,la,t,l,x,y,high.eq]
   ·linarith only[A,I,J,K,M,N,U,h.q.he.1,h.q.hv.1,h.so,ut,av,lev,hg,la,t,x,y,high.eq]
   ·rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[A,D,I,K,M,N,h.q.he.1,av,cm,lev,lm,g,t,l,y,s01,s1,high.w2,high.w5]
     ·linarith only[D,I,K,N,R,av,cm,lev,ie,lm,g,t,l,y,s01,s11,high.eq,high.w2,high.w5]
    ·linarith only[D,K,N,Q,ut,av,cm,lev,lm,g,t,l,y,s0,s01,s03,high.eq,high.w2,high.w5]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[D,F,K,N,ut,av,cm,lev,lm,g,t,l,y,s0,s03,s1,high.eq,high.w2,high.w5]
     ·have s16:1≤e:=by have:=Q;omega
      linarith only[D,F,K,N,Q,ut,av,cm,lev,g,t,l,y,s03,s1,s11,high.eq,high.w2,high.w5]
    ·linarith only[D,K,M,N,h.q.he.1,ut,av,cm,lev,ie,g,t,l,y,s03,s04,high.eq,high.w2,high.w5]
    ·linarith only[A,D,K,N,ut,uv,av,cm,lev,ie,lm,g,t,l,y,s03,s04,high.w2,high.w5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[A,D,I,J,K,M,N,h.q.he.1,ut,av,cm,lev,lm,g,t,y7,s01,high.w2,high.w5]
     ·linarith only[A,D,I,J,K,M,N,h.q.hs,ut,av,cm,lev,g,t,y7,s01,s03,high.w2,high.w5]
     ·linarith only[A,D,F,I,J,K,N,ut,uv,av,cm,lev,lm,g,t,y7,s03,high.w2,high.w5]
     ·linarith only[A,D,I,J,K,N,h.q.he.1,h.q.hs,ut,av,cm,lev,lm,g,t,y7,s04,high.w2,high.w5]
     ·linarith only[A,D,I,J,K,N,ut,uv,av,cm,lev,lm,g,t,y7,s03,s04,high.w2,high.w5]
    ·linarith only[A,D,I,J,K,M,N,R,ut,av,cm,lev,ie,lm,g,y,ge8,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,I,J,K,M,N,h.so,av,lm,la,g,cg,y,s0,s1,high.eq,high.w2]
    ·linarith only[A,B,D,I,K,M,N,h.so,av,lm,la,g,cg,y,s0,s1,s12,high.eq,high.w2]
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[A,D,I,J,K,M,N,h.q.he.1,av,lev,lm,g,cg,y,s0,s01,s1,high.w2,high.w5]
     ·linarith only[A,D,I,J,K,M,N,h.q.he.1,av,lev,lm,g,cg,y,s0,s01,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,I,J,K,M,N,h.so,av,lev,lm,la,g,cg,y,s1,high.eq,high.w2]
    ·linarith only[A,B,D,I,K,M,N,h.so,av,lev,lm,la,g,cg,y,s1,s12,high.eq,high.w2]
    ·linarith only[A,D,I,J,K,M,N,h.q.he.1,ut,av,lev,g,cg,y,s01,s03,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,I,J,K,M,N,h.so,av,lev,lm,la,g,cg,y,s1,high.eq,high.w2]
    ·linarith only[A,B,D,I,K,N,h.so,av,lev,lm,la,g,cg,y,s03,s1,s12,high.eq,high.w2]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[A,D,F,I,J,K,N,ut,uv,av,lev,lm,g,cg,y,s03,s1,high.w2,high.w5]
     ·have s26:1≤e:=by have:=Q;omega
      linarith only[A,D,F,I,J,K,N,ut,av,lev,lm,g,cg,y,s03,s1,s21,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,I,J,K,M,N,h.so,av,lev,lm,g,cg,y,s01,s1,high.eq,high.w2]
    ·linarith only[A,B,D,I,K,M,N,h.so,av,lev,lm,g,cg,y,s01,s1,s12,high.eq,high.w2]
    ·linarith only[A,D,I,J,K,M,N,h.q.he.1,ut,av,lev,lm,g,cg,y,s04,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,I,J,K,M,N,h.so,av,lm,g,cg,y,s01,s04,s1,high.eq,high.w2]
    ·linarith only[A,B,D,K,M,N,h.so,av,lev,lm,la,g,cg,y,s01,s04,s1,s12,high.w2]
    ·linarith only[A,D,I,J,K,N,ut,uv,av,lev,lm,g,cg,y,s03,s04,s1,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[A,B,D,I,J,K,M,N,h.so,av,lm,la,g,cg,y,s0,s1,high.eq,high.w2]
    ·linarith only[A,I,K,M,N,h.q.hs,h.so,av,lev,lm,la,g,cg,y,s0,s1,s12,s13,high.w2]
    ·linarith only[A,D,I,J,K,M,N,h.so,av,lev,lm,la,g,cg,y,s0,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[A,B,D,I,J,K,M,N,h.so,av,lev,lm,la,g,cg,y,s1,high.eq,high.w2]
    ·linarith only[A,B,I,K,M,N,h.q.hs,h.so,av,lev,lm,la,g,cg,y,s1,s12,s13,high.w2]
    ·linarith only[A,D,I,J,K,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[A,B,D,I,J,K,N,h.so,av,lev,lm,la,g,cg,y,s03,s1,high.eq,high.w2]
    ·linarith only[A,B,I,K,M,N,h.q.hs,h.so,av,lev,lm,la,g,cg,y,s1,s12,s13,high.w2]
    ·linarith only[A,D,I,J,K,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[A,B,D,I,J,K,M,N,h.so,av,lev,lm,g,cg,y,s01,s1,high.eq,high.w2]
    ·linarith only[A,B,I,K,M,N,h.q.hs,h.so,av,lev,lm,la,g,cg,y,s1,s12,s13,high.w2]
    ·linarith only[A,D,I,J,K,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·linarith only[A,B,D,I,J,K,M,N,h.so,av,lm,g,cg,y,s01,s04,s1,high.eq,high.w2]
    ·linarith only[A,B,I,K,M,N,h.q.hs,h.so,av,lev,lm,la,g,cg,y,s1,s12,s13,high.w2]
    ·linarith only[A,D,I,J,K,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s1,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,B,D,I,J,K,M,N,h.q.hs,h.so,av,lev,lm,la,g,cg,y,high.eq,high.w2]
