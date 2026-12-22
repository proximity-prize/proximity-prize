import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rG32y60p0:Rules53 .g 32 ⟨2225605669,1845867475,-1732636355,469236943,962295187,-996085208,-343522239,0,85506384,1885775058,26027853,442178947,-520425897,2120,56085348,12789345,28635400⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  have M:=h.oddLimit
  have N:=h.q.hr
  have Q:=h.q.hv.1
  have R:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,J,h.so,B,A,ue,D,K,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[lev,J,N,B,ur,ue,yn,D,K,F,I,erz,az,ar,t,y,M,s0,s01]
   ·linarith only[lev,J,B,A,ur,ue,yn,D,rb,K,F,I,ezr,erz,ar,t,y,M,s01]
   ·linarith only[lev,J,Q,N,h.q.he.1,B,A,ut,D,K,F,I,erz,az,ar,t,y,s03]
   ·linarith only[lev,J,B,A,ur,ue,yn,D,rb,K,F,I,ezr,erz,ar,t,y,M,s03]
   ·linarith only[lev,J,N,re,B,A,ut,D,K,F,I,ezr,erz,az,t,y,s02,s03]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[lev,J,R,B,A,un,D,K,F,I,ez,ezr,erz,ar,t,y,s03,s1]
    ·linarith only[lev,J,N,B,ur,ue,yn,D,K,F,I,erz,az,ar,t,y,M,s1,s11]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·linarith only[lev,h.q.hi,J,A,ue,D,K,F,I,ezr,erz,ar,t,y,s03,s1,s2,s3]
      ·linarith only[lev,J,Q,re,A,ut,D,K,F,I,ez,erz,ar,t,y,s03,s1,s3]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[lev,J,B,A,ut,ue,D,K,F,I,erz,az,t,y,s03,s1,s27,s28]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[lev,J,R,A,un,D,rb,K,F,I,ez,ezr,erz,ar,t,y,s03,s1]
    ·linarith only[lev,J,N,B,ur,ue,yn,D,K,F,I,erz,az,ar,t,y,M,s1,s11]
    ·linarith only[lev,J,N,re,B,A,ue,D,K,F,I,ezr,erz,ar,t,y,s03,s1]
  ·linarith only[lev,J,Q,R,N,h.q.he.1,B,ut,D,h.pay.floor,rb,K,F,I,erz,az,t,y]
  ·linarith only[lev,J,N,B,A,ut,ur,ue,D,rb,K,F,I,erz,az,ar,t,y]
  ·linarith only[lev,h.q.hi,J,h.q.he.2,h.so,B,A,uv,D,K,F,I,ez,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hi
  have K:=h.q.hX
  have M:=h.pay.pos
  have N:=h.cz
  have Q:=h.so
  have R:=h.q.ha
  have S:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,J,S,h.q.hK,R,Q,A,uv,uk,F,B,N,I,K,hg,ie,lf,y,s0]
   ·linarith only[lev,J,R,D,Q,M,A,uv,av,uk,F,N,I,K,hg,her,lf,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,S,D,Q,M,A,uv,ur,F,N,I,hg,ie,ef,lf,y,x,s0]
    ·linarith only[lev,J,R,D,Q,M,A,uv,av,F,B,N,I,hg,her,t,y,x,s0]
   ·linarith only[lev,J,S,D,Q,A,ut,uv,av,F,B,N,I,K,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,J,S,D,Q,A,ut,uv,av,F,B,N,K,hg,ef,gr,lf,y2,l]
   ·linarith only[lev,J,D,Q,A,ut,uv,av,F,B,N,I,K,hg,ef,gr,lf,z3,y]
  ·linarith only[lev,S,D,M,A,ut,uv,av,F,B,N,I,K,hg,ef,gr,lf,t,y]
  ·linarith only[lev,J,S,R,D,A,uv,F,B,N,I,K,ie,hw,ef,gr,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,h.q.hi,I,N,D,J,B,A,av,uk,F,rb,K,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,I,D,J,B,A,uv,ur,F,rb,K,hg,ie,hs,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,N,D,J,B,A,uv,av,ur,F,rb,K,hs,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,I,D,J,B,A,ur,F,rb,K,hg,ie,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,N,D,J,B,A,ur,yn,cm,rb,K,h.q.hL,hs,rv,hX,lmu,y,g,h.oddLimit,s0]
    ·linarith only[lev,I,D,J,B,A,ur,F,rb,K,hg,ie,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only[lev,h.q.hi,I,D,J,B,A,ur,yn,cm,rb,K,hs,rv,l,x,y,g,h.oddLimit]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,I,N,D,J,B,A,uv,uk,ur,F,rb,K,h.q.hL,hg,hs,hL,hX,y,s0]
   ·linarith only[lev,I,D,J,B,A,ur,F,rb,K,ie,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.q.ha
  have N:=h.bi
  have Q:=h.q.hc
  have R:=h.so
  have S:=h.b0
  have U:=h.mains60
  have V:=h.q.hv.1
  have W:=h.q.hp
  have y0:=h.vCases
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
   ·linarith only[lev,F,S,B,R,D,A,av,uk,Q,K,hg,high.eq,la,lb,y,t,l,x]
   ·linarith only[lev,F,S,M,B,D,A,ut,av,Q,K,J,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,F,S,M,B,D,A,ut,av,Q,K,I,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 W (by decide) (13) with s0|s0
    ·linarith only[lev,F,S,V,M,B,D,A,ut,Q,K,J,I,hg,high.eq,la,y,t,s0]
    ·rcases U high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
     ·linarith only[lev,F,S,V,B,R,D,av,Q,K,J,I,hg,high.eq,la,y,t,s0,s1]
     ·rcases splitGap53 W (by decide) (14) with s2|s2
      ·linarith only[lev,F,S,V,M,R,D,A,ut,Q,K,J,I,hg,high.eq,la,y,t,s2]
      ·linarith only[lev,F,B,R,D,A,ut,av,cm,K,J,I,ie,high.eq,la,g,y,t,s2]
     ·linarith only[lev,F,S,B,R,D,A,ut,av,Q,K,J,I,high.eq,y,t,s0,s12,s13]
     ·linarith only[lev,F,M,B,R,D,A,uv,av,Q,K,J,I,high.eq,la,y,t,s0,s11]
     ·linarith only[lev,F,S,B,R,D,A,ut,av,Q,K,J,I,high.eq,y,t,s0,s11,s14]
   ·linarith only[lev,F,S,M,B,D,A,ut,av,Q,K,hg,high.eq,lm,la,y,t,l,x]
   ·rcases splitGap53 W (by decide) (10) with s0|s0
    ·linarith only[lev,S,M,B,R,D,A,ut,Q,K,J,hg,high.eq,lm,la,y,t,x,s0]
    ·rcases step53 e 0 with s1|s1
     ·rcases splitGap53 W (by decide) (11) with s2|s2
      ·linarith only[lev,S,V,M,R,D,A,ut,Q,K,J,hg,ie,high.eq,y,t,x,s1,s2]
      ·linarith only[lev,F,N,B,R,D,A,ut,cm,K,J,ie,high.eq,la,g,y,t,x,s2]
     ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only[lev,F,S,R,D,A,ut,Q,K,J,high.eq,high.w2,la,y,t,x,s0,s1,s2]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[lev,F,S,D,A,ut,Q,K,J,hg,high.eq,high.w2,la,y,t,x,s1,s21,s23]
   ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[lev,F,N,M,B,D,av,cm,K,I,high.w2,high.w5,lm,g,y,t,l,s0,s01]
    ·rcases step53 b 0 with s1|s1
     ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 W (by decide) (10) with s3|s3
       ·linarith only[lev,F,N,M,A,ut,cm,K,I,high.w2,high.w5,la,g,y,t,l,s01,s03,s3]
       ·linarith only[lev,F,N,A,ut,cm,K,I,ie,high.eq,high.w2,g,y,t,l,s01,s03,s2,s3]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[lev,F,N,A,ut,cm,K,I,high.eq,high.w2,high.w5,la,g,y,t,l,s03,s21,s26]
     ·linarith only[lev,N,M,B,A,ut,cm,K,I,high.eq,high.w2,high.w5,g,y,t,l,s01,s03,s1]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,F,N,A,ut,cm,K,I,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s03,s1]
     ·have s16:1≤e:=by have:=F;omega
      linarith only[lev,F,N,A,ut,cm,K,I,high.w2,high.w5,lm,g,y,t,l,s03,s1,s11,s16]
    ·linarith only[lev,N,M,B,A,ut,cm,K,I,ie,high.w2,high.w5,lm,g,y,t,l,s03,s04]
    ·linarith only[lev,N,M,B,A,ut,cm,K,I,ie,high.w2,high.w5,lm,g,y,t,l,s03,s04]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,F,N,B,D,ut,av,cm,K,J,I,high.w2,high.w5,lm,g,y7,eq7,s0,s01]
     ·linarith only[lev,F,N,B,A,ut,av,cm,K,J,I,high.eq,high.w2,high.w5,la,g,y7,eq7,s03]
     ·linarith only[lev,F,N,B,A,ut,uv,cm,h.pay.floor,K,J,I,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,F,N,B,A,ut,av,cm,K,J,I,high.eq,high.w2,high.w5,la,g,y7,eq7,s04]
     ·linarith only[lev,F,N,B,D,A,ut,cm,K,J,I,high.w2,high.w5,lm,g,y7,eq7,s03,s04]
    ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,F,N,B,D,ut,av,cm,K,J,I,high.w2,high.w5,lm,g,y,ge8,s0,s01]
     ·linarith only[lev,F,N,M,B,A,ut,cm,K,J,I,high.w2,high.w5,lm,la,g,y,ge8,s03]
     ·linarith only[lev,F,N,B,R,A,ut,cm,K,J,I,high.w2,high.w5,lm,la,g,y,ge8,s03]
     ·linarith only[lev,F,N,M,B,A,ut,cm,K,J,I,high.w2,high.w5,lm,la,g,y,ge8,s04]
     ·linarith only[lev,F,N,B,R,A,ut,cm,K,J,I,high.w2,high.w5,lm,la,g,y,ge8,s04]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,F,M,B,R,D,A,av,K,J,I,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,F,B,R,D,A,ut,uv,av,K,I,high.w2,lm,la,lb,cg,y,s0,s02]
   ·rcases U high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·linarith only[lev,F,N,B,R,D,av,K,J,I,high.w2,high.w5,lm,la,g,cg,y,s0,s1]
    ·linarith only[lev,F,N,M,B,D,A,ut,K,J,I,high.eq,high.w2,g,cg,y,s0,s11,s13]
    ·linarith only[lev,F,N,M,D,A,ut,K,J,I,high.w2,high.w5,lm,la,g,cg,y,s0,s11]
    ·linarith only[lev,F,N,M,B,D,A,ut,K,J,I,high.w2,high.w5,lm,g,cg,y,s0,s13]
    ·linarith only[lev,F,N,M,B,D,A,ut,K,J,I,high.w2,high.w5,lm,g,cg,y,s0,s14]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,F,S,B,R,D,A,av,K,J,I,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,F,B,R,D,A,ut,uv,av,K,high.eq,high.w2,lm,la,cg,y,s0,s02,s03]
   ·linarith only[lev,F,N,M,B,D,A,ut,cm,K,J,I,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,F,S,B,R,D,A,uv,av,cm,K,J,I,high.w2,lm,la,lb,cg,y]
theorem rG32y60p1:Rules53 .g 32 ⟨2246073185,1858624936,-1744705424,480418231,961045431,-1441459423,-359733951,0,87128207,2163084700,26208426,399681003,-505741458,2120,50679355,11048340,29986794⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  have M:=h.pay.floor
  have N:=h.q.hv.1
  have Q:=h.q.hr
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,J,B,A,un,ue,D,K,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[lev,J,Q,re,B,ue,D,K,F,I,ezr,erz,az,ar,t,y,s0,s01]
   ·linarith only[lev,J,re,B,A,ue,D,M,K,F,I,ez,ezr,erz,ar,t,y,s01]
   ·linarith only[lev,J,N,re,B,A,ut,ue,D,K,F,I,erz,az,ar,t,y,s03]
   ·linarith only[lev,J,re,A,ue,D,M,rb,K,F,I,ez,ezr,erz,ar,t,y,s03]
   ·linarith only[lev,J,h.q.he.2,re,B,A,ut,ue,D,K,F,I,ez,erz,az,t,y,s03]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[lev,J,re,B,A,ut,D,K,F,I,ez,ezr,erz,ar,t,y,s03,s1]
    ·linarith only[lev,J,Q,B,ur,ue,D,K,F,I,erz,az,ar,t,y,s03,s1,s11]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·linarith only[lev,J,re,A,ut,ue,D,K,F,I,ezr,erz,ar,t,y,s03,s1,s3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
       ·linarith only[lev,J,re,A,ut,ue,ay,D,K,F,I,erz,ar,t,y,s03,s1,s3,s4]
       ·rcases step53 a (2) with s5|s5
        ·linarith only[lev,J,re,A,ut,D,K,F,I,erz,ar,t,y,h.oddLimit,s03,s1,s3,s4,s5]
        ·linarith only[lev,J,N,re,A,ut,D,K,F,I,ez,erz,t,y,s03,s1,s3,s5]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[lev,J,B,A,ue,D,K,F,I,ezr,erz,t,y,s03,s1,s21,s26,s27]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[lev,J,B,A,ut,ue,D,K,F,I,ez,ezr,erz,ar,t,y,s03,s1]
    ·linarith only[lev,J,Q,B,ur,ue,D,K,F,I,erz,az,ar,t,y,s03,s1,s11]
    ·rcases step53 e 0 with s2|s2
     ·linarith only[lev,J,re,B,A,ut,D,K,F,I,ezr,erz,ar,t,y,s03,s1,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·linarith only[lev,J,re,B,A,ut,ue,ay,D,K,F,I,erz,ar,t,y,s03,s1,s3]
      ·rcases step53 a (2) with s4|s4
       ·linarith only[lev,J,re,A,ut,ue,D,K,F,I,ezr,erz,ar,t,y,s03,s1,s4]
       ·linarith only[lev,J,N,re,A,ut,D,K,F,I,ez,erz,t,y,s03,s1,s2,s4]
  ·linarith only[lev,J,N,Q,re,B,ut,D,M,rb,K,F,I,ez,erz,az,t,y]
  ·linarith only[lev,J,re,B,A,ut,ue,D,M,rb,K,F,I,erz,az,ar,t,y]
  ·linarith only[lev,h.q.hi,J,h.q.he.2,h.so,B,A,uv,D,K,F,I,ez,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hi
  have K:=h.q.hX
  have M:=h.pay.pos
  have N:=h.cz
  have Q:=h.so
  have R:=h.q.ha
  have S:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,J,S,h.q.hK,R,Q,A,uv,uk,F,B,N,I,K,hg,ie,lf,y,s0]
   ·linarith only[lev,J,R,D,Q,M,A,uv,av,uk,F,N,I,K,hg,her,lf,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,S,D,Q,M,A,uv,ur,F,N,I,hg,ie,ef,lf,y,x,s0]
    ·linarith only[lev,J,h.b0,R,D,Q,M,A,ut,av,F,N,I,hg,her,t,y,x,s0]
   ·linarith only[lev,J,S,D,Q,A,ut,uv,av,F,B,N,I,K,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,J,S,D,Q,A,ut,uv,av,F,B,N,K,hg,ef,gr,lf,y2,l]
   ·linarith only[lev,J,D,Q,A,ut,uv,av,F,B,N,I,K,hg,ef,gr,lf,z3,y]
  ·linarith only[lev,S,D,M,A,ut,uv,av,F,B,N,I,K,hg,ef,gr,lf,t,y]
  ·linarith only[lev,J,S,R,D,A,uv,F,B,N,I,K,ie,hw,ef,gr,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,h.q.hi,I,N,D,J,B,A,av,uk,F,rb,K,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,I,D,J,B,A,uv,ur,F,rb,K,hg,ie,hs,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,N,D,J,B,A,uv,ur,F,rb,K,hg,hs,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,I,D,J,B,A,ur,F,rb,K,hg,ie,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,N,D,J,B,A,ur,yn,cm,rb,K,h.q.hL,hs,rv,hX,lmu,y,g,h.oddLimit,s0]
    ·linarith only[lev,I,D,J,B,A,ur,F,rb,K,hg,ie,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only[lev,h.q.hi,I,D,J,B,A,ur,yn,cm,rb,K,hs,rv,l,x,y,g,h.oddLimit]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,I,N,D,h.q.hs,J,B,A,uv,F,rb,K,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
   ·linarith only[lev,I,D,J,B,A,ur,F,rb,K,ie,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.q.ha
  have N:=h.q.hc
  have Q:=h.bi
  have R:=h.so
  have S:=h.b0
  have U:=h.mains60
  have V:=h.q.hv.1
  have W:=h.q.hp
  have y0:=h.vCases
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
   ·linarith only[lev,F,S,B,R,D,A,av,uk,N,K,hg,high.eq,la,lb,y,t,l,x]
   ·linarith only[lev,F,S,M,B,h.q.hs,D,A,ut,N,K,J,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,F,S,M,B,D,A,ut,av,N,K,I,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 W (by decide) (13) with s0|s0
    ·linarith only[lev,F,S,V,M,B,D,A,ut,N,K,J,I,hg,high.eq,la,y,t,s0]
    ·rcases U high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
     ·linarith only[lev,F,S,V,B,R,D,av,N,K,J,I,hg,high.eq,la,y,t,s0,s1]
     ·rcases splitGap53 W (by decide) (14) with s2|s2
      ·linarith only[lev,F,S,V,M,R,D,A,ut,N,K,J,I,hg,high.eq,la,y,t,s2]
      ·linarith only[lev,F,B,R,D,A,ut,av,cm,K,J,I,ie,high.eq,la,g,y,t,s2]
     ·linarith only[lev,F,S,B,R,D,A,ut,av,N,K,J,I,high.eq,y,t,s0,s12,s13]
     ·linarith only[lev,F,M,B,R,D,A,uv,av,N,K,J,I,high.eq,la,y,t,s0,s11]
     ·linarith only[lev,F,S,B,R,D,A,ut,av,N,K,J,I,high.eq,y,t,s0,s11,s14]
   ·linarith only[lev,F,S,M,B,D,A,ut,av,N,K,hg,high.eq,lm,la,y,t,l,x]
   ·rcases splitGap53 W (by decide) (10) with s0|s0
    ·linarith only[lev,S,M,B,R,D,A,ut,N,K,J,hg,high.eq,lm,la,y,t,x,s0]
    ·rcases step53 e 0 with s1|s1
     ·rcases splitGap53 W (by decide) (11) with s2|s2
      ·linarith only[lev,S,V,M,R,D,A,ut,N,K,J,hg,ie,high.eq,y,t,x,s1,s2]
      ·linarith only[lev,F,Q,B,R,D,A,ut,cm,K,J,ie,high.eq,la,g,y,t,x,s2]
     ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only[lev,F,S,R,D,A,ut,N,K,J,high.eq,high.w2,la,y,t,x,s0,s1,s2]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[lev,F,S,D,A,ut,N,K,J,hg,high.eq,high.w2,la,y,t,x,s1,s21,s23]
   ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[lev,F,Q,M,B,D,av,cm,K,I,high.w2,high.w5,lm,g,y,t,l,s0,s01]
    ·rcases step53 b 0 with s1|s1
     ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 W (by decide) (10) with s3|s3
       ·linarith only[lev,F,Q,M,A,ut,cm,K,I,high.w2,high.w5,lm,g,y,t,l,s01,s03,s3]
       ·linarith only[lev,F,Q,A,ut,cm,K,I,ie,high.eq,high.w2,g,y,t,l,s01,s03,s2,s3]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[lev,F,Q,A,ut,cm,K,I,high.eq,high.w2,high.w5,la,g,y,t,l,s03,s21,s26]
     ·linarith only[lev,Q,M,B,A,ut,cm,K,I,high.eq,high.w2,high.w5,g,y,t,l,s01,s03,s1]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,F,Q,A,ut,cm,K,I,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s03,s1]
     ·have s16:1≤e:=by have:=F;omega
      linarith only[lev,F,Q,A,ut,cm,K,I,high.eq,high.w2,high.w5,g,y,t,l,s03,s1,s11,s16]
    ·linarith only[lev,Q,M,B,A,ut,cm,K,I,ie,high.w2,high.w5,lm,g,y,t,l,s03,s04]
    ·linarith only[lev,Q,M,B,A,ut,cm,K,I,ie,high.w2,high.w5,lm,g,y,t,l,s03,s04]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,F,Q,B,D,ut,av,cm,K,J,I,high.w2,high.w5,lm,g,y7,eq7,s0,s01]
     ·linarith only[lev,F,Q,B,A,ut,av,cm,K,J,I,high.eq,high.w2,high.w5,la,g,y7,eq7,s03]
     ·linarith only[lev,F,Q,B,A,ut,uv,cm,h.pay.floor,K,J,I,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,F,Q,B,A,ut,av,cm,K,J,I,high.eq,high.w2,high.w5,la,g,y7,eq7,s04]
     ·linarith only[lev,F,Q,B,D,A,ut,cm,K,J,I,high.w2,high.w5,lm,g,y7,eq7,s03,s04]
    ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,F,Q,B,D,ut,av,cm,K,J,I,high.w2,high.w5,lm,g,y,ge8,s0,s01]
     ·linarith only[lev,F,Q,M,B,A,ut,cm,K,J,I,high.w2,high.w5,lm,la,g,y,ge8,s03]
     ·linarith only[lev,F,Q,B,R,A,ut,cm,K,J,I,high.w2,high.w5,lm,la,g,y,ge8,s03]
     ·linarith only[lev,F,Q,M,B,A,ut,cm,K,J,I,high.w2,high.w5,lm,la,g,y,ge8,s04]
     ·linarith only[lev,F,Q,B,R,A,ut,cm,K,J,I,high.w2,high.w5,lm,la,g,y,ge8,s04]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,F,M,B,R,D,A,av,K,J,I,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,F,M,B,R,D,A,ut,av,K,I,high.w2,lm,la,lb,cg,y,s0,s02]
   ·linarith only[lev,F,Q,M,B,D,A,ut,K,J,I,high.eq,high.w2,high.w5,lm,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,F,S,B,R,D,A,av,K,J,I,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,F,B,R,D,A,ut,uv,av,K,high.eq,high.w2,lm,la,cg,y,s0,s02,s03]
   ·linarith only[lev,F,Q,M,B,D,A,ut,cm,K,J,I,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,F,S,B,R,D,A,uv,av,cm,K,J,I,high.w2,lm,la,lb,cg,y]
theorem rG32y60p2:Rules53 .g 32 ⟨2006819387,1938418591,-1820193125,506776497,996805341,-1503577598,-346038777,0,23980795,0,27337848,213206749,-502812070,2120,45046115,21007659,28845196⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.bi
  have M:=h.q.hv.1
  have N:=h.pay.floor
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,K,A,B,un,ue,D,J,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[lev,K,M,re,A,ue,D,J,F,I,ezr,erz,az,ar,t,y,s0,s01]
   ·linarith only[lev,K,re,A,B,ue,D,N,J,F,I,ez,ezr,erz,ar,t,y,s01]
   ·linarith only[lev,K,M,re,A,ut,ur,ue,D,J,F,I,erz,az,ar,t,y,s03]
   ·linarith only[lev,K,re,B,ue,D,N,rb,J,F,I,ez,ezr,erz,ar,t,y,s03]
   ·linarith only[lev,K,M,re,A,ut,ue,D,J,F,I,ez,ezr,erz,az,t,y,s03]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[lev,K,re,A,B,ut,D,J,F,I,ez,ezr,erz,ar,t,y,s03,s1]
    ·linarith only[lev,K,A,ut,ue,D,J,F,I,erz,az,ar,t,y,s0,s03,s1,s11]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·linarith only[lev,K,re,B,ue,D,J,F,I,ezr,erz,ar,t,y,s03,s1,s2,s3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
       ·linarith only[lev,K,re,ut,ue,ay,D,J,F,I,ezr,erz,ar,t,y,s03,s1,s3,s4]
       ·rcases step53 a (2) with s5|s5
        ·linarith only[lev,K,re,ut,ue,D,J,F,I,erz,ar,t,y,h.oddLimit,s03,s1,s3,s4,s5]
        ·linarith only[lev,K,M,ut,D,J,F,I,ez,ezr,erz,t,y,s0,s03,s1,s3,s5]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[lev,K,A,B,ue,D,J,F,I,ezr,erz,t,y,s03,s1,s21,s26,s27]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[lev,K,A,B,ut,ue,D,J,F,I,ez,ezr,erz,ar,t,y,s03,s1]
    ·linarith only[lev,K,A,ut,ue,D,J,F,I,erz,az,ar,t,y,s0,s03,s1,s11]
    ·rcases step53 e 0 with s2|s2
     ·linarith only[lev,K,re,A,ut,ue,D,J,F,I,ezr,erz,ar,t,y,s03,s1,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·linarith only[lev,K,re,A,ut,ue,ay,D,J,F,I,ezr,erz,ar,t,y,s03,s1,s3]
      ·rcases step53 a (2) with s4|s4
       ·linarith only[lev,K,re,B,ut,ue,D,J,F,I,ezr,erz,ar,t,y,s03,s1,s4]
       ·linarith only[lev,K,M,re,ut,D,J,F,I,ez,erz,t,y,s0,s03,s1,s2,s4]
  ·linarith only[lev,K,M,h.q.hr,re,A,ut,D,N,J,F,I,ezr,erz,az,ar,t,y]
  ·linarith only[lev,K,re,A,B,ut,ue,D,N,rb,J,F,I,erz,az,ar,t,y]
  ·linarith only[lev,h.q.hi,h.q.he.2,h.so,A,B,ut,uk,D,J,F,I,ezr,kz,kwz,t,y]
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
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,h.q.hi,M,h.q.hv.2,h.q.hK,I,F,h.so,A,uv,h.q.hc,B,N,J,K,hg,her,y,s0]
   ·linarith only[lev,h.q.hi,M,I,F,h.so,D,A,uv,av,uk,h.q.hc,N,J,K,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,M,I,F,h.so,D,A,uv,cm,B,N,J,ef,her,lf,t,y,x,s0]
    ·linarith only[lev,h.q.hi,M,I,F,h.so,D,A,uv,av,cm,N,J,ef,her,t,y,x,s0]
   ·linarith only[lev,M,I,F,D,A,uv,av,cm,B,N,J,K,ef,gr,her,t,y,x]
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
  have F:=h.pay.floor
  have I:=h.q.ha
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hi
  have Q:=h.b0
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=N;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,N,Q,I,D,J,B,A,uv,av,ue,R,K,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,Q,I,D,J,B,A,uv,ue,R,F,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,Q,I,D,J,B,A,uv,ue,R,F,K,hg,hs,rv,xmu,t,l,y,s0]
    ·linarith only[lev,Q,I,D,J,B,A,uv,ue,R,F,K,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,Q,I,D,J,B,A,uv,ue,cm,rb,K,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,Q,I,D,J,B,A,uv,ue,R,F,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 e 0 with s1|s1
     ·linarith only[lev,N,Q,re,J,B,A,ue,cm,rb,K,hs,l,x,y,g,s0,s1]
     ·rcases step53 w (0) with s2|s2
      ·linarith only[lev,N,h.bi,D,J,B,A,un,ue,cm,K,hk,l,x,y,g,s0,s2]
      ·rcases step53 i 0 with s3|s3
       ·rcases h.fix with s4|⟨s4,s41,s42⟩
        ·rcases splitGap53 h.q.hp (by decide) (0) with s5|s5
         ·linarith only[lev,Q,h.q.hv.1,D,J,B,ut,cm,K,hs,l,x,y,g,s2,s3,s4,s5]
         ·linarith only[lev,N,Q,I,D,J,B,A,ue,cm,F,K,hs,l,x,y,g,s0,s5]
        ·linarith only[lev,N,Q,I,D,J,B,ue,cm,K,hs,l,x,y,g,s0,s2,s4,s42]
       ·linarith only[lev,Q,D,re,J,B,A,ut,ue,cm,K,hs,l,x,y,g,s0,s3]
    ·have s06:1≤e:=by have:=N;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,N,Q,D,J,B,ut,uv,cm,K,hs,rv,l,x,y,g,s07,s1]
     ·linarith only[lev,N,Q,D,J,B,A,uv,ue,cm,F,K,hs,l,x,y,g,s01,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,Q,I,D,J,B,A,uv,uk,ue,R,F,K,h.q.hL,hg,hs,hL,hX,y,s0]
   ·linarith only[lev,Q,I,D,J,B,A,uv,ue,R,cm,F,K,hs,rv,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.he.2
  have D:=h.q.hX
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hi
  have K:=h.pay.pole.1
  have M:=h.pay.floor
  have N:=h.q.ha
  have Q:=h.bi
  have R:=h.b0
  have S:=h.q.hc
  have U:=h.mains60
  have V:=h.q.hp
  have W:=h.vCases
  have y0:=h.so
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
   ·linarith only[lev,R,B,A,K,ut,uv,av,ue,S,M,I,hg,high.eq,la,y,t,l,x]
   ·linarith only[lev,J,R,N,B,h.q.hs,A,ut,av,ue,S,I,F,hg,high.eq,la,y,t,x]
   ·linarith only[lev,J,R,N,B,A,ut,av,S,M,I,D,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,J,R,h.q.hv.1,N,B,h.q.hs,A,ut,av,S,I,F,D,hg,high.eq,la,y,t]
   ·linarith only[lev,J,R,B,A,K,ut,av,S,M,I,hg,high.eq,lm,la,y,t,l,x]
   ·rcases splitGap53 V (by decide) (10) with s0|s0
    ·linarith only[lev,J,R,h.q.hv.1,N,B,A,ut,av,S,I,F,hg,high.eq,la,y,t,x,s0]
    ·rcases step53 e 0 with s1|s1
     ·linarith only[lev,J,R,y0,A,ut,uv,S,I,F,high.eq,high.w2,lm,la,y,t,x,s0,s1]
     ·rcases W with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases U high with ⟨s3,s31⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33,s34⟩|⟨s3,s31,s32,s33,s34⟩
       ·linarith only[lev,J,R,B,y0,A,uv,av,cm,I,F,high.eq,lm,la,y,t,x,s0,s3]
       ·linarith only[lev,J,R,B,y0,A,ut,S,I,F,high.eq,la,y,t,x,s0,s2,s3,s32]
       ·linarith only[lev,J,R,B,y0,A,ut,av,S,I,F,high.eq,la,y,t,x,s0,s2,s3]
       ·linarith only[lev,R,y0,A,ut,av,S,I,F,high.eq,high.w2,lm,la,y,t,x,s0,s32,s33]
       ·linarith only[lev,R,y0,A,ut,av,S,I,F,high.eq,high.w2,lm,la,y,t,x,s0,s32,s33]
      ·have s26:1≤e:=by have:=J;omega
       linarith only[lev,J,R,B,A,ut,av,S,I,F,hg,high.eq,la,y,t,x,s0,s21,s23]
   ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[lev,J,Q,B,A,uv,av,cm,I,D,high.w2,high.w5,lm,la,g,y,t,l,s01]
    ·linarith only[lev,Q,h.q.hv.2,N,A,ut,av,cm,I,D,high.eq,high.w2,g,y,t,l,s01,s02,s03]
    ·rcases W with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
       ·rcases splitGap53 V (by decide) (10) with s4|s4
        ·linarith only[lev,Q,N,B,K,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s03,s2,s4]
        ·linarith only[lev,J,Q,B,ut,cm,M,I,D,high.w5,lm,g,y,t,l,s0,s03,s1,s4]
       ·linarith only[lev,Q,B,A,ut,ya,cm,M,I,D,high.w5,lm,g,y,t,l,s0,s03,s1,s3]
      ·linarith only[lev,Q,B,ut,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s0,s01,s03,s1,s2]
     ·have s16:1≤e:=by have:=J;omega
      linarith only[lev,J,Q,B,ut,cm,I,D,high.eq,high.w2,high.w5,g,y,t,l,s03,s1,s11,s15]
    ·linarith only[lev,Q,N,B,A,ut,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s02,s03]
    ·linarith only[lev,Q,N,B,A,ut,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s02,s03]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,R,B,A,uv,av,cm,M,I,F,D,high.w2,high.w5,lm,la,g,y7,eq7,s01]
     ·linarith only[lev,N,B,A,K,uv,av,cm,I,F,D,high.eq,high.w2,la,g,y7,eq7,s02,s03]
     ·linarith only[lev,Q,B,A,ut,uv,av,cm,M,I,F,D,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,N,B,A,ut,av,cm,I,F,D,high.w2,high.w5,lm,la,g,y7,eq7,s02,s03]
     ·linarith only[lev,N,B,A,ut,av,cm,I,F,D,high.w2,high.w5,lm,la,g,y7,eq7,s02,s03]
    ·linarith only[lev,Q,h.q.hv.2,N,B,A,ut,av,cm,M,I,F,D,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,R,B,A,K,ut,uv,av,M,I,F,D,high.eq,lm,la,g,cg,y,s0]
   ·linarith only[lev,J,R,B,A,K,ut,av,I,D,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases U high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[lev,R,B,A,uv,av,I,F,D,high.w2,high.w5,lm,la,cg,y,s0,s1,s11,s2]
     ·linarith only[lev,J,Q,N,B,A,av,I,F,D,high.eq,high.w5,lm,g,cg,y,s0,s11,s21]
    ·rcases splitGap53 V (by decide) (20) with s2|s2
     ·linarith only[lev,R,N,B,A,K,av,I,F,D,high.eq,high.w2,la,cg,y,s0,s12,s13,s2]
     ·rcases W with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,J,Q,N,A,ut,av,I,F,D,high.eq,high.w2,high.w5,g,cg,y,s0,s13,s4]
       ·linarith only[lev,Q,A,K,ut,av,I,F,D,high.eq,g,cg,y,s0,s12,s13,s2,s3,s4]
      ·have s36:1≤e:=by have:=J;omega
       linarith only[lev,Q,B,A,ut,av,I,F,D,high.eq,high.w2,g,cg,y,s0,s12,s13,s3,s31]
    ·rcases W with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 V (by decide) (20) with s3|s3
      ·linarith only[lev,J,Q,N,B,A,K,av,I,F,D,high.w2,high.w5,lm,la,cg,y,s0,s3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
       ·rcases step53 a (0) with s5|s5
        ·rcases step53 e 0 with s6|s6
         ·linarith only[lev,J,Q,N,A,ut,av,I,F,D,high.w2,high.w5,lm,g,cg,y,s0,s11,s6]
         ·linarith only[lev,J,Q,ut,av,I,F,D,high.eq,lm,g,cg,y,s0,s13,s2,s3,s5,s6]
        ·rcases splitGap53 V (by decide) (21) with s6|s6
         ·linarith only[lev,Q,B,ut,I,F,D,high.eq,lm,g,cg,y,s0,s1,s11,s13,s2,s5,s6]
         ·linarith only[lev,J,B,y0,A,ut,ay,I,F,D,high.w5,la,g,cg,y,s0,s1,s2,s4,s6]
       ·rcases splitGap53 V (by decide) (21) with s5|s5
        ·linarith only[lev,J,Q,B,A,ut,ya,I,F,D,high.w5,lm,g,cg,y,s0,s1,s2,s4,s5]
        ·linarith only[lev,J,Q,B,y0,A,ut,I,F,D,high.w5,g,cg,y,s0,s1,s2,s5]
     ·have s26:1≤e:=by have:=J;omega
      linarith only[lev,J,Q,B,A,ut,I,F,D,high.eq,high.w2,g,cg,y,s0,s13,s2,s21,s25]
    ·linarith only[lev,Q,B,A,ut,av,I,F,D,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s11,s13]
    ·linarith only[lev,Q,B,A,ut,av,I,F,D,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s11,s13]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,J,R,B,A,K,ut,av,I,F,D,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,R,B,A,K,ut,uv,av,ue,M,I,high.w2,lm,la,g,cg,y,s02,s03]
   ·linarith only[lev,J,R,B,A,K,ut,av,cm,I,F,D,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,R,B,A,K,uv,av,ue,M,I,F,D,high.w2,high.w5,lm,la,g,cg,y]
theorem rG32y60p3:Rules53 .g 32 ⟨747513707,747513706,-814291861,211247985,448826942,-642398383,-165139559,0,41620833,1051545455,12001360,1500000000960,-232678371,2120,24582625,3485640,13765898⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hL
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.cz
  have K:=h.pay.floor
  have M:=h.bi
  have N:=h.q.hv.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,M,B,A,un,ue,I,J,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[lev,h.so,B,A,uv,ue,I,K,J,D,F,erz,kz,az,t,y,s0,s01]
   ·linarith only[lev,M,re,B,A,ue,I,K,J,D,F,ez,ezr,erz,ar,t,y,s01]
   ·linarith only[lev,M,N,h.q.hr,re,B,A,ut,I,J,D,F,erz,az,ar,t,y,s03]
   ·linarith only[lev,M,re,B,A,ue,I,K,J,D,F,ez,ezr,erz,ar,t,y,s03]
   ·linarith only[lev,M,N,re,B,A,ut,I,J,D,F,ez,erz,az,t,y,s02,s03]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[lev,M,re,B,A,ut,I,J,D,F,ez,ezr,erz,ar,t,y,s03,s1]
    ·linarith only[lev,h.so,B,A,uv,ue,cm,K,J,D,F,erz,kz,t,y,s03,s1,s11]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·linarith only[lev,M,re,A,I,J,D,F,ez,ezr,erz,ar,t,y,s03,s1,s2,s3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
       ·linarith only[lev,M,re,A,ut,ay,I,J,D,F,ezr,erz,ar,t,y,s03,s1,s3,s4]
       ·rcases step53 a (2) with s5|s5
        ·linarith only[lev,M,re,A,ut,I,J,D,F,erz,ar,t,y,h.oddLimit,s03,s1,s3,s4,s5]
        ·linarith only[lev,M,N,re,A,ut,I,J,D,F,ez,erz,t,y,s03,s1,s3,s5]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[lev,M,B,A,ue,I,J,D,F,ezr,erz,t,y,s03,s1,s21,s26,s27]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[lev,M,B,A,ut,ue,I,J,D,F,ez,ezr,erz,ar,t,y,s03,s1]
    ·linarith only[lev,h.so,B,A,uv,ue,cm,K,J,D,F,erz,kz,t,y,s03,s1,s11]
    ·rcases step53 e 0 with s2|s2
     ·linarith only[lev,M,re,B,A,I,J,D,F,ez,ezr,erz,ar,t,y,s03,s1,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·linarith only[lev,M,re,B,A,ut,ay,I,J,D,F,ezr,erz,ar,t,y,s03,s1,s3]
      ·rcases step53 a (2) with s4|s4
       ·linarith only[lev,M,re,B,A,ut,I,J,D,F,ezr,erz,ar,t,y,s03,s1,s4]
       ·linarith only[lev,M,N,re,A,ut,I,J,D,F,ez,erz,t,y,s03,s1,s2,s4]
  ·linarith only[lev,M,N,h.q.hv.2,h.q.hr,B,A,ut,I,rb,J,D,F,ez,erz,t,y]
  ·linarith only[lev,M,re,B,A,ut,ue,I,K,rb,J,D,F,erz,az,ar,t,y]
  ·linarith only[lev,h.q.hi,h.q.he.2,h.so,B,A,ut,uk,I,J,D,F,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.pay.floor
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.q.ha
  have N:=h.b0
  have Q:=h.cz
  have R:=h.q.hi
  have S:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,N,h.q.hK,M,S,B,A,uv,uk,F,I,Q,J,K,hg,ie,lf,y,s0]
   ·linarith only[lev,R,N,M,D,S,B,A,uv,av,uk,F,Q,J,K,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,N,D,B,A,uv,uk,ur,F,Q,J,hg,ie,ef,lf,y,x,s0]
    ·linarith only[lev,R,N,M,D,S,B,A,av,F,Q,J,hg,ie,her,t,y,x,s0]
   ·linarith only[lev,R,N,D,S,B,A,uv,uk,F,Q,J,K,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,R,N,M,D,S,B,A,uv,F,I,Q,K,hg,ef,gr,lf,y2,l]
   ·linarith only[lev,N,M,D,S,B,A,uv,F,I,Q,J,K,hg,ef,gr,lf,z3,y]
  ·linarith only[lev,N,D,B,A,uv,uk,F,Q,J,K,hg,ie,ef,gr,lf,t,y]
  ·linarith only[lev,N,M,D,B,A,uv,F,I,Q,J,K,ie,hw,ef,gr,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.q.ha
  have N:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,N,K,D,I,B,A,uv,uk,F,rb,J,hg,ie,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,N,I,B,A,uv,uk,F,rb,J,hg,ie,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,N,K,D,I,B,A,uv,uk,F,rb,J,ie,hs,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,N,I,B,A,uv,uk,F,rb,J,hg,ie,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,h.q.hK,K,D,I,B,A,uk,cm,rb,J,h.q.hL,ie,hs,rv,hX,lmu,y,g,s0]
    ·linarith only[lev,N,D,I,B,A,uv,uk,F,rb,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only[lev,h.q.hi,D,I,B,A,uk,ur,yn,cm,rb,J,hs,rv,l,x,y,g,h.oddLimit]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,K,D,h.q.hs,I,B,A,uv,F,h.pay.floor,rb,J,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
   ·linarith only[lev,N,I,B,A,uv,uk,F,rb,J,ie,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.q.ha
  have K:=h.cz
  have M:=h.q.hi
  have N:=h.b0
  have Q:=h.so
  have R:=h.q.hc
  have S:=h.mains60
  have U:=h.q.hv.1
  have V:=h.q.hp
  have W:=h.bi
  have y0:=h.vCases
  have y1:=h.q.hs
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
   ·linarith only[lev,N,J,D,Q,B,A,av,uk,R,K,hg,high.eq,lm,lb,y,t,l,x]
   ·linarith only[lev,N,J,D,Q,B,A,ut,av,R,K,I,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,N,J,D,Q,B,A,ut,av,R,K,F,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 V (by decide) (13) with s0|s0
    ·linarith only[lev,N,U,J,D,Q,B,A,ut,R,K,I,F,hg,high.eq,la,y,t,s0]
    ·rcases S high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
     ·linarith only[lev,N,J,D,y1,Q,B,A,ut,av,cm,K,I,F,high.w2,lm,lb,y,s1]
     ·rcases splitGap53 V (by decide) (14) with s2|s2
      ·linarith only[lev,N,U,J,D,Q,B,A,ut,R,K,I,F,hg,ie,high.eq,y,t,s2]
      ·linarith only[lev,M,N,J,D,Q,B,A,av,R,cm,K,I,F,ie,high.eq,y,t,s2]
     ·linarith only[lev,M,N,D,Q,B,A,ut,av,R,K,I,F,high.eq,y,t,s0,s12,s13]
     ·linarith only[lev,M,N,J,D,Q,B,A,uv,av,R,K,I,F,high.eq,y,t,s0,s11]
     ·linarith only[lev,M,N,D,Q,B,A,ut,av,R,K,I,F,high.eq,y,t,s0,s11,s14]
   ·linarith only[lev,N,J,D,Q,B,A,ut,av,R,K,hg,high.eq,lm,la,y,t,l,x]
   ·rcases splitGap53 V (by decide) (10) with s0|s0
    ·linarith only[lev,N,U,J,Q,B,A,ut,R,K,I,hg,ie,high.eq,lm,y,t,x,s0]
    ·rcases step53 e 0 with s1|s1
     ·rcases splitGap53 V (by decide) (11) with s2|s2
      ·linarith only[lev,N,U,J,Q,B,A,ut,R,K,I,hg,ie,high.eq,y,t,x,s1,s2]
      ·linarith only[lev,M,N,D,Q,B,A,ut,av,cm,K,I,ie,high.eq,g,y,t,x,s2]
     ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only[lev,M,N,Q,B,A,ut,R,K,I,high.eq,high.w2,la,y,t,x,s0,s1,s2]
      ·have s26:1≤e:=by have:=M;omega
       linarith only[lev,N,Q,B,A,ut,R,K,I,hg,high.eq,high.w2,la,y,t,x,s1,s21,s23]
   ·rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[lev,N,J,D,y1,Q,B,A,ut,av,cm,K,F,high.w2,lm,lb,y,l,s0]
    ·rcases step53 b 0 with s1|s1
     ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 V (by decide) (10) with s3|s3
       ·linarith only[lev,M,J,D,A,ut,cm,K,F,high.w2,high.w5,la,g,y,t,l,s01,s03,s3]
       ·linarith only[lev,M,W,A,ut,cm,K,F,ie,high.eq,high.w2,g,y,t,l,s01,s03,s2,s3]
      ·have s26:1≤e:=by have:=M;omega
       linarith only[lev,B,A,ut,cm,K,F,high.eq,high.w2,high.w5,g,y,t,l,s01,s03,s1,s21,s26]
     ·linarith only[lev,W,J,D,A,ut,cm,K,F,ie,high.eq,high.w2,g,y,t,l,s01,s03,s1]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,M,W,A,ut,cm,K,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s03,s1]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[lev,W,B,A,ut,cm,K,F,high.w2,high.w5,lm,g,y,t,l,s03,s1,s11,s16]
    ·linarith only[lev,W,J,D,A,ut,cm,K,F,ie,high.w2,high.w5,lm,g,y,t,l,s03,s04]
    ·linarith only[lev,W,J,D,A,ut,cm,K,F,ie,high.w2,high.w5,lm,g,y,t,l,s03,s04]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,N,J,D,y1,Q,B,A,ut,av,cm,K,I,F,high.w2,lm,lb,y7,s0]
     ·linarith only[lev,D,B,A,ut,av,cm,K,I,F,ie,high.eq,high.w2,high.w5,la,g,y7,eq7,s03]
     ·linarith only[lev,W,D,B,A,ut,cm,h.pay.floor,K,I,F,ie,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,D,B,A,ut,av,cm,K,I,F,ie,high.eq,high.w2,high.w5,la,g,y7,eq7,s04]
     ·linarith only[lev,M,W,D,B,A,ut,cm,K,I,F,high.w2,high.w5,lm,g,y7,eq7,s03,s04]
    ·rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,N,J,D,y1,Q,B,A,ut,av,cm,rb,K,I,F,high.w2,lm,y,s0]
     ·linarith only[lev,N,J,D,Q,B,A,ut,cm,K,I,F,high.w2,high.w5,lm,g,y,ge8,s03]
     ·linarith only[lev,M,J,D,B,A,ut,cm,K,I,F,high.w2,high.w5,lm,la,g,y,ge8,s03]
     ·linarith only[lev,N,J,D,Q,B,A,ut,cm,K,I,F,high.w2,high.w5,lm,g,y,ge8,s04]
     ·linarith only[lev,M,J,D,B,A,ut,cm,K,I,F,high.w2,high.w5,lm,la,g,y,ge8,s04]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,M,N,J,D,Q,B,A,av,K,I,F,high.eq,high.w2,lm,g,cg,y,s0]
   ·linarith only[lev,M,N,J,D,Q,B,A,ut,av,K,F,high.w2,lm,lb,cg,y,s0,s02]
   ·linarith only[lev,M,N,J,D,Q,B,A,ut,K,I,F,high.w2,high.w5,lm,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,M,N,D,Q,B,A,av,K,I,F,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,M,N,J,D,Q,B,A,uv,av,K,high.eq,high.w2,lm,cg,y,s0,s02,s03]
   ·linarith only[lev,M,N,J,D,B,A,ut,cm,K,I,F,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,M,N,D,Q,B,A,uv,av,cm,K,I,F,high.w2,lm,la,lb,cg,y]
theorem rG32y60p4:Rules53 .g 32 ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hX
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,h.bi,D,A,un,yn,F,h.cz,ezr,erz,kz,l,x,y,B]
  ·linarith only[lev,h.q.hi,h.bi,D,A,un,yn,F,h.cz,I,J,ezr,erz,kz,t,y,B]
  ·linarith only[lev,h.bi,h.q.hv.2,D,A,uv,yn,F,h.cz,I,J,ezr,erz,kz,t,y,B]
  ·linarith only[lev,h.bi,h.q.hv.2,D,A,uv,yn,F,h.cz,I,J,ezr,erz,kz,t,y,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.he.2,A,yn,F,h.cz,I,J,ez,ezr,erz,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,J,N,h.q.hK,B,K,A,un,uv,yn,h.q.hc,M,D,I,hg,her,y,s0]
   ·linarith only[lev,F,J,h.q.ha,B,K,A,un,uv,ue,yn,h.q.hc,M,D,I,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,F,J,N,re,K,A,uv,yn,cm,M,D,her,t,y,x,h.oddLimit,s0]
    ·rcases splitGap53 h.q.hp (by decide) (17) with s1|s1
     ·linarith only[lev,F,J,N,B,K,A,un,av,yn,h.q.hc,M,D,hg,t,y,x,s0,s1]
     ·linarith only[lev,F,J,h.q.ha,B,K,A,un,uv,av,yn,cm,M,D,t,y,x,s0,s1]
   ·linarith only[lev,F,J,B,K,A,un,uv,yn,cm,M,D,I,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,F,J,B,K,A,un,uv,yn,cm,M,D,I,ef,gr,her,y2,l]
   ·linarith only[lev,F,J,B,K,A,un,uv,ue,yn,cm,M,D,I,gr,her,z3,y]
  ·linarith only[lev,F,J,B,K,A,un,uv,ue,yn,cm,M,D,I,ef,gr,her,y]
  ·linarith only[lev,F,J,N,B,K,A,uv,yn,cm,M,D,I,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=D;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,D,I,F,Q,B,J,A,uv,yn,N,K,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,I,F,B,J,A,un,uv,yn,N,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,I,Q,B,J,A,uv,ue,yn,N,K,hs,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,D,I,F,B,J,A,uv,yn,N,K,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,I,Q,B,J,A,uv,ue,yn,cm,K,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,D,I,F,B,J,A,uv,yn,N,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,re,J,ut,av,ue,yn,ay,cm,K,ie,hk,rv,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,D,I,B,J,ut,uv,yn,cm,K,hs,rv,l,x,y,g,s07,s1]
     ·linarith only[lev,D,I,B,J,A,un,uv,yn,cm,K,hs,rv,l,x,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,I,F,Q,B,J,A,un,uv,yn,N,K,h.q.hL,h.q.hX,hg,hs,rv,y,s0]
   ·linarith only[lev,D,I,B,J,A,un,uv,yn,cm,K,hs,rv,hL,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.he.2
  have B:=h.q.hL
  have D:=h.q.hX
  have F:=h.q.hi
  have I:=h.pay.pole.1
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.q.hc
  have N:=h.bi
  have Q:=h.so
  have R:=h.b0
  have S:=h.vCases
  have U:=h.q.hp
  have V:=h.mains60
  have W:=h.q.ha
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
   ·linarith only[lev,R,K,A,Q,I,uv,ay,M,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,R,K,A,Q,I,uv,ay,M,J,B,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,R,K,A,Q,I,uv,ay,M,J,D,hg,high.eq,hw,high.w2,la,y,t,l]
   ·rcases splitGap53 U (by decide) (13) with s0|s0
    ·linarith only[lev,R,K,A,Q,ut,uv,av,yn,M,J,B,D,hg,high.eq,la,y,t,s0]
    ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·linarith only[lev,F,R,K,A,Q,uv,ay,M,J,B,D,hg,high.eq,la,y,t,s0,s1,s2]
      ·linarith only[lev,R,A,Q,av,yn,ay,M,J,B,D,hg,high.eq,la,y,t,s0,s1,s21]
     ·rcases splitGap53 U (by decide) (14) with s2|s2
      ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only[lev,R,Q,ut,av,yn,ay,M,J,B,D,hg,high.eq,la,y,t,s0,s1,s3]
       ·have s36:1≤e:=by have:=F;omega
        linarith only[lev,R,K,A,I,uv,yn,M,J,B,D,hg,high.eq,la,y,t,s2,s31,s33]
      ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only[lev,F,R,Q,I,uv,yn,M,J,B,D,ie,high.eq,high.w2,la,y,t,s2,s3]
       ·have s36:1≤e:=by have:=F;omega
        linarith only[lev,F,Q,I,un,uv,ay,cm,J,B,D,ie,high.eq,la,g,y,t,s2,s31]
     ·linarith only[lev,F,R,K,A,Q,I,uv,ay,M,J,B,D,hg,high.eq,la,y,t,s0,s12]
     ·linarith only[lev,R,Q,I,uv,yn,M,J,B,D,hg,ie,high.eq,high.w2,la,y,t,s0,s11]
     ·linarith only[lev,R,Q,I,uv,yn,M,J,B,D,hg,ie,high.eq,high.w2,la,y,t,s0,s11]
   ·linarith only[lev,R,K,A,Q,I,un,uv,ay,M,J,hg,high.eq,high.w2,la,y,t,l,x]
   ·rcases splitGap53 U (by decide) (10) with s0|s0
    ·linarith only[lev,R,K,W,A,Q,ut,av,yn,M,J,B,hg,high.eq,la,y,t,x,s0]
    ·rcases step53 e 0 with s1|s1
     ·linarith only[lev,F,R,Q,I,uv,av,yn,M,J,B,hg,ie,high.eq,la,y,t,x,s0,s1]
     ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases V high with ⟨s3,s31⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33,s34⟩|⟨s3,s31,s32,s33,s34⟩
       ·rcases h.uCases with s4|⟨s40,s41,s42,s43,s44⟩
        ·linarith only[lev,F,R,Q,av,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s2,s3,s4]
        ·linarith only[lev,F,N,A,Q,uv,ay,M,J,B,high.eq,la,y,t,x,s0,s2,s3,s42]
       ·linarith only[lev,F,R,Q,ut,av,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s2,s3]
       ·linarith only[lev,F,R,Q,ut,av,yn,M,J,B,high.eq,la,y,t,x,s0,s2,s3,s32]
       ·linarith only[lev,F,Q,ut,av,yn,M,J,B,hg,high.eq,la,y,t,x,s0,s1,s2,s31]
       ·linarith only[lev,F,Q,ut,av,yn,M,J,B,hg,high.eq,la,y,t,x,s0,s1,s2,s31]
      ·have s26:1≤e:=by have:=F;omega
       rcases splitGap53 U (by decide) (11) with s3|s3
       ·linarith only[lev,R,K,A,I,uv,yn,M,J,B,hg,high.eq,la,y,t,x,s21,s23,s3]
       ·linarith only[lev,F,Q,I,un,uv,ay,cm,J,B,ie,high.eq,la,g,y,t,x,s21,s3]
   ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[lev,F,N,A,Q,uv,ay,cm,J,D,high.w2,high.w5,la,g,y,t,l,s0,s1]
     ·linarith only[lev,N,K,A,av,yn,cm,J,D,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s11]
    ·rcases step53 b 0 with s1|s1
     ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only[lev,N,ut,av,yn,cm,J,D,high.eq,high.w2,high.w5,g,y,t,l,s01,s02,s1,s2]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[lev,F,N,A,ut,ay,cm,J,D,high.eq,high.w2,g,y,t,l,s02,s2,s21,s25]
     ·linarith only[lev,N,K,ut,av,yn,ay,cm,J,D,high.eq,high.w2,g,y,t,l,s0,s02,s1]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,N,A,ut,av,yn,cm,J,D,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·have s16:1≤e:=by have:=F;omega
      linarith only[lev,F,N,A,ut,ay,cm,J,D,high.eq,high.w2,high.w5,g,y,t,l,s1,s11,s15]
    ·linarith only[lev,F,N,ut,ay,cm,J,D,ie,high.eq,high.w2,lm,g,y,t,l,s0,s01,s02]
    ·linarith only[lev,F,N,ut,ay,cm,J,D,ie,high.eq,high.w2,lm,g,y,t,l,s0,s01,s02]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·rcases h.fix with s1|⟨s1,s11,s12⟩
      ·linarith only[lev,F,N,K,A,uv,ay,cm,J,B,D,high.eq,high.w2,high.w5,g,y7,eq7,s0,s1]
      ·linarith only[lev,N,K,A,av,yn,cm,J,B,D,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s11]
     ·linarith only[lev,F,N,A,ut,uv,av,ay,cm,J,B,D,high.eq,high.w2,g,y7,eq7,s0,s02]
     ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·linarith only[lev,N,A,ut,av,yn,cm,J,B,D,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·have s16:1≤e:=by have:=F;omega
       linarith only[lev,F,N,A,ut,ay,cm,J,B,D,high.eq,high.w2,high.w5,g,y7,eq7,s1,s11,s15]
     ·linarith only[lev,N,K,ut,ay,cm,J,B,D,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s02]
     ·linarith only[lev,N,K,ut,ay,cm,J,B,D,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s02]
    ·linarith only[lev,F,N,A,Q,I,un,uv,ay,cm,J,B,D,high.eq,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,F,R,K,A,Q,I,uv,ay,J,B,D,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,F,R,K,A,Q,I,uv,ay,J,D,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[lev,F,R,A,Q,uv,ay,J,B,D,high.eq,high.w2,lm,la,cg,y,s0,s1,s2]
     ·rcases splitGap53 U (by decide) (20) with s3|s3
      ·linarith only[lev,N,K,W,A,av,yn,J,B,D,high.w2,high.w5,lm,la,cg,y,s0,s1,s3]
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,N,av,ay,J,B,D,ie,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s21,s4]
       ·rcases h.uCases with s5|⟨s50,s51,s52,s53,s54⟩
        ·linarith only[lev,N,A,av,yn,J,B,D,high.eq,high.w2,lm,g,cg,y,s0,s1,s21,s3,s5]
        ·linarith only[lev,N,K,uv,ay,J,B,D,ie,high.eq,high.w5,lm,g,cg,y,s0,s1,s21,s52]
    ·rcases splitGap53 U (by decide) (20) with s2|s2
     ·linarith only[lev,N,K,W,I,av,yn,J,B,D,high.eq,high.w2,lm,la,cg,y,s0,s12,s2]
     ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,F,N,ut,yn,J,B,D,high.eq,high.w2,g,cg,y,s0,s1,s11,s12,s3,s4]
       ·linarith only[lev,N,ut,av,yn,J,B,D,ie,high.eq,high.w2,g,cg,y,s0,s12,s2,s3,s4]
      ·have s36:1≤e:=by have:=F;omega
       rcases splitGap53 U (by decide) (21) with s4|s4
       ·linarith only[lev,N,K,ut,av,yn,J,B,D,high.w2,g,cg,y,s0,s12,s3,s31,s33,s4]
       ·linarith only[lev,F,N,ut,uv,ay,J,B,D,high.eq,high.w2,g,cg,y,s0,s12,s31,s35,s4]
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 U (by decide) (20) with s3|s3
      ·linarith only[lev,N,K,W,A,ut,av,yn,J,B,D,high.w2,high.w5,lm,la,cg,y,s0,s3]
      ·linarith only[lev,N,ut,av,yn,J,B,D,high.eq,high.w2,lm,g,cg,y,s0,s1,s11,s2,s3]
     ·have s26:1≤e:=by have:=F;omega
      linarith only[lev,F,N,A,ut,ay,J,B,D,high.eq,high.w2,g,cg,y,s0,s12,s2,s21,s25]
    ·linarith only[lev,F,N,ut,ay,J,B,D,ie,high.eq,high.w2,lm,g,cg,y,s0,s1,s11,s12]
    ·linarith only[lev,F,N,ut,ay,J,B,D,ie,high.eq,high.w2,lm,g,cg,y,s0,s1,s11,s12]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,F,R,K,A,Q,I,uv,ay,J,B,D,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,R,A,Q,ut,uv,av,yn,J,high.eq,high.w2,lm,la,cg,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=F;omega
     linarith only[lev,F,N,A,ut,uv,ay,cm,J,high.eq,high.w2,la,g,y,s0,s02,s03,s11,s15]
   ·linarith only[lev,F,N,A,Q,ut,uv,ay,cm,J,B,D,high.eq,high.w2,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,F,R,A,Q,I,uv,ue,ay,J,B,D,high.eq,hw,high.w2,la,g,cg,y]
