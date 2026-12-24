import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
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
private theorem many32 {H G c t L xT:ℤ}
 (b:G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤G∧4*H≤c))
 (hh:16≤H) (lo:2*H≤G)
 (two:G=2*H → 4*t≤9*H∨(4*t=10*H∧0≤L)∨11*H≤4*t)
 (three:G=3*H → 4*t≤15*H∨(4*t=16*H∧0≤L∧ -H≤xT)∨17*H≤4*t):
 (G=2*H∧c=G∧4*t≤9*H)∨(G=2*H∧c=G∧4*t=10*H∧0≤L)∨(G=2*H∧c=G∧11*H≤4*t)∨
 (G=3*H∧2*G≤3*c∧4*t≤15*H)∨(G=3*H∧2*G≤3*c∧4*t=16*H∧0≤L∧ -H≤xT)∨(G=3*H∧2*G≤3*c∧17*H≤4*t)∨
 (4*H≤G∧4*H≤c):=by
 rcases b with b|⟨g,h⟩|⟨g,h⟩|h
 ·omega
 ·rcases two g with a|⟨a,l⟩|a
  ·exact .inl ⟨g,h,a⟩
  ·exact .inr (.inl ⟨g,h,a,l⟩)
  ·exact .inr (.inr (.inl ⟨g,h,a⟩))
 ·right;right;right
  rcases three g with a|⟨a,l,x⟩|a
  ·exact .inl ⟨g,h,a⟩
  ·exact .inr (.inl ⟨g,h,a,l,x⟩)
  ·exact .inr (.inr (.inl ⟨g,h,a⟩))
 ·right;right;right;right;right;right;exact h

private theorem yz32_psi {H t z L xT yW:ℤ} (hh:16≤H) (zn:0≤z)
 (w:Zero (TSpec62 .psi) H t z L xT yW):
  (t=0 → 0≤yW) ∧
  (4*t=H → -3*H≤yW) ∧
  (2*H≤4*t → -6*H≤yW) ∧
  (4*t≤ -H → 4*H+24*(t)≤yW):=by
 simp only[Zero,TSpec62,psiSpec] at w
 omega
private theorem yf32_psi {H t yW:ℤ} (hh:16≤H)
 (w:(TSpec62 .psi).low*H+(TSpec62 .psi).penalty*min 0 (4*t)≤yW):
  (4*t≤0 → -6*H+4*(t)≤yW) ∧
  (H≤4*t → -6*H≤yW):=by
 simp only[TSpec62,psiSpec] at w
 omega
private theorem yn32_psi {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .psi) G H a r w i L xT yW):
  (G=H → 6*H-12*(r+i)≤yW) ∧
  (2*H≤G → 8*G-14*(r+i)-2*H≤yW):=by
 obtain ⟨M,choice,_,_,_,rest,one⟩:=f
 simp only[TSpec62,psiSpec] at rest one
 constructor
 ·intro eq
  specialize one eq
  omega
 intro lo
 specialize rest (by omega)
 omega
private theorem ym32_psi {H t L xT yW:ℤ} (hh:16≤H)
 (w:Main (TSpec62 .psi) H t L xT yW):
  (4*t≤2*H → -6*H≤yW) ∧
  (4*t=3*H → -4*H≤yW) ∧
  (4*t=4*H → -2*H≤yW) ∧
  (4*t=5*H → 0≤yW) ∧
  (4*t=6*H → -3*H≤yW) ∧
  (7*H≤4*t → -6*H≤yW):=by
 simp only[Main,TSpec62,psiSpec] at w
 omega

private theorem yz32_aux {H t z L xT yW:ℤ} (hh:16≤H) (zn:0≤z)
 (w:Zero (TSpec62 .aux) H t z L xT yW):
  (t=0 → -6*z≤yW) ∧
  (4*t=H → -4*H-2*z≤yW) ∧
  (2*H≤4*t → -6*H≤yW) ∧
  (4*t≤ -H → -2*H+8*(t)-2*z≤yW):=by
 simp only[Zero,TSpec62,auxSpec] at w
 omega
private theorem yf32_aux {H t yW:ℤ} (hh:16≤H)
 (w:(TSpec62 .aux).low*H+(TSpec62 .aux).penalty*min 0 (4*t)≤yW):
  (4*t≤0 → -6*H≤yW) ∧
  (H≤4*t → -6*H≤yW):=by
 simp only[TSpec62,auxSpec] at w
 omega
private theorem yn32_aux {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .aux) G H a r w i L xT yW):
  (G=H → 15*H-24*(r+i)≤yW) ∧
  (2*H≤G → 8*G-14*(r+i)-4*H≤yW):=by
 obtain ⟨M,choice,_,_,_,rest,one⟩:=f
 simp only[TSpec62,auxSpec] at rest one
 constructor
 ·intro eq
  specialize one eq
  omega
 intro lo
 specialize rest (by omega)
 omega
private theorem ym32_aux {H t L xT yW:ℤ} (hh:16≤H)
 (w:Main (TSpec62 .aux) H t L xT yW):
  (4*t≤2*H → -6*H≤yW) ∧
  (4*t=3*H → 0≤yW) ∧
  (4*t=4*H → 3*H≤yW) ∧
  (4*t=5*H → -2*H≤yW) ∧
  (4*t=6*H → -6*H≤yW) ∧
  (7*H≤4*t → -6*H≤yW):=by
 simp only[Main,TSpec62,auxSpec] at w
 omega

private theorem ym32_skip {H t L xT yW:ℤ} (hh:16≤H) (w:Main (TSpec62 .skip) H t L xT yW)
  (eq:4*t=6*H):False:=by
 norm_num[Main,TSpec62,skipSpec] at w
 omega
private theorem boost32_psi {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .psi) G H a r w i L xT yW) (g:G=H):
 (H≤2*(r+i) ∨ 6*H≤yW) ∧ -4*H≤yW:=by
 obtain ⟨M,choice,_,_,_,_,one⟩:=f
 specialize one g
 simp only[TSpec62,psiSpec] at one
 omega
private theorem boost32_aux {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .aux) G H a r w i L xT yW) (g:G=H):
 (H≤2*(r+i) ∨ 15*H≤yW) ∧ -2*H≤yW:=by
 obtain ⟨M,choice,_,_,_,_,one⟩:=f
 specialize one g
 simp only[TSpec62,auxSpec] at one
 omega
theorem rG32Mix62Psi:MixRules62 .psi 32 ⟨6843629,6843629,-5918524,1646988,3492160,-5139148,-1169003,0,56884,0,100000,450000,-1743557,0,152354,0,59105⟩ 100366:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨yy0,yy1,yy8,yy10⟩:=yz32_psi h.q.hH h.cz mix
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·have mx:=yy0 t
   linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,h.pay.pole.1,un,ezr,erz,t,l,y,mx]
  ·have mx:=yy1 t
   rcases h.zeros60 with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.floor,h.limit,un,lev,ezr,erz,az,h.q.hL,t,y,mx,s0h1]
   ·linarith only[h.q.hc,h.q.hr,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,ut,ue,lev,ez,erz,h.q.hL,t,y,mx,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pos,h.limit,ut,lev,erz,h.q.hL,t,y,mx,s0h0,s0h3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.limit,re,ut,lev,ez,ezr,erz,h.q.hL,t,y,mx,s0h0,s0h3]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.pay.pos,ut,ue,lev,erz,az,h.q.hL,t,y,mx,s0h0,s0h3]
   ·rcases h.noGPay with s1h0|⟨s1h0,s1h1⟩|s1h0
    ·linarith only[h.q.hc,h.q.hr,h.pay.floor,h.limit,ut,ue,lev,ez,erz,h.q.hL,t,y,mx,s0h0,s0h3,s1h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,ut,uv,lev,erz,kz,h.q.hL,y,mx,s0h0,s1h0]
    ·rcases step53 e (0) with s2h0|s2h0
     ·linarith only[h.q.hc,h.q.hr,h.pay.pole.1,h.limit,h.oddLimit,ut,ay,lev,ezr,erz,h.q.hL,t,y,mx,s0h3,s1h0,s2h0]
     ·rcases step53 a (2) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,re,ut,lev,erz,h.q.hL,t,y,mx,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·rcases step53 p (88) with s4h0|s4h0
       ·rcases splitGap53 h.q.hp (by decide) (0) with s5h0|s5h0
        ·linarith only[h.q.hc,h.q.hv.1,ut,lev,ez,erz,h.q.hL,t,y,mx,s0h0,s1h0,s2h0,s3h0,s4h0,s5h0]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,ut,lev,ez,erz,h.q.hL,t,y,mx,s0h0,s0h3,s1h0,s2h0,s5h0]
       ·linarith only[h.q.hc,h.q.hi,re,ut,lev,ez,erz,h.q.hL,t,y,mx,s0h0,s2h0,s4h0]
   ·rcases h.noGPay with s1h0|⟨s1h0,s1h1⟩|s1h0
    ·linarith only[h.q.hc,h.q.hr,h.pay.floor,h.limit,ut,ue,lev,ez,erz,h.q.hL,t,y,mx,s0h0,s0h3,s1h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,ut,uv,lev,kz,h.q.hL,t,y,mx,s0h0,s1h0]
    ·rcases step53 e (0) with s2h0|s2h0
     ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.pay.floor,h.limit,ut,lev,erz,h.q.hL,t,y,mx,s0h0,s0h3,s1h0,s2h0]
     ·rcases step53 a (2) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hv.1,re,ut,lev,ez,erz,h.q.hL,t,y,mx,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·rcases step53 p (88) with s4h0|s4h0
       ·rcases splitGap53 h.q.hp (by decide) (0) with s5h0|s5h0
        ·linarith only[h.q.hc,h.q.hv.1,ut,lev,ez,erz,h.q.hL,t,y,mx,s0h0,s1h0,s2h0,s3h0,s4h0,s5h0]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,ut,lev,ez,erz,h.q.hL,t,y,mx,s0h0,s0h3,s1h0,s2h0,s5h0]
       ·linarith only[h.q.hc,h.q.hi,re,ut,lev,ez,erz,h.q.hL,t,y,mx,s0h0,s2h0,s4h0]
  ·have mx:=yy8 (by clear * - t lev;omega)
   rcases h.fix with s0h0|⟨s0h0,s0h1,s0h2⟩
   ·rcases h.noGPay with s1h0|⟨s1h0,s1h1⟩|s1h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hr,h.pay.pos,ut,lev,erz,az,h.q.hL,t,y,mx,s0h0,s1h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,ut,uv,lev,kz,h.q.hL,t,y,mx,s0h0,s1h0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.pay.pos,ut,ue,lev,ez,erz,az,h.q.hL,t,y,mx,s0h0,s1h0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,ur,lev,ez,erz,h.q.hL,t,y,mx,s0h2]
  ·have mx:=yy8 (by clear * - t lev;omega)
   linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,un,lev,ezr,erz,az,h.q.hL,t,y,mx]
  ·have mx:=yy10 t
   linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,uk,lev,ezr,kwz,h.q.hL,y,mx]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw alt par cost mix
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨co,rg,re2,lb⟩:=h.outside hg hw alt
  obtain ⟨cg,sx⟩:=cost
  change Far45 _ _ _ at cg
  obtain ⟨yy11,yy13⟩:=yf32_psi h.q.hH mix
  rcases cg with ⟨t,y⟩|⟨t,y⟩|⟨t,t1,y⟩|⟨t,t1,y⟩|⟨t,y⟩
  ·have mx:=yy11 t
   rcases alt with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,lev,hg,h.q.hL,re2,y,mx,s0h0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lev,hg,h.q.hL,re2,y,mx,s0h0]
  ·have mx:=yy13 (by clear * - t lev;omega)
   rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
   ·have yx:=sx g t
    rcases alt with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,h.q.hL,co,t,y,mx,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,av,lev,h.q.hL,re2,t,y,mx,g,s0h0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,lev,h.q.hL,co,rg,re2,t,y,mx,g]
  ·have mx:=yy13 (by clear * - t lev;omega)
   rcases alt with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hr,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,lev,hg,h.q.hL,co,re2,t,y,mx,s0h0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,lev,h.q.hL,co,re2,t,y,mx,s0h0]
  ·have mx:=yy13 (by clear * - t lev;omega)
   linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,lev,h.q.hL,co,rg,re2,t,y,mx]
  ·have mx:=yy13 (by clear * - t lev;omega)
   linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.pay.pole.1,h.pay.floor,um,av,ue,lev,h.q.hL,co,rg,re2,t,y,mx]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie kw hs hv hL hX cost mix
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v+e≤r:=by have:=h.q.hp;have:=h.q.hv;have:=h.q.he;by_cases qv:v=1<;>[have:=hv qv;skip]<;>omega
  obtain ⟨yy21,yy28⟩:=yn32_psi h.q.hH h.q.ha h.q.hr h.q.hi h.q.hv.1 hs mix
  obtain ⟨M,choice,mm1,mm2,top,many,one⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have sel:=one g
   simp only[Mode53.spec,gSpec45] at sel
   obtain ⟨bonus,wf⟩:=boost32_psi h.q.hH h.q.ha h.q.hr h.q.hi h.q.hv.1 hs mix g
   have mx:=yy21 g
   rcases sel with ⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,ll,xx,y⟩|⟨ll,xx,y⟩
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,uk,lev,hg,hs,mm1,wf,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,wf,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,uk,lev,hs,mm1,g,mx,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,rv,mm1,mx,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,uk,lev,hs,hL,mm1,g,mx,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,mx,t,y,s0h0]
   ·rcases bonus with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,kw,hL,g,mx,ll,y,s0h0]
    ·rcases step53 w (0) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hi,h.pay.pos,re,ut,ue,kw,rv,g,ll,y,s0h0,s1h0]
     ·rcases h.uCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4⟩
      ·rcases step53 i (0) with s3h0|s3h0
       ·rcases splitGap53 h.q.hp (by decide) (0) with s4h0|s4h0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,kw,g,ll,y,s0h0,s1h0,s2h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,kw,rv,g,ll,y,s0h0,s2h0,s4h0]
       ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,h.pay.pole.1,re,kw,hs,g,mx,ll,y,s0h0,s1h0,s2h0,s3h0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,uv,uk,ue,hs,g,mx,ll,y,s0h0,s2h0]
  ·have y:=many (by clear * - g lev;omega)
   simp only[Mode53.spec,gSpec45] at y
   have mx:=yy28 g
   rcases choice with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,kw,hL,g,y,mx,s0h0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,cm,lev,kw,rv,mm1,g,y,mx,s0h0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨many,two,three,simple,seven⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have one:=simple g
   simp only[Mode53.spec,Main,gSpec45] at one
   obtain ⟨yy30,yy33,yy35,yy36,yy46,yy76⟩:=ym32_psi h.q.hH (mainY g)
   rcases one with ⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y⟩|⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y,_⟩|⟨t,y⟩
   ·have mx:=yy30 (by clear * - t lev;omega)
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,high.eq,la,t,ll,y,mx]
   ·have mx:=yy30 (by clear * - t lev;omega)
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,lev,hg,high.eq,lm,la,h.q.hL,t,y,mx]
   ·have mx:=yy30 (by clear * - t lev;omega)
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,uv,av,lev,hg,high.eq,lm,la,t,ll,y,mx]
   ·have mx:=yy33 t
    rcases h.fix with s0h0|⟨s0h0,s0h1,s0h2⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.limit,ut,lev,hg,high.eq,la,h.q.hL,t,y,mx,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,av,lev,hg,high.eq,la,h.q.hL,t,y,mx,s0h0]
   ·have mx:=yy35 t
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,lev,hg,high.eq,lm,la,t,ll,y,mx]
   ·have mx:=yy36 t
    rcases h.fix with s0h0|⟨s0h0,s0h1,s0h2⟩
    ·rcases step53 w (41) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.pay.pos,ut,av,lev,hg,high.eq,la,h.q.hL,t,y,mx,s0h0,s1h0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,ut,lev,hg,high.eq,la,h.q.hL,t,y,mx,s0h0,s2h0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,ut,lev,hg,high.eq,la,h.q.hL,t,y,mx,s0h0,s1h0,s2h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,lev,hg,high.eq,high.w2,la,h.q.hL,t,y,mx,s0h0]
   ·have mx:=yy46 t
    rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
    ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2h0|s2h0
      ·rcases splitGap53 h.modT (by decide) (2) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,av,lev,high.w2,high.w5,lm,g,t,ll,y,mx,s0h1,s2h0,s3h0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.pay.pos,av,lev,hg,high.w2,lm,t,ll,y,mx,s2h0,s3h0]
      ·rcases splitGap53 h.modT (by decide) (2) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.pay.pos,av,lev,high.w5,lm,g,t,ll,y,mx,s0h1,s1h0,s2h0,s3h0]
       ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,h.pay.floor,av,lev,high.w5,lm,g,t,ll,y,mx,s0h1,s1h0,s2h0,s3h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,uk,lev,high.eq,g,ll,y,mx,s0h0,s1h0,s1h1,s1h4,s1h5]
    ·rcases step53 p (53) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,ut,lev,high.eq,high.w2,lm,g,t,ll,y,mx,s0h0,s0h2,s0h3,s1h0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.pay.pole.1,un,av,lev,high.eq,g,t,ll,y,mx,s0h2,s1h0,s2h0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,ut,lev,high.eq,high.w2,lm,g,t,ll,y,mx,s0h0,s0h2,s0h3,s2h0]
    ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,ut,lev,high.eq,lm,g,t,ll,y,mx,s0h0,s0h1,s0h3,s1h0,s2h0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,ut,lev,high.eq,high.w5,g,t,ll,y,mx,s0h0,s0h3,s1h0,s2h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,lev,high.eq,high.w2,high.w5,g,t,ll,y,mx,s0h3,s1h0,s1h1,s1h5]
    ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,ut,lev,ie,high.eq,lm,g,t,ll,y,mx,s0h0,s0h2,s0h3,s0h4]
    ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.pay.pole.1,un,uv,lev,high.eq,high.w5,g,t,ll,y,mx,s0h2,s0h3,s0h4]
   ·have mx:=yy76 t
    rcases seven g t with ⟨t7,y7⟩|t8
    ·change -8*H≤yT at y7
     rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.pay.floor,av,lev,high.eq,high.w2,high.w5,lm,h.q.hL,g,t,mx,y7,s0h1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pole.1,un,uv,lev,high.eq,high.w2,h.q.hL,g,t,mx,y7,s0h1,s0h3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.pay.pole.1,ut,av,lev,high.w2,high.w5,lm,h.q.hL,g,t,mx,y7,s0h3]
     ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,high.w5,lm,h.q.hL,g,t,mx,y7,s0h2,s0h4]
     ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,high.eq,high.w5,h.q.hL,g,t,mx,y7,s0h2,s0h4]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.pay.pole.1,h.pay.floor,uv,av,lev,high.eq,high.w2,lm,h.q.hL,g,y,mx,t8]
  ·have y:=many g
   simp only[Mode53.spec,gSpec45] at y
   have mx:=restY g
   simp only[TSpec62,psiSpec] at mx
   rcases splitGap53 h.q.hp (by decide) (20) with s0h0|s0h0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,un,av,cm,lev,high.eq,high.w2,la,h.q.hL,g,y,mx,s0h0]
   ·rcases many32 (h.bucket hg) h.q.hH g two three with ⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1,s1h2,s1h3⟩|⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩|⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,av,lev,high.eq,high.w5,la,h.q.hL,g,y,mx,s1h1,s1h2]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.pay.pos,h.pay.pole.1,ut,av,lev,high.eq,la,g,y,mx,s1h1,s1h2,s1h3]
    ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
     ·rcases h.mains60 high with ⟨s3h0,s3h1⟩|⟨s3h0,s3h1,s3h2,s3h3⟩|⟨s3h0,s3h1,s3h2,s3h3⟩|⟨s3h0,s3h1,s3h2,s3h3,s3h4⟩|⟨s3h0,s3h1,s3h2,s3h3,s3h4⟩
      ·rcases step53 k (45) with s4h0|s4h0
       ·rcases h.uCases with s5h0|⟨s5h0,s5h1,s5h2,s5h3,s5h4⟩
        ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,lev,high.eq,lm,h.q.hL,y,mx,s0h0,s1h0,s1h1,s1h2,s2h0,s3h1,s4h0,s5h0]
        ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,av,lev,high.eq,lm,h.q.hL,y,mx,s1h0,s1h1,s1h2,s2h0,s3h1,s4h0,s5h0]
       ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (11) with s5h0|s5h0
        ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,av,lev,high.eq,high.w2,h.q.hL,y,mx,s0h0,s1h0,s1h1,s2h0,s3h1,s4h0,s5h0]
        ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.pay.pos,um,lev,high.eq,high.w5,la,h.q.hL,y,mx,s1h0,s1h1,s2h0,s3h0,s5h0]
      ·rcases step53 e (0) with s4h0|s4h0
       ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,ut,lev,high.eq,high.w2,h.q.hL,y,mx,s1h0,s1h1,s1h2,s3h0,s3h1,s3h3,s4h0]
       ·rcases step53 p (34) with s5h0|s5h0
        ·rcases step53 i (0) with s6h0|s6h0
         ·linarith only[ut,lev,high.eq,h.q.hL,y,mx,s0h0,s1h0,s1h1,s1h2,s2h0,s3h0,s3h2,s3h3,s4h0,s5h0,s6h0]
         ·linarith only[h.q.he.2,h.pay.pos,ut,lev,high.eq,lm,h.q.hL,y,mx,s0h0,s1h0,s1h1,s1h2,s2h0,s3h0,s3h1,s6h0]
        ·linarith only[h.q.hi,ut,lev,high.eq,high.w2,h.q.hL,y,mx,s0h0,s1h0,s1h1,s1h2,s2h0,s3h0,s3h2,s4h0,s5h0]
      ·rcases step53 k (45) with s4h0|s4h0
       ·linarith only[h.q.he.2,ut,lev,high.eq,lm,h.q.hL,y,mx,s0h0,s1h0,s1h1,s1h2,s2h0,s3h0,s3h1,s3h3,s4h0]
       ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (11) with s5h0|s5h0
        ·rcases step53 p (34) with s6h0|s6h0
         ·rcases splitGap53 h.q.hp (by decide) (21) with s7h0|s7h0
          ·linarith only[h.q.he.2,h.q.hi,ut,lev,high.eq,h.q.hL,g,y,mx,s1h1,s2h0,s3h0,s3h3,s4h0,s5h0,s6h0,s7h0]
          ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,ut,lev,high.eq,lm,h.q.hL,y,mx,s1h0,s1h1,s1h2,s2h0,s3h0,s7h0]
         ·linarith only[h.q.he.2,h.q.hi,h.q.ha,ut,lev,high.eq,lm,h.q.hL,g,y,mx,s1h1,s2h0,s3h0,s4h0,s5h0,s6h0]
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,ut,lev,high.eq,high.w2,lm,la,h.q.hL,y,mx,s1h0,s1h1,s3h0,s5h0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.pay.pos,ut,lev,high.eq,high.w2,lm,h.q.hL,y,mx,s1h0,s1h1,s1h2,s3h0,s3h2,s3h3]
      ·linarith only[h.q.ha,h.pay.pos,ut,lev,high.eq,lm,h.q.hL,y,mx,s0h0,s1h0,s1h1,s1h2,s2h0,s3h0,s3h2,s3h3]
     ·rcases splitGap53 h.q.hp (by decide) (21) with s3h0|s3h0
      ·linarith only[h.q.he.2,h.q.hv.2,h.q.hK,h.pay.pos,h.pay.pole.1,lev,high.eq,high.w5,h.q.hL,g,y,mx,s1h1,s2h0,s2h1,s2h5,s3h0]
      ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,lev,ie,high.eq,h.q.hL,y,mx,s1h0,s1h1,s1h2,s2h1,s3h0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,av,cm,lev,high.eq,lm,la,h.q.hL,y,mx,s1h0,s1h2]
    ·rcases splitGap53 h.q.hp (by decide) (31) with s2h0|s2h0
     ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,av,cm,lev,high.eq,high.w2,high.w5,y,mx,s1h0,s1h2,s1h3,s2h0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,cm,lev,high.eq,high.w2,high.w5,y,mx,s1h0,s1h2,s1h3,s2h0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,un,uv,cm,lev,high.eq,lm,la,h.q.hL,y,mx,s1h0,s1h2]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,av,lev,high.eq,high.w2,h.q.hL,y,mx,s1h0,s1h1]

theorem rG32Mix62Aux:MixRules62 .aux 32 ⟨5499148,5499148,-3666064,1527468,2434020,-3961485,-496353,0,259265,0,100000,450000,-1780109,216972,124160,92684,51443⟩ 36162:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨yy0,yy1,yy8,yy10⟩:=yz32_aux h.q.hH h.cz mix
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·have mx:=yy0 t
   linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ezr,erz,t,l,x,y,mx]
  ·have mx:=yy1 t
   rcases h.zeros60 with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.floor,h.limit,un,lev,ezr,erz,az,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h1]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,h.pay.floor,h.limit,re,ut,lev,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pos,h.limit,ut,lev,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s0h3]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hr,h.pay.pole.1,h.limit,ut,ue,rb,lev,ezr,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pos,ut,ue,lev,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s0h2,s0h3]
   ·rcases h.noGPay with s1h0|⟨s1h0,s1h1⟩|s1h0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.pay.pos,h.limit,ut,lev,ez,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s0h3,s1h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pos,ut,lev,kz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s1h0]
    ·rcases step53 e (0) with s2h0|s2h0
     ·rcases h.vCases with s3h0|⟨s3h0,s3h1,s3h2,s3h3,s3h4,s3h5⟩
      ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.limit,ut,lev,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.pay.pole.1,un,uv,lev,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h3,s1h0,s2h0,s3h1,s3h2]
     ·rcases step53 a (2) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,re,ut,lev,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with s4h0|s4h0
       ·rcases step53 p (88) with s5h0|s5h0
        ·linarith only[h.q.hc,h.q.hv.1,ut,lev,ez,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s1h0,s2h0,s3h0,s4h0,s5h0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,re,ut,lev,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s1h0,s2h0,s3h0,s5h0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,ut,lev,ez,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s0h3,s1h0,s2h0,s4h0]
   ·rcases h.noGPay with s1h0|⟨s1h0,s1h1⟩|s1h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hr,h.pay.pos,h.limit,ut,lev,ez,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s0h3,s1h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pos,ut,lev,kz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s1h0]
    ·rcases step53 e (0) with s2h0|s2h0
     ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.pay.pos,h.limit,ut,lev,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s0h3,s1h0,s2h0]
     ·rcases step53 a (2) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hv.1,re,ut,lev,ez,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with s4h0|s4h0
       ·rcases step53 p (88) with s5h0|s5h0
        ·linarith only[h.q.hc,h.q.hv.1,ut,lev,ez,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s1h0,s2h0,s3h0,s4h0,s5h0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,re,ut,lev,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s1h0,s2h0,s3h0,s5h0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,ut,lev,ez,erz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s0h3,s1h0,s2h0,s4h0]
  ·have mx:=yy8 (by clear * - t lev;omega)
   linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hr,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,lev,ezr,erz,az,h.cz,h.q.hL,h.q.hX,t,y,mx]
  ·have mx:=yy8 (by clear * - t lev;omega)
   linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,lev,ez,ezr,az,h.cz,h.q.hL,h.q.hX,t,y,mx]
  ·have mx:=yy10 t
   rcases splitGap53 h.q.hp (by decide) (3) with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hK,h.pay.pos,h.pay.pole.1,uk,lev,ez,kwz,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s1h0|s1h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,kwz,h.cz,h.q.hL,h.q.hX,y,mx,s1h0]
    ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
     ·rcases step53 k (0) with s3h0|s3h0
      ·rcases step53 e (0) with s4h0|s4h0
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,uk,lev,kwz,h.cz,h.q.hL,h.q.hX,y,mx,s0h0,s2h0,s4h0]
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,uk,lev,ez,h.cz,h.q.hL,h.q.hX,y,mx,s0h0,s1h0,s3h0,s4h0]
      ·rcases h.fix with s4h0|⟨s4h0,s4h1,s4h2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,lev,kwz,h.cz,h.q.hL,h.q.hX,y,mx,s0h0,s1h0,s2h0,s3h0,s4h0]
       ·rcases splitGap53 h.modT (by decide) (0) with s5h0|s5h0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,um,av,lev,h.cz,h.q.hL,h.q.hX,t,y,mx,s0h0,s2h0,s3h0,s4h2,s5h0]
        ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,um,lev,ez,h.cz,h.q.hL,h.q.hX,y,mx,s0h0,s1h0,s2h0,s3h0,s5h0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.pay.pos,h.pay.pole.1,lev,ez,kz,kwz,h.cz,h.q.hL,h.q.hX,t,y,mx,s2h0,s2h5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw alt par cost mix
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨co,rg,re2,lb⟩:=h.outside hg hw alt
  obtain ⟨cg,sx⟩:=cost
  change Far45 _ _ _ at cg
  obtain ⟨yy11,yy13⟩:=yf32_aux h.q.hH mix
  rcases cg with ⟨t,y⟩|⟨t,y⟩|⟨t,t1,y⟩|⟨t,t1,y⟩|⟨t,y⟩
  ·have mx:=yy11 t
   rcases alt with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,h.pay.floor,un,uv,uk,lev,hg,h.cz,h.q.hL,h.q.hX,re2,y,mx,s0h0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lev,hg,h.cz,h.q.hL,h.q.hX,re2,t,y,mx,s0h0]
  ·have mx:=yy13 (by clear * - t lev;omega)
   rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
   ·have yx:=sx g t
    rcases alt with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,uv,ur,lev,hg,h.cz,h.q.hL,co,t,y,mx,yx,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lev,hg,h.cz,h.q.hL,re2,t,y,mx,yx,s0h0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,uv,lev,h.cz,h.q.hL,h.q.hX,co,rg,re2,t,y,mx,g]
  ·have mx:=yy13 (by clear * - t lev;omega)
   rcases par with s0h0|⟨s0h0,s0h1⟩|s0h0
   ·linarith only[h.q.hc,h.q.he.2,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,um,uv,av,lev,h.cz,h.q.hL,h.q.hX,co,rg,re2,t,y,mx,s0h0]
   ·rcases alt with s1h0|s1h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,un,uv,uk,lev,h.cz,h.q.hX,co,re2,t,y,mx,s0h1,s1h0]
    ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
     ·rcases step53 w (32) with s3h0|s3h0
      ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.pay.pos,ut,av,cm,lev,h.cz,h.q.hX,co,re2,t,y,mx,s0h1,s1h0,s2h0,s3h0]
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,ut,av,cm,lev,h.cz,h.q.hX,co,rg,re2,t,y,mx,s0h1,s1h0,s3h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,lev,h.cz,h.q.hX,re2,t,y,mx,s0h1,s1h0,s2h0,s2h1,s2h5]
   ·linarith only[h.q.hc,h.q.he.2,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,um,uv,av,lev,h.cz,h.q.hL,h.q.hX,co,rg,re2,y,mx,s0h0]
  ·have mx:=yy13 (by clear * - t lev;omega)
   linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,ur,lev,h.cz,h.q.hL,h.q.hX,co,rg,re2,t,y,mx]
  ·have mx:=yy13 (by clear * - t lev;omega)
   linarith only[h.q.hc,h.q.he.2,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,um,uv,av,lev,h.cz,h.q.hL,h.q.hX,co,rg,re2,t,y,mx]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie kw hs hv hL hX cost mix
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v+e≤r:=by have:=h.q.hp;have:=h.q.hv;have:=h.q.he;by_cases qv:v=1<;>[have:=hv qv;skip]<;>omega
  obtain ⟨yy21,yy28⟩:=yn32_aux h.q.hH h.q.ha h.q.hr h.q.hi h.q.hv.1 hs mix
  obtain ⟨M,choice,mm1,mm2,top,many,one⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have sel:=one g
   simp only[Mode53.spec,gSpec45] at sel
   obtain ⟨bonus,wf⟩:=boost32_aux h.q.hH h.q.ha h.q.hr h.q.hi h.q.hv.1 hs mix g
   have mx:=yy21 g
   rcases sel with ⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,ll,xx,y⟩|⟨ll,xx,y⟩
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,uk,lev,hg,h.cz,hs,mm1,mm2,wf,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,h.cz,kw,mm1,mm2,wf,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,uk,lev,hg,h.cz,hs,mm1,mm2,wf,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,ue,lev,hg,h.cz,kw,mm1,mm2,mx,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,uk,lev,h.cz,hs,mm1,mm2,g,mx,xx,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,h.cz,kw,mm1,mx,t,xx,y,s0h0]
   ·rcases bonus with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,h.cz,kw,hL,g,mx,ll,xx,y,s0h0]
    ·rcases step53 w (0) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,re,ue,h.cz,kw,rv,g,mx,ll,xx,y,s0h0,s1h0]
     ·rcases h.uCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4⟩
      ·rcases step53 i (0) with s3h0|s3h0
       ·rcases splitGap53 h.q.hp (by decide) (0) with s4h0|s4h0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.cz,kw,g,mx,ll,xx,y,s1h0,s2h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.cz,kw,g,mx,ll,xx,y,s1h0,s2h0,s4h0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,h.cz,kw,rv,g,mx,ll,xx,y,s1h0,s2h0,s3h0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,uv,uk,ue,h.cz,kw,g,mx,ll,xx,y,s0h0,s2h0]
  ·have y:=many (by clear * - g lev;omega)
   simp only[Mode53.spec,gSpec45] at y
   have mx:=yy28 g
   rcases choice with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,h.cz,kw,hL,hX,mm1,g,y,mx,s0h0]
   ·rcases nearDiv53 top with s1h0|⟨s1h0,s1h1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,cm,lev,h.cz,kw,mm1,mm2,g,y,mx,s0h0,s1h0]
    ·rcases h.bucket hg with s2h0|⟨s2h0,s2h1⟩|⟨s2h0,s2h1⟩|⟨s2h0,s2h1⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,h.pay.pole.1,un,uv,uk,lev,h.cz,kw,hL,hX,g,y,mx,s1h1,s2h0]
     ·rcases step53 w (0) with s3h0|s3h0
      ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,ut,ue,lev,h.cz,kw,rv,mm2,g,y,mx,s0h0,s1h0,s1h1,s2h1,s3h0]
      ·rcases h.uCases with s4h0|⟨s4h0,s4h1,s4h2,s4h3,s4h4⟩
       ·rcases step53 i (0) with s5h0|s5h0
        ·rcases splitGap53 h.q.hp (by decide) (0) with s6h0|s6h0
         ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,lev,h.cz,kw,mm2,g,y,mx,s0h0,s1h0,s2h1,s3h0,s4h0,s5h0,s6h0]
         ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,lev,h.cz,kw,mm1,mm2,g,y,mx,s0h0,s1h0,s2h1,s3h0,s4h0,s6h0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,re,lev,h.cz,mm2,g,y,mx,s0h0,s1h0,s2h1,s3h0,s4h0,s5h0]
       ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,ut,uv,uk,ue,lev,h.cz,kw,mm2,g,y,mx,s0h0,s1h0,s1h1,s2h1,s4h0]
     ·rcases step53 w (0) with s3h0|s3h0
      ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,ut,ue,cm,lev,h.cz,kw,rv,mm2,y,mx,s0h0,s1h0,s1h1,s2h0,s3h0]
      ·rcases h.uCases with s4h0|⟨s4h0,s4h1,s4h2,s4h3,s4h4⟩
       ·rcases step53 i (0) with s5h0|s5h0
        ·rcases splitGap53 h.q.hp (by decide) (0) with s6h0|s6h0
         ·linarith only[h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,cm,lev,h.cz,kw,rv,mm2,y,mx,s0h0,s1h0,s2h0,s3h0,s4h0,s5h0,s6h0]
         ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,cm,lev,h.cz,kw,mm1,mm2,y,mx,s0h0,s1h0,s2h0,s3h0,s4h0,s6h0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.q.hs,h.pay.pos,h.pay.pole.1,cm,lev,h.cz,rv,mm1,mm2,y,mx,s0h0,s1h0,s2h0,s3h0,s4h0,s5h0]
       ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,ut,uv,uk,ue,cm,lev,h.cz,kw,mm2,y,mx,s0h0,s1h0,s1h1,s2h0,s4h0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,cm,lev,h.cz,kw,mm1,mm2,y,mx,s0h0,s1h0,s2h0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨many,two,three,simple,seven⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have one:=simple g
   simp only[Mode53.spec,Main,gSpec45] at one
   obtain ⟨yy30,yy33,yy35,yy36,yy46,yy76⟩:=ym32_aux h.q.hH (mainY g)
   rcases one with ⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y⟩|⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y,_⟩|⟨t,y⟩
   ·have mx:=yy30 (by clear * - t lev;omega)
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.pay.pos,h.pay.pole.1,uv,av,lev,hg,high.eq,la,h.cz,t,ll,xx,y,mx]
   ·have mx:=yy30 (by clear * - t lev;omega)
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,lev,hg,high.eq,lm,la,h.cz,h.q.hL,t,xx,y,mx]
   ·have mx:=yy30 (by clear * - t lev;omega)
    rcases splitGap53 h.q.hp (by decide) (15) with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,av,lev,hg,high.eq,la,h.cz,h.q.hX,t,ll,y,mx,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,lev,hg,hw,high.eq,la,h.cz,h.q.hX,t,ll,y,mx,s0h0]
   ·have mx:=yy33 t
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,lev,hg,high.eq,lm,la,h.cz,h.q.hL,h.q.hX,t,y,mx]
   ·have mx:=yy35 t
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,lev,hg,high.eq,lm,la,h.cz,t,ll,xx,y,mx]
   ·have mx:=yy36 t
    rcases splitGap53 h.q.hp (by decide) (10) with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lev,hg,high.eq,la,h.cz,h.q.hL,t,xx,y,mx,s0h0]
    ·rcases h.fix with s1h0|⟨s1h0,s1h1,s1h2⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,ut,lev,hg,high.eq,la,h.cz,h.q.hL,t,xx,y,mx,s0h0,s1h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,av,lev,high.eq,h.cz,h.q.hL,g,t,xx,y,mx,s0h0,s1h0]
   ·have mx:=yy46 t
    rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
    ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
     ·rcases step53 w (42) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.pay.pos,h.pay.floor,av,lev,hg,high.w5,lm,h.cz,h.q.hX,t,ll,y,mx,s0h1,s1h0,s2h0]
      ·rcases splitGap53 h.modT (by decide) (2) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.pay.pos,av,lev,high.eq,high.w5,lm,h.cz,h.q.hX,g,t,ll,y,mx,s0h1,s1h0,s3h0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with s4h0|s4h0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.pay.pos,av,lev,hg,high.w2,lm,h.cz,h.q.hX,t,ll,y,mx,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,h.pay.floor,av,lev,high.w5,lm,h.cz,h.q.hX,g,t,ll,y,mx,s0h1,s1h0,s3h0,s4h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,uk,lev,high.eq,h.cz,h.q.hX,g,ll,y,mx,s0h0,s1h0,s1h1,s1h4,s1h5]
    ·rcases step53 p (53) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,ut,lev,high.eq,high.w2,lm,h.cz,h.q.hX,g,t,ll,y,mx,s0h0,s0h1,s0h3,s1h0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,ut,lev,hg,high.eq,high.w2,lm,h.cz,h.q.hX,t,ll,y,mx,s0h0,s1h0,s2h0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,ut,lev,high.eq,high.w2,lm,h.cz,h.q.hX,g,t,ll,y,mx,s0h0,s0h3,s1h0,s2h0]
    ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
     ·rcases step53 i (0) with s2h0|s2h0
      ·rcases step53 p (49) with s3h0|s3h0
       ·rcases splitGap53 h.q.hp (by decide) (11) with s4h0|s4h0
        ·linarith only[h.q.hc,h.q.he.2,ut,lev,high.eq,lm,h.cz,h.q.hX,g,t,ll,y,mx,s0h0,s0h3,s1h0,s2h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.he.2,h.pay.floor,ut,lev,high.eq,high.w5,lm,h.cz,h.q.hX,g,t,ll,y,mx,s0h0,s1h0,s2h0,s4h0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with s4h0|s4h0
        ·linarith only[h.q.hc,h.q.he.2,ut,lev,high.eq,lm,h.cz,h.q.hX,g,t,ll,y,mx,s0h0,s0h3,s1h0,s2h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,ut,lev,high.eq,lm,h.cz,h.q.hX,g,t,ll,y,mx,s0h0,s1h0,s3h0,s4h0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hK,h.pay.pos,ut,lev,hg,high.eq,h.cz,h.q.hX,t,ll,y,mx,s0h0,s0h1,s1h0,s2h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,lev,high.eq,high.w2,high.w5,h.cz,h.q.hX,g,t,ll,y,mx,s0h3,s1h0,s1h1,s1h5]
    ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,ut,lev,ie,high.eq,lm,h.cz,h.q.hX,g,t,ll,y,mx,s0h0,s0h2,s0h3,s0h4]
    ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,ut,uv,lev,high.eq,high.w5,h.cz,h.q.hX,g,t,ll,y,mx,s0h0,s0h2,s0h3,s0h4]
   ·have mx:=yy76 t
    rcases seven g t with ⟨t7,y7⟩|t8
    ·change -8*H≤yT at y7
     rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.pole.1,uv,lev,high.w2,high.w5,h.cz,h.q.hL,h.q.hX,g,t,mx,y7,s0h1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.floor,ut,lev,high.w2,high.w5,h.cz,h.q.hL,h.q.hX,g,t,mx,y7,s0h0,s0h3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,high.w5,lm,h.cz,h.q.hL,h.q.hX,g,t,mx,y7,s0h3]
     ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,high.w5,lm,h.cz,h.q.hL,h.q.hX,g,t,mx,y7,s0h2,s0h4]
     ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,high.w5,lm,h.cz,h.q.hL,h.q.hX,g,t,mx,y7,s0h2,s0h4]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,lev,high.eq,high.w2,lm,h.cz,h.q.hL,h.q.hX,g,y,mx,t8]
  ·have y:=many g
   simp only[Mode53.spec,gSpec45] at y
   have mx:=restY g
   simp only[TSpec62,auxSpec] at mx
   rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (10) with s0h0|s0h0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,cm,lev,high.eq,high.w5,la,h.cz,h.q.hL,h.q.hX,g,y,mx,s0h0]
   ·rcases splitGap53 h.q.hp (by decide) (21) with s1h0|s1h0
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,av,cm,lev,high.eq,high.w2,lm,la,h.cz,h.q.hL,h.q.hX,y,mx,s0h0,s1h0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,cm,lev,high.eq,high.w2,high.w5,lm,la,h.cz,h.q.hL,h.q.hX,y,mx,s1h0]

theorem rG32Mix62Skip:MixRules62 .skip 32 ⟨5794492,5794492,-4400491,1144635,3253456,-4398091,-1339780,36,270947,97,100000,587267,-1193686,0,0,50635,115754⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,re,ut,ue,yn,erz,t,x,y]
  ·rcases h.zeros60 with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.limit,un,ay,lev,ezr,erz,az,h.q.hX,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,h.pay.floor,h.limit,re,ut,ay,lev,ez,erz,h.q.hX,t,y,s0h0,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pos,h.limit,ut,ay,lev,erz,h.q.hX,t,y,s0h0,s0h3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.pay.pole.1,h.limit,ut,ue,ay,lev,ez,erz,az,h.q.hX,t,y,s0h3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,ut,ue,yn,lev,erz,h.q.hX,t,y,s0h0,s0h2,s0h3]
   ·rcases h.noGPay with s1h0|⟨s1h0,s1h1⟩|s1h0
    ·linarith only[h.q.hc,h.q.hv.1,h.pay.pole.1,h.limit,ut,ue,yn,lev,ez,ezr,erz,h.q.hX,t,y,s0h3,s1h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pos,ut,ay,lev,erz,kz,h.q.hX,y,s0h0,s0h3,s1h0]
    ·rcases step53 e (0) with s2h0|s2h0
     ·rcases h.vCases with s3h0|⟨s3h0,s3h1,s3h2,s3h3,s3h4,s3h5⟩
      ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.limit,ut,ay,lev,erz,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.pay.pole.1,un,uv,yn,lev,h.q.hX,t,y,s0h3,s1h0,s2h0,s3h1,s3h2]
     ·rcases step53 a (2) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,re,ut,ay,lev,erz,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with s4h0|s4h0
       ·rcases step53 p (88) with s5h0|s5h0
        ·linarith only[h.q.hc,h.q.hv.1,ut,ay,lev,ez,erz,h.q.hX,t,y,s0h0,s1h0,s2h0,s3h0,s4h0,s5h0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,re,ut,ay,lev,erz,h.q.hX,t,y,s0h0,s3h0,s5h0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,ut,yn,lev,ez,erz,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s4h0]
   ·rcases h.noGPay with s1h0|⟨s1h0,s1h1⟩|s1h0
    ·linarith only[h.q.hc,h.pay.pos,h.pay.pole.1,h.limit,ut,ue,yn,lev,ez,ezr,erz,h.q.hX,t,y,s0h3,s1h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pos,ut,ay,lev,kz,h.q.hX,t,y,s0h0,s0h3,s1h0]
    ·rcases step53 e (0) with s2h0|s2h0
     ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.pay.pos,h.limit,ut,ay,lev,erz,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0]
     ·rcases step53 a (2) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hv.1,re,ut,ay,lev,ez,erz,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with s4h0|s4h0
       ·rcases step53 p (88) with s5h0|s5h0
        ·linarith only[h.q.hc,h.q.hv.1,ut,ay,lev,ez,erz,h.q.hX,t,y,s0h0,s1h0,s2h0,s3h0,s4h0,s5h0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,re,ut,ay,lev,erz,h.q.hX,t,y,s0h0,s3h0,s5h0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,ut,yn,lev,ez,erz,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s4h0]
  ·rcases h.noGPay with s0h0|⟨s0h0,s0h1⟩|s0h0
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,h.limit,un,ay,lev,ezr,erz,az,h.q.hX,t,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,h.pay.pole.1,h.limit,un,yn,lev,ez,ezr,erz,az,h.q.hX,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,ut,av,ur,yn,lev,erz,h.q.hX,t,y,s0h0]
  ·rcases h.fix with s0h0|⟨s0h0,s0h1,s0h2⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,h.limit,ut,ay,rb,lev,ez,erz,az,h.q.hX,t,y,s0h0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,ur,yn,lev,ez,erz,h.q.hX,t,y,s0h2]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,uk,ay,lev,ez,ezr,kwz,h.q.hX,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw alt par cost mix
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨co,rg,re2,lb⟩:=h.outside hg hw alt
  obtain ⟨cg,sx⟩:=cost
  change Far45 _ _ _ at cg
  rcases cg with ⟨t,y⟩|⟨t,y⟩|⟨t,t1,y⟩|⟨t,t1,y⟩|⟨t,y⟩
  ·rcases alt with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,h.pay.floor,un,uv,uk,yn,lev,hg,h.q.hX,re2,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,um,uk,yn,lev,hg,h.q.hX,re2,y,s0h0]
  ·rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
   ·have yx:=sx g t
    rcases alt with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,un,uv,yn,lev,hg,co,t,y,yx,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,uv,av,yn,lev,re2,t,y,g,yx,s0h0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,yn,lev,h.q.hX,co,rg,re2,t,y,g]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.pay.pos,ut,uv,av,ue,ay,lev,h.q.hX,co,rg,re2,t,y]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,yn,lev,h.q.hX,co,rg,re2,t,y]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,um,av,ay,lev,h.q.hX,hw,co,rg,re2,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie kw hs hv hL hX cost mix
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v+e≤r:=by have:=h.q.hp;have:=h.q.hv;have:=h.q.he;by_cases qv:v=1<;>[have:=hv qv;skip]<;>omega
  obtain ⟨M,choice,mm1,mm2,top,many,one⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have sel:=one g
   simp only[Mode53.spec,gSpec45] at sel
   rcases sel with ⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,ll,xx,y⟩|⟨ll,xx,y⟩
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ue,yn,lev,hg,kw,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,yn,lev,hg,kw,mm2,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,av,yn,lev,hg,kw,hs,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,yn,lev,hg,kw,mm2,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,ue,yn,lev,hg,kw,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,yn,lev,hg,kw,t,xx,y,s0h0]
   ·rcases step53 w (0) with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,um,ut,av,ur,ue,ay,lev,kw,rv,g,xx,y,s0h0]
    ·rcases h.uCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩
     ·rcases step53 i (0) with s2h0|s2h0
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,lev,kw,g,xx,y,s0h0,s1h0,s2h0,s3h0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,lev,kw,g,xx,y,s0h0,s1h0,s3h0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,re,yn,lev,kw,hs,g,xx,y,s0h0,s1h0,s2h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hs,h.pay.pos,ut,uv,av,uk,ue,ay,lev,kw,g,xx,y,s1h0]
  ·have y:=many (by clear * - g lev;omega)
   simp only[Mode53.spec,gSpec45] at y
   rcases choice with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,lev,kw,hX,g,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,re,un,uv,yn,lev,kw,hX,mm2,g,y,s0h0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨many,two,three,simple,seven⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have one:=simple g
   simp only[Mode53.spec,Main,gSpec45] at one
   rcases one with ⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y⟩|⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y,_⟩|⟨t,y⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.pay.pos,h.pay.pole.1,un,uv,yn,lev,hg,high.eq,la,t,xx,y]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,yn,lev,hg,high.eq,lm,la,t,xx,y]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,av,yn,lev,hg,high.eq,la,h.q.hX,t,y]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,yn,ay,lev,hg,high.eq,la,h.q.hX,t,y]
   ·rcases splitGap53 h.q.hp (by decide) (12) with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,yn,lev,hg,high.eq,la,t,xx,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,ut,ay,lev,hg,high.eq,la,t,xx,y,s0h0]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,lev,hg,high.eq,la,t,xx,y,s0h0]
    ·rcases h.fix with s1h0|⟨s1h0,s1h1,s1h2⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,ut,yn,lev,hg,high.eq,la,t,xx,y,s0h0,s1h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,um,av,ay,lev,high.eq,g,t,xx,y,s0h0,s1h0,s1h1]
   ·exact (ym32_skip h.q.hH (mainY g) t).elim
   ·rcases seven g t with ⟨t7,y7⟩|t8
    ·change -8*H≤yT at y7
     rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
     ·rcases splitGap53 h.modT (by decide) (6) with s1h0|s1h0
      ·rcases splitGap53 h.q.hp (by decide) (10) with s2h0|s2h0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,av,ay,lev,high.w2,high.w5,lm,h.q.hX,g,t,y7,s0h1,s1h0,s2h0]
       ·rcases h.vCases with s3h0|⟨s3h0,s3h1,s3h2,s3h3,s3h4,s3h5⟩
        ·linarith only[h.q.hc,h.q.hv.2,h.pay.floor,um,av,ay,lev,ie,high.eq,high.w5,h.q.hX,g,t,y7,s0h1,s2h0,s3h0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,uk,yn,lev,high.eq,h.q.hX,g,y7,s0h0,s3h0,s3h1,s3h4,s3h5]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.pay.floor,av,yn,lev,high.eq,high.w2,lm,h.q.hX,g,t,y7,s1h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,ut,yn,lev,high.eq,high.w2,h.q.hX,g,t,y7,s0h0,s0h1,s0h2,s0h3]
     ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.pay.pos,ut,yn,lev,high.eq,lm,h.q.hX,g,t,y7,s0h0,s0h1,s0h3,s1h0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,yn,lev,high.eq,high.w2,high.w5,h.q.hX,g,t,y7,s0h3,s1h0,s1h1,s1h5]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pos,ut,yn,lev,high.eq,lm,h.q.hX,g,t,y7,s0h0,s0h2,s0h4]
     ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.pay.pole.1,ut,uv,yn,lev,high.eq,high.w5,h.q.hX,g,t,y7,s0h2,s0h3,s0h4]
    ·rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.floor,un,uv,yn,lev,high.eq,lm,h.q.hX,g,y,t8,s0h1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,yn,lev,high.eq,lm,h.q.hX,g,y,t8,s0h3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.pay.pos,ut,yn,lev,high.eq,lm,h.q.hX,g,y,t8,s0h0,s0h3]
     ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,ut,uv,yn,lev,high.eq,lm,h.q.hX,g,y,t8,s0h2,s0h4]
     ·linarith only[h.q.hc,h.q.ha,h.pay.pos,ut,uv,yn,lev,ie,high.eq,lm,h.q.hX,g,y,t8,s0h0,s0h2,s0h3]
  ·have y:=many g
   simp only[Mode53.spec,gSpec45] at y
   rcases h.bucket hg with s0h0|⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,yn,lev,high.eq,h.q.hX,g,y,s0h0]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (10) with s1h0|s1h0
    ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,av,yn,lev,high.eq,high.w5,la,h.q.hX,g,y,s0h1,s1h0]
    ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
     ·rcases step53 w (85) with s3h0|s3h0
      ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,av,yn,lev,high.eq,high.w5,h.q.hX,g,y,s0h1,s1h0,s2h0,s3h0]
      ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,ut,av,yn,lev,high.eq,high.w5,h.q.hX,y,s0h0,s0h1,s1h0,s2h0,s3h0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,lev,high.eq,high.w2,h.q.hX,y,s0h0,s0h1,s1h0,s2h0,s2h1,s2h5]
   ·rcases splitGap53 h.q.hp (by decide) (31) with s1h0|s1h0
    ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,un,av,yn,cm,lev,high.eq,lm,la,h.q.hX,y,s0h0,s1h0]
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (16) with s2h0|s2h0
     ·rcases many32 (h.bucket hg) h.q.hH g two three with ⟨s3h0,s3h1,s3h2⟩|⟨s3h0,s3h1,s3h2,s3h3⟩|⟨s3h0,s3h1,s3h2⟩|⟨s3h0,s3h1,s3h2⟩|⟨s3h0,s3h1,s3h2,s3h3,s3h4⟩|⟨s3h0,s3h1,s3h2⟩|⟨s3h0,s3h1⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,yn,lev,high.eq,h.q.hX,y,s0h0,s3h0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,uk,yn,lev,high.eq,h.q.hX,y,s0h0,s3h0,s3h2]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,yn,lev,high.eq,h.q.hX,y,s0h0,s3h0]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,ut,uv,av,ay,cm,lev,high.eq,lm,la,h.q.hX,y,s0h0,s3h2]
      ·rcases h.vCases with s4h0|⟨s4h0,s4h1,s4h2,s4h3,s4h4,s4h5⟩
       ·rcases step53 w (128) with s5h0|s5h0
        ·rcases h.fix with s6h0|⟨s6h0,s6h1,s6h2⟩
         ·linarith only[h.q.he.1,h.q.hi,h.pay.pos,ut,yn,cm,lev,high.w5,y,s0h0,s1h0,s3h2,s3h4,s4h0,s5h0,s6h0]
         ·linarith only[h.q.he.2,h.q.hi,h.b0,h.pay.pos,av,yn,cm,lev,lm,la,y,s0h0,s1h0,s3h2,s3h4,s4h0,s5h0,s6h0]
        ·rcases h.uCases with s6h0|⟨s6h0,s6h1,s6h2,s6h3,s6h4⟩
         ·rcases step53 i (0) with s7h0|s7h0
          ·rcases splitGap53 h.q.hp (by decide) (32) with s8h0|s8h0
           ·linarith only[h.q.he.2,h.pay.pos,h.pay.pole.1,ay,cm,lev,high.eq,high.w5,y,s0h0,s3h2,s3h4,s4h0,s5h0,s6h0,s7h0,s8h0]
           ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,yn,cm,lev,high.eq,high.w5,y,s0h0,s3h2,s3h4,s4h0,s6h0,s8h0]
          ·linarith only[h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,cm,lev,high.eq,y,s0h0,s1h0,s2h0,s3h4,s4h0,s6h0,s7h0]
         ·rcases splitGap53 h.q.hp (by decide) (32) with s7h0|s7h0
          ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,ut,av,ay,cm,lev,high.eq,high.w5,y,s0h0,s3h2,s3h4,s4h0,s6h0,s7h0]
          ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,ay,cm,lev,lm,y,s0h0,s2h0,s3h4,s6h0,s7h0]
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,yn,cm,lev,high.eq,high.w2,la,y,s0h0,s3h2,s3h4,s4h0,s4h1,s4h5]
      ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,yn,cm,lev,high.eq,lm,h.q.hX,y,s0h0,s2h0,s3h2]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,yn,lev,high.eq,h.q.hX,y,s0h0,s3h0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,av,yn,cm,lev,high.eq,lm,h.q.hX,y,s0h0,s2h0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,um,yn,cm,lev,high.eq,high.w2,h.q.hX,y,s0h0,s0h1]

theorem rG32y62p6:Rules53 .g 32 ⟨5643263,5643263,-5622896,1441668,3363116,-3371433,-1101595,0,339421,8176175,100000,575000,-1851189,0,216450,13712,104917⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.pay.pos,h.pay.pole.1,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.floor,h.limit,un,lev,ezr,erz,az,h.q.hL,h.q.hX,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.hr,h.pay.pos,h.pay.floor,h.limit,ut,ue,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pos,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.q.hr,h.pay.pole.1,h.limit,ut,lev,ez,ezr,erz,h.q.hL,h.q.hX,t,y,s0h3]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.pay.pos,ut,lev,erz,az,h.q.hL,h.q.hX,t,y,s0h0,s0h3]
   ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
    ·rcases h.noGPay with s2h0|⟨s2h0,s2h1⟩|s2h0
     ·rcases step53 k (7) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s3h0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,lev,ez,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s2h0,s3h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,ut,lev,erz,kz,h.q.hL,h.q.hX,y,s0h0,s1h0,s2h0]
     ·rcases step53 e (0) with s3h0|s3h0
      ·rcases step53 w (0) with s4h0|s4h0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5h0|s5h0
        ·rcases h.neg hz with s6h0|⟨s6h0,s6h1⟩
         ·linarith only[h.q.hc,h.q.hr,h.limit,ut,ay,lev,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s3h0,s5h0,s6h0]
         ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.limit,ut,lev,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s3h0,s6h0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.oddLimit,ut,lev,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s3h0,s4h0,s5h0]
       ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.limit,ut,lev,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s3h0,s4h0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,re,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s2h0,s3h0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.pay.pole.1,un,rb,lev,ez,ezr,h.q.hL,h.q.hX,t,y,s0h3,s1h0,s1h1]
   ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
    ·rcases h.noGPay with s2h0|⟨s2h0,s2h1⟩|s2h0
     ·linarith only[h.q.hc,h.q.hr,h.pay.pos,h.limit,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,ut,lev,kz,h.q.hL,h.q.hX,t,y,s0h0,s1h0,s2h0]
     ·rcases step53 e (0) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,re,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s2h0,s3h0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.pay.pole.1,un,uv,lev,ez,ezr,erz,h.q.hL,h.q.hX,t,y,s0h3,s1h1]
  ·rcases h.fix with s0h0|⟨s0h0,s0h1,s0h2⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.floor,re,ut,rb,lev,erz,az,h.q.hL,h.q.hX,t,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,ur,erz,h.q.hL,h.q.hX,t,y,s0h2]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,h.pay.floor,h.limit,un,rb,lev,ezr,erz,az,h.q.hL,h.q.hX,t,y]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,uk,lev,ezr,kwz,h.q.hL,h.q.hX,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw alt par cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨co,rg,re2,lb⟩:=h.outside hg hw alt
  obtain ⟨cg,sx⟩:=cost
  change Far45 _ _ _ at cg
  rcases cg with ⟨t,y⟩|⟨t,y⟩|⟨t,t1,y⟩|⟨t,t1,y⟩|⟨t,y⟩
  ·rcases alt with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hK,h.pay.pos,h.pay.pole.1,h.pay.floor,un,uv,lev,hg,ie,h.q.hL,h.q.hX,re2,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,lev,hg,h.q.hL,h.q.hX,re2,y,s0h0]
  ·rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
   ·have yx:=sx g t
    rcases alt with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,h.q.hL,co,t,y,yx,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,h.q.hL,rg,t,y,yx,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,t,y,g]
  ·rcases par with s0h0|⟨s0h0,s0h1⟩|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,t,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,um,uv,lev,h.q.hX,co,rg,re2,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,y,s0h0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,hw,rg,re2,t,y]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,hw,rg,re2,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie kw hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v+e≤r:=by have:=h.q.hp;have:=h.q.hv;have:=h.q.he;by_cases qv:v=1<;>[have:=hv qv;skip]<;>omega
  obtain ⟨M,choice,mm1,mm2,top,many,one⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have sel:=one g
   simp only[Mode53.spec,gSpec45] at sel
   rcases sel with ⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,ll,xx,y⟩|⟨ll,xx,y⟩
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,kw,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,mm2,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.q.hK,h.pay.pos,h.pay.pole.1,h.limit,uv,lev,hg,hs,rv,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,mm2,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lev,hg,kw,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,t,xx,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,ur,kw,rv,g,ll,xx,y]
  ·have y:=many (by clear * - g lev;omega)
   simp only[Mode53.spec,gSpec45] at y
   rcases choice with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,kw,hL,hX,g,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,cm,lev,kw,mm1,mm2,g,y,s0h0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨many,two,three,simple,seven⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have one:=simple g
   simp only[Mode53.spec,Main,gSpec45] at one
   rcases one with ⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y⟩|⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y,_⟩|⟨t,y⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,high.eq,t,ll,xx,y]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,uv,av,lev,hg,hw,high.eq,la,h.q.hL,t,xx,y]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,uv,av,lev,hg,high.eq,lm,la,h.q.hX,t,ll,y]
   ·rcases splitGap53 h.q.hp (by decide) (14) with s0h0|s0h0
    ·rcases step53 e (0) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,av,lev,hg,ie,high.eq,la,h.q.hL,h.q.hX,t,y,s0h0,s1h0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,ut,av,lev,hg,high.eq,lm,la,h.q.hL,h.q.hX,t,y,s1h0]
    ·rcases h.uCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lev,ie,high.eq,h.q.hL,h.q.hX,g,t,y,s0h0,s1h0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,av,lev,hg,high.eq,h.q.hL,h.q.hX,t,y,s1h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,high.eq,lm,la,t,ll,xx,y]
   ·rcases step53 w (41) with s0h0|s0h0
    ·rcases splitGap53 h.q.hp (by decide) (11) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,lev,hg,high.eq,h.q.hL,t,xx,y,s0h0,s1h0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,lev,ie,high.eq,h.q.hL,g,t,xx,y,s0h0,s1h0]
    ·rcases splitGap53 h.q.hp (by decide) (11) with s1h0|s1h0
     ·rcases step53 e (0) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,av,lev,hg,ie,high.eq,la,h.q.hL,t,xx,y,s0h0,s1h0,s2h0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,ut,av,lev,hg,high.eq,la,h.q.hL,t,xx,y,s2h0,s3h0]
       ·rcases h.fix with s4h0|⟨s4h0,s4h1,s4h2⟩
        ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,ut,lev,h.q.hL,g,t,xx,y,s0h0,s2h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,um,av,lev,high.eq,h.q.hL,g,t,xx,y,s2h0,s3h0,s4h0,s4h1]
     ·rcases step53 k (21) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,lev,ie,high.eq,h.q.hL,g,t,xx,y,s1h0,s2h0]
      ·rcases h.fix with s3h0|⟨s3h0,s3h1,s3h2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,lev,ie,h.q.hL,g,t,xx,y,s1h0,s2h0,s3h0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pos,av,lev,high.eq,h.q.hL,g,t,xx,y,s1h0,s2h0,s3h0,s3h1,s3h2]
   ·rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
    ·rcases step53 k (26) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,av,lev,ie,high.eq,high.w2,high.w5,lm,h.q.hX,g,t,ll,y,s0h1,s1h0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pos,av,lev,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h1,s1h0,s2h0]
      ·rcases h.uCases with s3h0|⟨s3h0,s3h1,s3h2,s3h3,s3h4⟩
       ·rcases splitGap53 h.modT (by decide) (2) with s4h0|s4h0
        ·linarith only[h.q.hc,h.q.he.1,h.pay.pos,lev,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h1,s1h0,s2h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.floor,lev,ie,high.eq,h.q.hX,g,t,ll,y,s0h0,s1h0,s2h0,s3h0,s4h0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with s4h0|s4h0
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pos,av,lev,hg,high.eq,high.w5,h.q.hX,t,ll,y,s0h1,s1h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.he.1,h.pay.pos,h.pay.floor,uv,lev,high.eq,lm,h.q.hX,g,t,ll,y,s0h1,s1h0,s3h0,s4h0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.he.1,h.q.ha,ut,lev,ie,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h0,s0h3,s1h0]
     ·rcases step53 p (79) with s2h0|s2h0
      ·rcases h.vCases with s3h0|⟨s3h0,s3h1,s3h2,s3h3,s3h4,s3h5⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,ut,lev,high.eq,h.q.hX,g,t,ll,y,s0h0,s0h1,s0h3,s1h0,s2h0,s3h0]
       ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,lev,ie,high.eq,high.w2,h.q.hX,g,t,ll,y,s0h1,s0h3,s3h0,s3h1,s3h5]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,ut,lev,ie,high.eq,high.w2,h.q.hX,g,t,ll,y,s0h0,s0h1,s1h0,s2h0]
    ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,ut,lev,high.eq,high.w5,lm,h.q.hX,g,t,ll,y,s0h0,s0h1,s0h3,s1h0]
     ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,lev,ie,high.eq,high.w2,high.w5,h.q.hX,g,t,ll,y,s0h3,s1h0,s1h1,s1h5]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,ut,lev,ie,high.eq,lm,h.q.hX,g,t,ll,y,s0h0,s0h3,s0h4]
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pole.1,ut,uv,lev,ie,high.eq,high.w5,h.q.hX,g,t,ll,y,s0h3,s0h4]
   ·rcases seven g t with ⟨t7,y7⟩|t8
    ·change -8*H≤yT at y7
     rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.floor,uv,av,lev,ie,high.w2,high.w5,h.q.hL,h.q.hX,g,t,y7,s0h1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pole.1,un,uv,lev,ie,high.eq,h.q.hL,h.q.hX,g,t,y7,s0h1,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,ut,lev,high.w2,high.w5,lm,h.q.hL,h.q.hX,g,t,y7,s0h0,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,high.w5,lm,h.q.hL,h.q.hX,g,t,y7,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pole.1,un,uv,lev,high.eq,high.w5,h.q.hL,h.q.hX,g,t,y7,s0h3,s0h4]
    ·rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,un,uv,lev,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s0h0,s0h1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.pay.pos,ut,lev,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s0h0,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.pay.pos,ut,lev,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s0h0,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,ie,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,ie,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s0h3]
  ·have y:=many g
   simp only[Mode53.spec,gSpec45] at y
   rcases h.bucket hg with s0h0|⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,lev,high.eq,h.q.hL,h.q.hX,g,y,s0h0]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (10) with s1h0|s1h0
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,av,lev,high.eq,high.w5,h.q.hL,h.q.hX,g,y,s0h1,s1h0]
    ·linarith only[h.q.he.1,h.q.hi,h.pay.pos,h.pay.pole.1,un,av,lev,ie,high.eq,high.w5,lm,h.q.hL,h.q.hX,y,s0h0,s0h1,s1h0]
   ·rcases many32 (h.bucket hg) h.q.hH g two three with ⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1,s1h2,s1h3⟩|⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩|⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,lev,high.eq,h.q.hL,h.q.hX,y,s0h0,s1h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,uk,lev,high.eq,h.q.hX,y,s0h0,s1h0,s1h2,s1h3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,lev,high.eq,h.q.hL,h.q.hX,y,s0h0,s1h0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,av,cm,lev,high.eq,lm,h.q.hL,h.q.hX,y,s0h0,s1h2]
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,av,cm,ie,lm,y,s0h0,s1h2,s1h3,s1h4]
    ·linarith only[h.q.he.1,h.q.hi,h.pay.pos,h.pay.pole.1,un,uv,av,cm,lev,ie,high.eq,lm,h.q.hL,h.q.hX,y,s0h0,s1h2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,lev,high.eq,h.q.hL,h.q.hX,y,s0h0,s1h0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,cm,lev,high.eq,high.w2,high.w5,la,h.q.hL,h.q.hX,y,s0h0,s0h1]

theorem rG32y62p7:Rules53 .g 32 ⟨5826126,5826126,-6570735,1880284,3574810,-5455094,-1346598,0,316768,7683664,100000,574967,-1921018,0,184546,56919,112453⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,h.pay.pole.1,un,ezr,erz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.limit,un,lev,ezr,erz,az,h.q.hL,h.q.hX,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.hr,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,ut,ue,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.pay.pos,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.limit,re,ut,lev,ez,ezr,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.pos,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h2,s0h3]
   ·rcases h.noGPay with s1h0|⟨s1h0,s1h1⟩|s1h0
    ·rcases step53 i (0) with s2h0|s2h0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hr,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0]
     ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.limit,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,ut,uv,lev,erz,kz,h.q.hL,h.q.hX,y,s0h0,s1h0]
    ·rcases step53 i (0) with s2h0|s2h0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.limit,re,un,ay,lev,ez,ezr,erz,h.q.hL,h.q.hX,t,y,s0h3,s3h0]
      ·rcases step53 a (2) with s4h0|s4h0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.oddLimit,ut,lev,ez,ezr,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s3h0,s4h0]
       ·rcases step53 p (88) with s5h0|s5h0
        ·rcases splitGap53 h.q.hp (by decide) (0) with s6h0|s6h0
         ·linarith only[h.q.hc,h.q.hv.1,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s1h0,s2h0,s4h0,s5h0,s6h0]
         ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s6h0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.oddLimit,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s3h0,s5h0]
     ·linarith only[h.q.hc,h.q.hv.2,h.limit,re,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0]
   ·rcases h.noGPay with s1h0|⟨s1h0,s1h1⟩|s1h0
    ·linarith only[h.q.hc,h.q.hr,h.pay.floor,h.limit,ut,ue,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,ut,uv,lev,kz,h.q.hL,h.q.hX,t,y,s0h0,s1h0]
    ·rcases step53 e (0) with s2h0|s2h0
     ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.pay.pole.1,h.limit,ut,lev,ezr,erz,h.q.hL,h.q.hX,t,y,s0h3,s1h0,s2h0]
     ·rcases step53 a (2) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hv.1,re,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·rcases step53 p (88) with s4h0|s4h0
       ·rcases splitGap53 h.q.hp (by decide) (0) with s5h0|s5h0
        ·linarith only[h.q.hc,h.q.hv.1,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s1h0,s2h0,s3h0,s4h0,s5h0]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s5h0]
       ·linarith only[h.q.hc,h.q.hi,re,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s2h0,s4h0]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,h.pay.floor,h.limit,un,rb,lev,ezr,erz,az,h.q.hL,h.q.hX,t,y]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,un,lev,ezr,erz,az,h.q.hL,h.q.hX,t,y]
  ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,uv,lev,ez,ezr,kwz,h.q.hL,h.q.hX,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw alt par cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨co,rg,re2,lb⟩:=h.outside hg hw alt
  obtain ⟨cg,sx⟩:=cost
  change Far45 _ _ _ at cg
  rcases cg with ⟨t,y⟩|⟨t,y⟩|⟨t,t1,y⟩|⟨t,t1,y⟩|⟨t,y⟩
  ·rcases alt with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.q.hK,h.pay.pos,h.pay.pole.1,h.pay.floor,un,uv,lev,hg,h.q.hL,h.q.hX,re2,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,lev,hg,h.q.hL,h.q.hX,re2,y,s0h0]
  ·rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
   ·have yx:=sx g t
    rcases alt with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,uv,lev,hg,h.q.hL,co,lb,t,y,yx,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,h.q.hL,rg,t,y,yx,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,t,y,g]
  ·rcases par with s0h0|⟨s0h0,s0h1⟩|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,t,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,um,uv,lev,h.q.hX,co,rg,re2,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,y,s0h0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,hw,rg,re2,t,y]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,hw,rg,re2,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie kw hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v+e≤r:=by have:=h.q.hp;have:=h.q.hv;have:=h.q.he;by_cases qv:v=1<;>[have:=hv qv;skip]<;>omega
  obtain ⟨M,choice,mm1,mm2,top,many,one⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have sel:=one g
   simp only[Mode53.spec,gSpec45] at sel
   rcases sel with ⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,ll,xx,y⟩|⟨ll,xx,y⟩
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,kw,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,mm2,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hK,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,av,lev,hg,ie,hs,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,mm2,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lev,hg,kw,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,t,xx,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,ur,kw,rv,g,ll,xx,y]
  ·have y:=many (by clear * - g lev;omega)
   simp only[Mode53.spec,gSpec45] at y
   rcases choice with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,kw,hL,hX,g,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,cm,lev,kw,mm1,mm2,g,y,s0h0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨many,two,three,simple,seven⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have one:=simple g
   simp only[Mode53.spec,Main,gSpec45] at one
   rcases one with ⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y⟩|⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y,_⟩|⟨t,y⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,high.eq,t,ll,xx,y]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,lev,hg,high.eq,lm,la,h.q.hL,t,xx,y]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,lev,hg,high.eq,lm,la,h.q.hX,t,ll,y]
   ·rcases step53 w (35) with s0h0|s0h0
    ·rcases splitGap53 h.q.hp (by decide) (14) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,un,av,lev,hg,high.eq,la,h.q.hL,h.q.hX,t,y,s0h0,s1h0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,lev,ie,high.eq,h.q.hL,h.q.hX,g,t,y,s0h0,s1h0]
    ·rcases h.uCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩
     ·rcases step53 a (0) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,lev,ie,high.eq,la,h.q.hL,h.q.hX,g,t,y,s0h0,s1h0,s2h0]
      ·rcases splitGap53 h.q.hp (by decide) (14) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,lev,hg,ie,high.eq,la,h.q.hL,h.q.hX,t,y,s1h0,s2h0,s3h0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,lev,high.eq,la,h.q.hL,h.q.hX,g,t,y,s0h0,s1h0,s3h0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,av,lev,hg,high.eq,h.q.hL,h.q.hX,t,y,s1h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,hg,ie,high.eq,lm,la,t,ll,xx,y]
   ·rcases step53 w (41) with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,lev,hg,ie,high.eq,h.q.hL,t,xx,y,s0h0]
    ·rcases h.uCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,lev,hg,ie,high.eq,la,h.q.hL,t,xx,y,s1h0,s2h0]
      ·rcases step53 e (0) with s3h0|s3h0
       ·rcases splitGap53 h.q.hp (by decide) (11) with s4h0|s4h0
        ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,lev,hg,ie,high.eq,la,h.q.hL,t,xx,y,s0h0,s1h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,lev,ie,h.q.hL,g,t,xx,y,s1h0,s4h0]
       ·linarith only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.pole.1,lev,high.eq,la,h.q.hL,g,t,xx,y,s0h0,s1h0,s2h0,s3h0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,lev,hg,high.eq,high.w5,h.q.hL,t,xx,y,s1h0]
   ·rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
    ·rcases step53 k (26) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,av,lev,ie,high.eq,high.w2,high.w5,lm,h.q.hX,g,t,ll,y,s0h1,s1h0]
     ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,um,av,lev,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h1,s3h0]
       ·rcases h.uCases with s4h0|⟨s4h0,s4h1,s4h2,s4h3,s4h4⟩
        ·rcases splitGap53 h.modT (by decide) (2) with s5h0|s5h0
         ·linarith only[h.q.hc,h.q.he.1,h.pay.pos,lev,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h1,s1h0,s2h0,s4h0,s5h0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.floor,lev,high.eq,lm,h.q.hX,g,t,ll,y,s1h0,s2h0,s3h0,s4h0,s5h0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with s5h0|s5h0
         ·linarith only[h.q.hc,h.q.hv.2,h.pay.pos,av,lev,hg,high.eq,high.w5,h.q.hX,t,ll,y,s0h1,s1h0,s2h0,s4h0,s5h0]
         ·linarith only[h.q.hc,h.q.he.1,h.pay.pos,h.pay.floor,um,lev,high.eq,lm,h.q.hX,g,t,ll,y,s0h1,s1h0,s2h0,s5h0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.pay.pos,lev,high.eq,h.q.hX,g,ll,y,s0h0,s1h0,s2h0,s2h1,s2h4,s2h5]
    ·rcases splitGap53 h.q.hp (by decide) (10) with s1h0|s1h0
     ·rcases step53 p (53) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.hv.2,ut,lev,ie,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h0,s0h3,s1h0,s2h0]
      ·linarith only[h.q.hc,h.q.ha,ut,lev,hg,high.eq,high.w2,lm,h.q.hX,t,ll,y,s0h0,s0h2,s1h0,s2h0]
     ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
      ·rcases step53 p (79) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,ut,lev,high.eq,h.q.hX,g,t,ll,y,s0h0,s0h1,s0h3,s1h0,s2h0,s3h0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,ut,lev,high.eq,h.q.hX,g,t,ll,y,s0h0,s0h1,s1h0,s2h0,s3h0]
      ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,lev,ie,high.eq,high.w2,h.q.hX,g,t,ll,y,s0h1,s0h3,s2h0,s2h1,s2h5]
    ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,ut,lev,high.eq,high.w5,lm,h.q.hX,g,t,ll,y,s0h0,s0h1,s0h3,s1h0]
     ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,lev,ie,high.eq,high.w2,high.w5,h.q.hX,g,t,ll,y,s0h3,s1h0,s1h1,s1h5]
    ·linarith only[h.q.hc,h.q.hi,h.q.ha,ut,lev,ie,high.eq,lm,h.q.hX,g,t,ll,y,s0h0,s0h2,s0h3,s0h4]
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pole.1,ut,uv,lev,ie,high.eq,high.w5,h.q.hX,g,t,ll,y,s0h3,s0h4]
   ·rcases seven g t with ⟨t7,y7⟩|t8
    ·change -8*H≤yT at y7
     rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.pos,h.pay.floor,uv,av,lev,high.w2,high.w5,h.q.hL,h.q.hX,g,t,y7,s0h1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,high.eq,h.q.hL,h.q.hX,g,t,y7,s0h1,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,ut,lev,high.w2,high.w5,lm,h.q.hL,h.q.hX,g,t,y7,s0h0,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,high.w5,lm,h.q.hL,h.q.hX,g,t,y7,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pole.1,un,uv,lev,high.eq,high.w5,h.q.hL,h.q.hX,g,t,y7,s0h3,s0h4]
    ·rcases step53 k (42) with s0h0|s0h0
     ·rcases h.mains60 high with ⟨s1h0,s1h1⟩|⟨s1h0,s1h1,s1h2,s1h3⟩|⟨s1h0,s1h1,s1h2,s1h3⟩|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,un,uv,lev,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s1h0,s1h1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.pay.pos,ut,lev,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s1h0,s1h3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.b0,h.pay.pos,ut,lev,high.eq,lm,la,h.q.hL,h.q.hX,g,y,t8,s1h0,s1h3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,ie,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s1h3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,ie,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s1h3]
     ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (8) with s1h0|s1h0
      ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.floor,ut,av,lev,high.eq,high.w2,h.q.hL,h.q.hX,g,y,s0h0,s1h0,s2h0]
       ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.pay.floor,lev,ie,high.eq,high.w2,high.w5,h.q.hL,h.q.hX,g,y,t8,s2h0,s2h1,s2h5]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pole.1,h.pay.floor,un,uv,lev,high.eq,high.w2,lm,h.q.hL,h.q.hX,g,y,s0h0,s1h0]
  ·have y:=many g
   simp only[Mode53.spec,gSpec45] at y
   rcases many32 (h.bucket hg) h.q.hH g two three with ⟨s0h0,s0h1,s0h2⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2⟩|⟨s0h0,s0h1,s0h2⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2⟩|⟨s0h0,s0h1⟩
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,av,lev,high.eq,high.w5,h.q.hL,h.q.hX,g,y,s0h1,s0h2]
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hs,h.b0,h.so,h.pay.pos,ut,av,high.eq,high.w2,la,h.q.hX,g,y,s0h1,s0h2,s0h3]
   ·rcases splitGap53 h.q.hp (by decide) (21) with s1h0|s1h0
    ·linarith only[h.q.hi,h.pay.pos,h.pay.pole.1,un,av,lev,ie,high.eq,high.w2,high.w5,h.q.hL,h.q.hX,g,y,s0h1,s0h2,s1h0]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,lev,ie,high.eq,high.w5,h.q.hL,h.q.hX,y,s0h0,s0h1,s0h2,s1h0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,av,cm,lev,high.eq,lm,h.q.hL,h.q.hX,y,s0h0,s0h2]
   ·linarith only[h.q.hi,h.pay.pos,h.pay.pole.1,un,av,cm,ie,high.eq,high.w2,lm,y,s0h0,s0h2,s0h3,s0h4]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,cm,lev,high.eq,lm,h.q.hL,h.q.hX,y,s0h0,s0h2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,uv,cm,lev,high.eq,high.w2,high.w5,la,h.q.hL,h.q.hX,y,s0h0,s0h1]
