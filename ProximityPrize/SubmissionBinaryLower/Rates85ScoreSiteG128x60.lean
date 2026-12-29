import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
namespace ProximityPrize.SubmissionBinaryLower
private abbrev YV:List FQ.C:=[⟨[QJl,Wxc,W0s],[(-1),1,1]⟩]
private theorem YR:FQ.allOk 2 YV=true:=by decide +kernel
private abbrev Y1:List FQ.C:=[⟨[Qqc,Qc3,QGF,WeQ,WpB,WFH,Vd,QnH],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem Y9:FQ.allOk 7 Y1=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
section
theorem uDNf:Rules53 .f 64 ⟨1271269658,1015172944,-1211290587,302142515,706380473,-605645304,-292000284,-119596666,100051681,267091658,0,5000000000,-268791915,35337996,25509784,0,5558427⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[h.q.hi,h.bi,h.so,A,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y,B]
  ·linarith only[lev,h.q.hi,h.bi,A,ur,ue,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,B]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.q.hi,h.bi,h.q.he.2,h.so,A,h.q.hc,h.cz,h.q.hL,ez,ezr,kwz,low,y,B]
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
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,D,I,h.q.ha,M,A,un,uv,ya,h.q.hc,cm,J,F,her,y,x,B]
   ·linarith only[lev,D,I,h.q.he.2,M,A,un,uv,cm,J,F,gr,her,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1;rcases hf with s0|s0;linarith only[lev,D,I,M,A,un,uv,cm,J,F,ef,her,a1,y,B,s0];linarith only[lev,D,I,K,h.q.ha,M,A,uv,ya,cm,J,F,her,a1,y,B,s0];rcases hf with s0|s0;linarith only[lev,D,I,M,A,un,uv,cm,J,F,ef,her,a1,y,B,s0];linarith only[lev,D,I,K,h.q.ha,M,A,uv,ya,cm,J,her,a1,l,y,B,s0];linarith only[lev,D,I,K,h.q.he.2,A,uv,cm,J,F,hw,gr,her,a1,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  have N:=h.q.hc
  have Q:=h.vCases
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;linarith only[lev,F,K,R,D,I,A,ue,ya,N,J,hg,hs,rv,lmu,t,y,s0];linarith only[lev,F,K,D,I,A,uv,N,J,hg,hs,rv,lmu,t,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,K,R,D,I,A,ue,ya,N,J,hg,hs,rv,t,l,y,s0];linarith only[lev,F,K,D,I,A,uv,N,J,hg,hs,rv,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,K,R,D,I,A,ue,ya,N,J,hg,hs,rv,lmu,t,y,s0]
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=step53 w 21;linarith only[lev,F,K,D,A,ut,N,J,hg,hk,lmu,t,y,B,s0,s1,s2];linarith only[lev,h.q.hv.1,D,I,A,ut,ya,cm,J,hk,hs,lmu,t,y,h.limit,B,s0,s2]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[lev,F,K,D,I,A,uv,ya,N,J,hg,hs,rv,lmu,t,y,s0,s11]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,K,re,I,A,ue,cm,J,hs,rv,l,y,g,B,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,K,D,I,A,ue,ya,cm,J,hs,rv,l,y,g,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,K,R,D,I,A,un,ue,ya,N,J,hs,rv,lmu,g,y,s0]
   ·rcases uca nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,K,D,I,A,un,uv,cm,J,hs,rv,lmu,g,y,B,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·exact jLb fun O=>FQ.f2 YR 0 lev g s2
     ·linarith only[lev,F,K,D,I,A,uv,ue,J,hs,rv,g,y,B,s0,s1,s21]
     ·rcases Q with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·linarith only[lev,K,re,I,A,un,ue,J,hs,y,B,s0,s1,s11,s2,s21,s3]
      ·have s36:1≤e:=by have:=F;omega
       have s37:=hv s3
       linarith only[lev,F,K,D,I,A,ue,ya,J,hs,rv,y,s1,s11,s2,s21,s31,s37]
     ·linarith only[lev,F,K,D,I,A,uv,ue,cm,J,hs,rv,y,B,s0,s1,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hL
  have J:=h.q.hc
  have K:=h.so
  have M:=h.oddLimit
  have N:=h.bi
  have Q:=h.q.hp
  have R:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,D,R,B,K,A,uv,ya,J,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,D,R,B,K,A,uv,ya,J,F,I,hg,high.w2,lm,la,y,t]
   ·linarith only[lev,D,B,K,A,uv,ue,ya,J,F,hg,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,R,B,K,A,uv,ya,J,F,I,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,D,R,B,K,A,uv,ya,J,F,hg,high.w2,lm,la,y,t,l]
   ·obtain s0|s0:=ubS Q (by decide) 22
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=ubS Q (by decide) 21;linarith only[lev,R,h.q.hv.1,B,K,A,ut,ya,J,F,I,hg,high.eq,la,y,t,s2];obtain s3|s3:=ubS (ubj a) (by decide) 0;linarith only[lev,D,R,h.q.hv.1,A,ut,ya,J,F,I,hg,high.eq,la,y,t,s2,s3];linarith only[lev,D,R,B,K,A,ut,ya,J,F,I,hg,high.eq,y,t,s2,s3]
     ·have s16:1≤e:=by have:=D;omega
      exact jLb fun O=>FQ.f7 Y9 0 lev B hg high.eq t s0 s11 s13
    ·linarith only[lev,D,K,A,ut,uv,ya,J,F,I,ie,high.eq,high.w2,la,y,t,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=ubS Q (by decide) 20;linarith only[lev,N,h.q.ha,B,A,av,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s1];obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 i 0;obtain s4|s4:=step53 a 0;obtain s5|s5:=step53 e 0;obtain s6|s6:=ubS Q (by decide) 21;linarith only[lev,N,h.q.ha,A,ut,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s5,s6];linarith only[lev,D,N,A,ut,cm,F,high.w2,high.w5,g,y,t,l,s0,s2,s6];linarith only[lev,D,N,A,ut,cm,F,high.eq,g,y,t,l,s0,s1,s2,s4,s5];linarith only[lev,D,N,B,A,ut,cm,F,high.eq,lm,g,y,t,l,s0,s2,s4];linarith only[lev,N,B,A,ut,cm,F,high.w2,high.w5,g,y,t,l,s1,s2,s3];obtain s3|s3:=ubS Q (by decide) 21;linarith only[lev,N,B,A,ut,ya,cm,F,high.w5,lm,g,y,t,l,s0,s2,s3];linarith only[lev,D,N,A,ut,ya,cm,F,ie,high.w5,lm,g,y,t,l,s0,s3]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,N,B,A,ut,ya,cm,F,high.eq,high.w2,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,N,B,K,A,uv,ya,cm,F,I,high.w2,high.w5,lm,g,y7,eq7]
    ·linarith only[lev,D,N,B,K,A,uv,ya,cm,F,I,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   linarith only[lev,D,B,K,A,uv,ue,ya,F,I,high.w2,high.w5,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   linarith only[lev,D,B,K,A,uv,ue,ya,F,I,high.w2,high.w5,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,B,K,A,uv,ue,ya,F,I,high.w2,high.w5,lm,la,cg,y,M]
end
section
theorem uAH5 {P:ℤ} (hp:128≤P):Rules53 .g P ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩;linarith only[K,h.q.hv.1,re,A,ut,uk,ue,F,M,erz,t,l,x,y,B];linarith only[lev,K,h.q.hv.1,re,A,ut,ue,F,M,I,J,erz,az,ar,t,y,B];linarith only[lev,K,h.q.hK,D,re,h.so,A,ue,F,M,I,J,erz,t,y,B];linarith only[lev,K,D,h.so,A,ue,cm,M,I,J,ez,erz,kwz,t,y,B];linarith only[lev,K,D,h.so,A,ut,F,M,I,J,ez,kz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.q.hv.2
  have M:=h.cz
  have N:=h.bi
  have Q:=h.q.hc
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,N,K,h.q.hK,D,R,A,uk,Q,M,I,J,hg,y,B,s0,s1]
    ·have s16:1≤e:=by have:=F;omega
     linarith only[lev,F,N,K,h.q.hK,D,R,A,uv,ya,cm,M,I,J,her,y,s0,s11]
   ·linarith only[lev,F,h.b0,h.q.ha,D,R,A,un,uv,ya,Q,cm,M,I,J,her,y,s0]
  ·rcases h.far1 hg fx t with x|x;rcases hf with s0|s0;linarith only[lev,N,D,R,A,un,uv,Q,M,I,hg,her,t,y,x,B,s0];linarith only[lev,F,N,K,D,A,uv,ya,cm,M,I,ef,her,t,y,x,B,s0];rcases hf with s0|s0;linarith only[lev,N,D,R,A,un,uv,Q,M,I,J,ef,her,y,x,B,s0];linarith only[lev,F,N,K,D,A,uv,ya,cm,M,I,J,ef,her,t,y,B,s0]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    rcases hf with s0|s0;linarith only[lev,F,N,D,R,A,un,uv,Q,M,J,ef,her,y2,l,B,s0];linarith only[lev,F,N,K,D,A,uv,ya,cm,M,I,J,ef,her,z2,y2,B,s0]
   ·rcases hf with s0|s0;linarith only[lev,N,D,R,A,un,uv,Q,M,I,J,hg,her,z3,y,B,s0];linarith only[lev,F,h.b0,K,D,R,A,uv,ya,cm,M,I,J,her,z3,y,B,s0]
  ·linarith only[lev,F,N,D,A,un,uv,cm,M,I,J,hw,ef,gr,t,y,B]
  ·rcases hf with s0|s0;linarith only[lev,F,N,D,A,un,uv,Q,M,I,J,ef,her,t,y,B,s0];linarith only[lev,F,N,D,A,un,uv,ya,cm,M,I,J,ef,gr,her,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.oddLimit
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.q.hc
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;linarith only[lev,F,I,h.q.ha,B,J,A,ue,ya,K,N,hg,hs,rv,lmu,xmu,t,y,s0];linarith only[lev,I,B,J,A,un,uv,K,N,hg,hs,rv,lmu,xmu,t,y,D,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,h.q.ha,B,re,J,A,ue,ya,K,N,hs,rv,xmu,t,l,y,s0];linarith only[lev,F,I,h.q.hv.2,B,J,A,uv,K,N,hg,hs,xmu,t,l,y,D,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,B,re,J,A,ue,ya,cm,N,h.q.hL,hs,rv,hX,lmu,y,g,s0];linarith only[lev,F,I,h.q.hv.2,B,J,A,uv,K,N,hg,hs,lmu,xmu,t,y,D,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,B,re,J,A,un,ue,cm,N,hs,l,x,y,g,D,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,B,J,A,ue,ya,cm,N,hs,rv,l,x,y,g,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,F,I,h.q.ha,B,J,A,un,ue,ya,K,N,hs,rv,hL,hX,g,y,s0];linarith only[lev,F,I,B,J,A,un,uv,cm,N,hs,rv,lmu,xmu,g,y,D,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,J,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,J,I,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,J,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,J,I,F,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,J,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,D,N,B,K,A,ut,ya,M,J,I,hg,high.eq,lm,la,y,t,x]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,D,h.bi,h.q.ha,B,A,av,ya,cm,J,F,high.eq,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,h.bi,B,A,ut,ya,cm,J,F,high.eq,high.w2,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,h.bi,h.q.hv.2,B,A,uv,ya,cm,J,I,F,high.w2,high.w5,lm,g,y7,eq7]
    ·linarith only[lev,D,h.bi,B,A,un,uv,ya,cm,J,I,F,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   linarith only[lev,D,N,B,K,A,ut,ya,J,I,F,high.eq,high.w2,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   linarith only[lev,D,N,B,K,A,uv,ya,J,I,F,high.eq,high.w2,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,N,B,K,A,uv,ya,J,I,F,high.eq,high.w2,lm,la,cg,y,h.oddLimit]
