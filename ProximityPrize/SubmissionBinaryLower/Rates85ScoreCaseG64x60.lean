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
private abbrev Y2:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QJI,Qmn,QLo],[1,1,1]⟩]
private theorem YX:FQ.allOk 2 Y2=true:=by decide +kernel
private abbrev Y3:List FQ.C:=[⟨[XfW,Xdi,Xe4],[1,(-3),1]⟩,⟨[Qk,Xo,XFL,Qdx,Zh,Vca],[4,2,1,3,3,2]⟩]
private theorem YU:FQ.allOk 5 Y3=true:=by decide +kernel
private abbrev Y8:List FQ.C:=[⟨[Qqc,Qc3,QGF,WeQ,WpB,WFH,Vd,QnH],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem YY:FQ.allOk 7 Y8=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDNi:Rules53 .g 64 ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.he.1
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩;linarith only[K,re,h.so,A,D,M,ezr,erz,kz,kwz,t,l,x,y,B];linarith only[lev,K,h.q.hv.1,h.q.hr,F,A,ut,D,M,I,J,erz,az,ar,t,y,B];linarith only[lev,K,h.q.hr,F,h.so,A,ur,D,M,I,J,erz,az,ar,t,y,B];linarith only[lev,K,h.q.hr,F,h.so,A,ur,D,M,I,J,erz,az,ar,t,y,B];linarith only[lev,K,h.q.he.2,h.so,A,ue,D,M,I,J,ez,kz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hv.2
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.q.hc
  have M:=h.q.hi
  have N:=h.bi
  have Q:=h.cz
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases ubV hb0 (by have:=h.q.hH;omega) (-9) with s1|s1
    ·linarith only[lev,N,F,h.q.hK,D,R,A,un,uv,K,Q,I,J,y,B,s0,s1]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,N,F,h.q.hK,D,R,A,uk,K,Q,I,J,hg,y,B,s0,s2]
     ·have s26:1≤e:=by have:=M;omega
      linarith only[lev,M,N,F,R,A,uv,ya,cm,Q,I,J,her,y,B,s0,s1,s21]
   ·linarith only[lev,M,N,D,R,A,un,uv,ya,cm,Q,I,J,ef,her,y,B,s0]
  ·rcases h.far1 hg fx t with x|x;rcases hf with s0|s0;linarith only[lev,N,D,R,A,un,uv,K,Q,I,hg,her,t,y,x,B,s0];linarith only[lev,M,N,F,R,A,uv,ya,K,Q,I,ef,her,t,y,x,B,s0];rcases hf with s0|s0;linarith only[lev,N,D,A,un,uv,K,Q,I,J,ef,her,t,y,x,B,s0];linarith only[lev,M,N,F,R,A,uv,ya,K,Q,I,J,ef,her,t,y,B,s0]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    rcases hf with s0|s0;linarith only[lev,N,F,D,R,A,un,uv,K,Q,J,hg,z2,y2,l,B,s0];linarith only[lev,M,N,F,R,A,uv,ya,cm,Q,J,ef,her,z2,y2,l,B,s0]
   ·rcases hf with s0|s0;linarith only[lev,N,D,R,A,un,uv,K,Q,I,J,hg,her,z3,y,B,s0];linarith only[lev,M,N,F,D,R,A,uv,ya,K,Q,I,J,ef,her,y,B,s0]
  ·rcases hf with s0|s0;linarith only[lev,N,F,D,A,un,uv,K,Q,I,J,hg,ef,j,y,B,s0];linarith only[lev,M,N,F,A,uv,ya,K,Q,I,J,ie,ef,her,j,y,B,s0]
  ·rcases hf with s0|s0;linarith only[lev,M,N,D,A,un,uv,cm,Q,I,J,hw,ef,t,y,B,s0];linarith only[lev,M,N,D,A,un,uv,ya,K,Q,I,J,hg,hw,ef,her,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;linarith only[lev,F,I,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,xmu,t,y,s0];linarith only[lev,I,Q,D,J,A,un,uv,N,K,hg,hs,lmu,xmu,t,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,D,re,J,A,ue,ya,N,K,hg,hs,rv,lmu,xmu,t,y,s0];linarith only[lev,F,I,Q,D,J,A,uv,N,K,hg,hs,xmu,t,l,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,D,re,J,A,ue,ya,cm,K,hs,rv,hX,lmu,y,g,B,s0];linarith only[lev,F,I,Q,D,J,A,uv,N,K,hg,hs,lmu,xmu,t,y,B,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 w 0;linarith only[lev,I,re,J,A,un,ue,cm,K,hk,l,x,y,g,B,s0,s1];obtain s2|s2:=step53 i 0;obtain s3|s3:=h.byR74 0;exact jLb fun O=>FQ.f5 YU 1 h.q.hv.1 D hs s1 s2 s3;linarith only[lev,I,D,J,A,ue,cm,K,hs,l,x,y,g,B,s0,s1,s3];linarith only[lev,I,D,re,J,A,ue,cm,K,hs,l,x,y,g,B,s0,s2]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hs,rv,l,x,y,g,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,F,I,h.q.ha,D,J,A,uv,ya,N,K,h.q.hL,h.q.hX,hg,hs,rv,y,B,s0];linarith only[lev,F,I,D,J,A,un,uv,cm,K,hs,rv,hX,lmu,g,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.vCases
  have R:=h.q.hp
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
   ·linarith only[lev,D,B,N,A,uv,ya,M,I,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,D,h.b0,B,N,A,uv,ya,M,I,J,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,D,B,N,A,uv,ya,M,I,F,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,h.b0,B,N,A,uv,ya,M,I,J,F,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,D,B,N,A,uv,ya,M,I,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·obtain s0|s0:=ubS R (by decide) 22
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=ubS (ubj a) (by decide) 0;linarith only[lev,D,h.b0,h.q.hv.1,B,A,ut,ya,M,I,J,hg,high.eq,la,y,t,x,s2];linarith only[lev,D,h.b0,h.q.hv.1,B,N,A,ut,ya,M,I,J,hg,high.eq,y,t,x,s2]
     ·have s16:1≤e:=by have:=D;omega
      exact jLb fun O=>FQ.f7 YY 0 lev B hg high.eq t s0 s11 s13
    ·linarith only[lev,D,K,h.q.hv.2,B,N,A,uv,ya,M,I,J,hg,high.eq,y,t,x,s0]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=ubS R (by decide) 20;linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.w2,high.w5,lm,g,y,t,l,s1];obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 e 0;linarith only[lev,D,K,A,ut,ya,cm,I,F,high.eq,high.w2,lm,g,y,t,l,s2,s3];obtain s4|s4:=step53 i 0;obtain s5|s5:=step53 a 0;linarith only[lev,D,K,A,ut,cm,I,F,high.eq,g,y,t,l,s0,s1,s2,s3,s5];linarith only[lev,D,K,B,A,ut,cm,I,F,high.eq,lm,g,y,t,l,s0,s2,s5];linarith only[lev,K,B,A,ut,cm,I,F,high.w2,high.w5,g,y,t,l,s1,s2,s4];obtain s3|s3:=ubS R (by decide) 21;linarith only[lev,K,B,A,ut,ya,cm,I,F,high.w5,lm,g,y,t,l,s0,s2,s3];obtain s4|s4:=ubS (ubj a) (by decide) 2;obtain s5|s5:=step53 a 4;obtain s6|s6:=step53 e 0;linarith only[lev,D,K,A,ut,ya,cm,I,F,high.eq,lm,g,y,t,l,s0,s3,s6];linarith only[lev,D,K,A,ut,ya,cm,I,F,high.w5,lm,g,y,t,l,s0,s3,s6];linarith only[lev,D,K,B,A,uv,ya,cm,I,F,high.w5,lm,g,y,t,l,s0,s5];linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.w5,lm,g,y,t,l,s0,s4]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.eq,high.w2,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·obtain s1|s1:=ubS R (by decide) 20;linarith only[lev,D,K,B,A,ut,ya,cm,I,J,F,high.w2,high.w5,lm,g,y7,eq7,s1];obtain s2|s2:=ubS (ubj a) (by decide) 0;linarith only[lev,D,K,A,ut,ya,cm,I,J,F,high.eq,lm,g,y7,eq7,s0,s1,s2];linarith only[lev,D,K,B,A,ut,ya,cm,I,J,F,high.eq,lm,g,y7,eq7,s0,s2]
     ·have s06:1≤e:=by have:=D;omega
      linarith only[lev,D,K,B,A,ut,ya,cm,I,J,F,high.eq,high.w2,g,y7,eq7,s0,s01]
    ·linarith only[lev,D,K,B,A,un,uv,ya,cm,I,J,F,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,B,N,A,uv,ya,I,J,F,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,D,K,B,N,A,uv,ya,I,F,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,D,K,h.q.ha,B,A,av,ya,I,J,F,high.eq,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,I,J,F,high.w2,high.w5,g,cg,y,s0,s1,s11]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0;linarith only[lev,D,B,N,A,uv,ya,I,J,F,high.eq,high.w2,lm,la,g,cg,y,s0];linarith only[lev,D,h.b0,B,N,A,ut,ya,I,high.eq,lm,la,g,cg,y,s0,s02,s03];linarith only[lev,D,K,h.q.hv.2,B,A,uv,ya,cm,I,J,F,high.eq,high.w2,high.w5,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,K,B,N,A,uv,ya,cm,I,J,F,high.w2,high.w5,lm,la,cg,y]
theorem uDNj:Rules53 .g 64 ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩:=by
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
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩;linarith only[B,J,A,un,ue,D,K,ezr,erz,kwz,t,l,x,y];linarith only[B,J,A,un,ue,yn,D,K,F,I,ezr,erz,t,y,h.oddLimit];linarith only[lev,B,J,A,un,D,K,F,I,ez,ezr,erz,kwz,t,y];linarith only[lev,B,J,A,un,D,K,F,I,ez,ezr,erz,kwz,t,y];linarith only[lev,B,J,h.q.he.2,A,D,K,F,I,ez,ezr,kz,kwz,t,y]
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
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0;linarith only[lev,J,N,h.q.hK,B,K,A,un,uv,h.q.hc,M,D,I,hg,y,s0];linarith only[lev,F,J,h.q.ha,B,K,A,un,uv,h.q.hc,M,D,I,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x;rcases hf with s0|s0;linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,ef,her,y,x,s0];linarith only[lev,F,J,N,h.q.ha,B,K,A,uv,h.q.hc,M,D,hg,t,y,x,s0];linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,I,gr,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,F,J,B,K,A,un,uv,cm,M,I,ef,gr,her,y2,l]
   ·linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,I,gr,her,z3,y]
  ·linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,I,ef,gr,her,y]
  ·linarith only[lev,F,J,N,B,A,uv,cm,M,D,I,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.hv.2
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;linarith only[lev,D,F,Q,B,I,A,un,uv,K,J,hg,hs,lmu,xmu,t,y,s0];linarith only[lev,F,B,I,A,un,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,D,F,Q,B,I,A,uv,ue,K,J,hs,rv,xmu,t,l,y,s0];linarith only[lev,D,F,N,B,I,A,uv,K,J,hg,hs,xmu,t,l,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,D,F,Q,B,I,A,uv,ue,cm,J,hs,rv,lmu,x,y,g,s0];linarith only[lev,D,F,B,I,A,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 w 0;linarith only[lev,F,re,I,A,un,ue,cm,J,hk,l,x,y,g,s0,s1];obtain s2|s2:=step53 i 0;obtain s3|s3:=h.byR74 0;exact jLb fun O=>FQ.f5 YU 1 h.q.hv.1 B hs s1 s2 s3;linarith only[lev,D,F,B,I,A,ue,cm,J,hs,l,x,y,g,s0,s3];linarith only[lev,F,B,re,I,A,ut,cm,J,hs,l,x,y,g,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     obtain s1|s1:=h.byR74 0;exact jLb fun O=>FQ.f2 YX 0 B s07 s1;obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 w 0;linarith only[lev,D,F,N,I,A,uv,cm,J,hk,l,x,y,g,s1,s3];linarith only[lev,F,N,B,I,A,ut,cm,J,hs,l,x,y,g,s03,s3];exact jLb fun O=>FQ.f2 YX 1 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,D,F,Q,B,I,A,un,uv,K,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0];linarith only[lev,D,F,B,I,A,un,uv,cm,J,hs,rv,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hv.2
  have N:=h.so
  have Q:=h.q.hc
  have R:=h.vCases
  have S:=h.q.hp
  have U:=h.b0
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
   ·linarith only[lev,U,B,N,A,uv,Q,I,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,U,M,B,N,A,uv,Q,I,J,hg,high.eq,hw,la,y,t,x]
   ·linarith only[lev,U,M,B,N,A,uv,Q,I,F,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,D,U,M,B,N,A,uv,Q,I,J,F,hg,high.eq,la,y,t]
   ·linarith only[lev,D,U,B,N,A,un,uv,Q,I,hg,high.eq,la,y,t,l,x]
   ·obtain s0|s0:=ubS S (by decide) 22
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,U,B,A,ut,Q,I,J,hg,high.eq,la,y,t,x,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      exact jLb fun O=>FQ.f7 YY 0 lev B hg high.eq t s0 s11 s13
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,K,B,N,A,uv,Q,I,J,high.eq,la,y,t,x,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,K,A,un,uv,cm,I,J,high.eq,la,g,y,t,x,s0,s11]
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=ubS S (by decide) 20;linarith only[lev,D,K,B,A,av,cm,I,F,high.w2,high.w5,lm,g,y,t,l,s1];obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 e 0;linarith only[lev,D,K,A,uv,cm,I,F,high.w2,high.w5,g,y,t,l,s0,s3];obtain s4|s4:=step53 i 0;obtain s5|s5:=step53 a 0;linarith only[lev,D,K,A,ut,cm,I,F,high.eq,g,y,t,l,s0,s1,s3,s5];obtain s6|s6:=ubS S (by decide) 21;linarith only[lev,K,B,A,ut,cm,I,F,high.eq,lm,y,t,l,s0,s4,s5,s6];linarith only[lev,D,K,B,A,ut,cm,I,F,high.w5,g,y,t,l,s0,s6];linarith only[lev,K,A,ut,ay,cm,I,F,high.eq,lm,g,y,t,l,s0,s1,s2,s4];linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.eq,lm,g,y,t,l,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     obtain s1|s1:=ubS S (by decide) 21;linarith only[lev,D,K,B,A,ut,cm,I,F,high.w2,g,y,t,l,s0,s1];linarith only[lev,D,K,A,un,uv,cm,I,F,high.eq,high.w2,g,y,t,l,s01,s1]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·obtain s1|s1:=ubS S (by decide) 20;linarith only[lev,D,K,B,A,av,cm,I,J,F,high.w2,high.w5,lm,g,y7,eq7,s1];obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 a 0;obtain s4|s4:=step53 e 0;linarith only[lev,D,K,A,uv,cm,I,J,F,high.w2,high.w5,g,y7,eq7,s0,s4];linarith only[lev,D,K,A,ut,cm,I,J,F,high.eq,g,y7,eq7,s0,s1,s3,s4];linarith only[lev,D,K,B,A,ut,cm,I,J,F,high.eq,lm,g,y7,eq7,s0,s3];linarith only[lev,K,M,B,A,ut,ya,cm,I,J,F,high.w5,lm,g,y7,eq7,s0,s2]
     ·have s06:1≤e:=by have:=D;omega
      obtain s1|s1:=ubS S (by decide) 21;linarith only[lev,D,K,B,A,ut,cm,I,J,F,high.w2,g,y7,eq7,s0,s1];linarith only[lev,D,K,M,A,uv,cm,I,J,F,high.eq,high.w2,g,y7,eq7,s01,s1]
    ·linarith only[lev,D,K,B,A,un,uv,cm,I,J,F,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,M,B,N,A,uv,I,J,F,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,D,M,B,N,A,uv,I,F,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,K,h.q.ha,B,A,av,I,J,F,high.eq,high.w5,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,I,J,F,high.eq,high.w2,g,cg,y,s0,s1,s11]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0;linarith only[lev,D,M,B,N,A,uv,I,J,F,high.eq,high.w2,la,g,cg,y,s0];linarith only[lev,D,K,B,N,A,uv,I,high.eq,high.w2,lm,la,g,cg,y,s02,s03];linarith only[lev,D,K,B,N,A,uv,cm,I,J,F,high.eq,high.w2,lm,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,K,B,N,A,uv,I,J,F,high.eq,high.w2,lm,la,g,cg,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
