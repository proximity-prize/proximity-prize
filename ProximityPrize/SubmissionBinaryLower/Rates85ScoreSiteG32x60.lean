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
private abbrev Y7:List FQ.C:=[⟨[QJI,Qmn,QLo],[1,1,1]⟩,⟨[QbV,Vi,Qgx],[1,1,1]⟩]
private theorem Y4:FQ.allOk 2 Y7=true:=by decide +kernel
private abbrev Y8:List FQ.C:=[⟨[XfW,Xdi,Xe4],[1,(-3),1]⟩,⟨[Qk,Xo,XFL,Qdx,Zh,Vca],[4,2,1,3,3,2]⟩]
private theorem Y5:FQ.allOk 5 Y8=true:=by decide +kernel
private abbrev Je:List FQ.C:=[⟨[.eq QH QbD,Qc3,Vau,.eq Q3 XK,Zh,Qdx,VtN],[(-8),5,1,(-4),3,3,6]⟩]
private theorem Jm:FQ.allOk 6 Je=true:=by decide +kernel
private abbrev Jf:List FQ.C:=[⟨[Qxg,Qc3,QGF,WeQ,X95,.le Qhe WQ2,Vd,QnH],[(-9),10,12,(-6),1,10,(-6),2]⟩,⟨[Qxg,Qc3,QGF,WeQ,WpB,W1x,Vd,QnH],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem Y3:FQ.allOk 7 Jf=true:=by decide +kernel
private abbrev Jg:List FQ.C:=[⟨[QHO,Qk,Qj,Qc,We,QcZ,WfM,.eq QtR Q9,.le (.add XL QQ) QZ8,.le WD (.mul 2 QtO),Zh],[(-11),2,8,6,10,2,12,1,6,10,6]⟩]
private theorem Jo:FQ.allOk 10 Jg=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDNg:Rules53 .g 32 ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩:=by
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
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩;linarith only[h.q.hi,K,h.so,A,yn,D,M,ezr,erz,kz,kwz,l,x,y,B];linarith only[lev,K,h.q.hv.1,h.q.hr,F,A,ur,yn,D,M,I,J,erz,t,y,B];linarith only[lev,K,h.q.hr,F,h.so,A,ur,D,M,I,J,erz,az,ar,t,y,B];linarith only[lev,K,h.q.hr,F,h.so,A,ur,D,M,I,J,erz,az,ar,t,y,B];linarith only[lev,K,h.q.he.2,h.so,A,ue,D,M,I,J,ez,kz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hv.2
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.q.hc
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
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,N,I,h.q.hK,D,R,A,uk,M,Q,J,K,y,B,s0,s1,s2]
     ·have s26:1≤e:=by have:=F;omega
      linarith only[lev,F,N,I,h.q.hK,R,A,uv,ya,cm,Q,J,K,her,y,B,s0,s21]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,N,I,h.q.hK,D,R,A,uk,M,Q,J,K,hg,y,B,s0,s2]
     ·have s26:1≤e:=by have:=F;omega
      linarith only[lev,F,N,I,R,A,uv,ya,cm,Q,J,K,her,y,B,s0,s1,s21]
   ·linarith only[lev,F,N,D,R,A,un,uv,ya,cm,Q,J,K,ef,her,y,B,s0]
  ·rcases h.far1 hg fx t with x|x;rcases hf with s0|s0;linarith only[lev,F,N,I,D,R,A,uv,M,Q,J,hg,t,y,x,B,s0];linarith only[lev,F,N,I,R,A,uv,ya,M,Q,J,ef,her,t,y,x,B,s0];rcases hf with s0|s0;linarith only[lev,F,N,I,D,R,A,uv,M,Q,J,K,t,y,x,B,s0];linarith only[lev,F,N,I,R,A,uv,ya,M,Q,J,K,ef,her,t,y,B,s0]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    rcases hf with s0|s0;linarith only[lev,F,N,I,D,R,A,uv,M,Q,K,hg,z2,y2,l,B,s0];linarith only[lev,F,N,I,R,A,uv,ya,cm,Q,K,ef,her,z2,y2,l,B,s0]
   ·rcases hf with s0|s0;linarith only[lev,N,D,R,A,un,uv,M,Q,J,K,hg,her,z3,y,B,s0];linarith only[lev,F,N,I,D,R,A,uv,ya,M,Q,J,K,ef,her,y,B,s0]
  ·rcases hf with s0|s0;linarith only[lev,N,D,A,un,uv,M,Q,J,K,hg,ef,her,j,y,B,s0];linarith only[lev,F,N,I,A,uv,ya,M,Q,J,K,ie,ef,her,j,y,B,s0]
  ·rcases hf with s0|s0;linarith only[lev,F,N,D,A,un,uv,cm,Q,J,K,hw,ef,t,y,B,s0];linarith only[lev,F,N,D,A,un,uv,ya,M,Q,J,K,hg,hw,ef,her,y,s0]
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
    ·obtain s1|s1:=step53 w 0;linarith only[lev,I,re,J,A,un,ue,cm,K,hs,l,x,y,g,B,s0,s1];obtain s2|s2:=step53 i 0;obtain s3|s3:=h.byR74 0;exact jLb fun O=>FQ.f5 Y5 1 h.q.hv.1 D hs s1 s2 s3;linarith only[lev,I,D,J,A,ue,cm,K,hs,l,x,y,g,B,s0,s1,s3];linarith only[lev,I,D,re,J,A,ue,cm,K,hs,l,x,y,g,B,s0,s2]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hs,rv,l,x,y,g,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,F,I,D,J,A,un,ue,ya,N,K,hg,hs,rv,hL,hX,y,B,s0];linarith only[lev,F,I,D,J,A,un,uv,cm,K,hs,rv,hX,lmu,g,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.bi
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.vCases
  have R:=h.q.hp
  have S:=h.b0
  have U:=h.q.hv.1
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
   ·linarith only[lev,D,B,N,A,ue,ya,M,J,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,D,S,B,N,A,uv,ya,M,J,F,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,D,S,B,N,A,uv,ya,M,J,I,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,D,S,B,N,A,uv,ya,M,J,F,I,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,D,B,N,A,uv,ya,M,J,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·obtain s0|s0:=ubS R (by decide) 11
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=ubS R (by decide) 10;linarith only[lev,S,U,B,N,A,ut,ya,M,J,F,hg,high.eq,la,y,t,x,s2];obtain s3|s3:=ubS (ubj a) (by decide) 0;linarith only[lev,D,S,U,A,ut,ya,M,J,F,hg,high.eq,la,y,t,x,s2,s3];linarith only[lev,D,S,U,B,N,A,ut,ya,M,J,F,hg,high.eq,y,t,x,s3]
     ·have s16:1≤e:=by have:=D;omega
      exact jLb fun O=>FQ.f7 Y3 1 lev B hg high.eq t s0 s11 s13
    ·linarith only[lev,D,K,B,N,A,uv,ya,M,J,F,hg,high.eq,high.w2,y,t,x,s0]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=ubS R (by decide) 10;linarith only[lev,K,h.q.ha,B,A,av,ya,M,J,I,high.eq,high.w2,high.w5,lm,y,t,l,s1];obtain s2|s2:=ubS (ubj a) (by decide) 1;linarith only[lev,D,K,A,ut,ya,cm,J,I,high.eq,lm,g,y,t,l,s0,s1,s2];linarith only[lev,D,K,B,A,ut,ya,cm,J,I,high.w5,lm,g,y,t,l,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,cm,J,I,high.eq,high.w2,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,D,K,h.q.ha,B,A,av,ya,cm,J,F,I,high.eq,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=D;omega
      linarith only[lev,D,K,B,A,ut,ya,cm,J,F,I,high.eq,high.w2,g,y7,eq7,s0,s01]
    ·linarith only[lev,D,K,B,A,un,uv,ya,cm,J,F,I,high.eq,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,B,N,A,uv,ya,J,F,I,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,D,K,B,N,A,ut,ya,J,I,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·obtain s2|s2:=ubS R (by decide) 20;linarith only[lev,K,h.q.ha,B,A,av,ya,J,F,I,high.w2,high.w5,lm,la,cg,y,s0,s2];obtain s3|s3:=ubS (ubj a) (by decide) 0;obtain s4|s4:=step53 e 0;linarith only[lev,D,K,A,ut,ya,J,F,I,high.eq,high.w2,lm,g,cg,y,s0,s3,s4];linarith only[lev,D,K,A,ut,J,F,I,high.eq,lm,g,cg,y,s0,s1,s2,s3,s4];obtain s4|s4:=ubS R (by decide) 21;linarith only[lev,K,B,A,ut,ya,J,F,I,high.w5,lm,g,cg,y,s0,s1,s3,s4];linarith only[lev,D,K,A,ut,ya,J,F,I,high.eq,high.w5,lm,g,cg,y,s0,s1,s4]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,J,F,I,high.eq,high.w2,g,cg,y,s0,s1,s11]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,B,N,A,uv,ya,J,F,I,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,D,K,B,A,ut,ya,cm,J,high.eq,lm,la,g,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,J,high.eq,high.w2,la,g,cg,y,s02,s03,s11,s13]
   ·linarith only[lev,D,K,h.q.hv.2,B,A,uv,ya,cm,J,F,I,high.eq,high.w2,high.w5,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,K,B,N,A,uv,ya,cm,J,F,I,high.w2,high.w5,lm,la,cg,y]
theorem uDNh:Rules53 .g 32 ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩:=by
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
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩;linarith only[B,J,A,un,ue,D,K,ezr,erz,kwz,t,l,x,y];linarith only[lev,B,J,A,un,ue,yn,D,K,F,I,ezr,erz,t,y,h.oddLimit];linarith only[lev,B,J,A,un,ue,D,K,F,I,ezr,erz,kwz,t,y];linarith only[lev,B,J,A,un,ue,D,K,F,I,ezr,erz,kwz,t,y];linarith only[lev,B,J,h.q.he.2,A,uv,D,K,F,I,ez,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.cz
  have J:=h.bi
  have K:=h.so
  have M:=h.q.hv.2
  have N:=h.q.ha
  have Q:=h.q.hX
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases ubV hb0 (by have:=h.q.hH;omega) (-9) with s1|s1
    ·linarith only[lev,J,M,h.q.hK,B,A,un,uv,R,I,D,Q,hg,y,s0,s1]
    ·linarith only[lev,F,J,M,B,K,A,uv,R,I,D,Q,hg,y,s0,s1]
   ·linarith only[lev,F,J,N,B,K,A,un,uv,ue,R,I,D,Q,hg,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,F,J,M,B,K,A,uv,cm,I,D,ef,her,y,x,s0]
    ·obtain s1|s1:=h.byR74 17
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·obtain s3|s3:=h.byR74 16;linarith only[lev,J,N,B,K,A,av,R,I,D,hg,t,y,x,s0,s2,s3];rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩;obtain s5|s5:=step53 i 0;exact jLb fun O=>FQ.f10 Jo 0 lev h.b0 h.q.hv.1 N B K hg t s0 s1 s5;linarith only[lev,J,N,B,K,A,av,cm,I,D,t,y,x,s0,s2,s3,s5];linarith only[lev,F,J,N,B,A,uv,I,D,ef,y,x,s0,s2,s3,s4,s41];linarith only[lev,F,J,N,B,A,uv,I,D,ef,t,y,x,s0,s2,s4,s41];linarith only[lev,F,J,N,B,A,uv,I,D,ef,t,y,x,s0,s2,s4,s41]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[lev,F,J,B,K,A,uv,R,I,D,hg,t,y,x,s0,s1,s21]
     ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only[lev,F,J,N,B,K,A,av,cm,I,D,t,y,x,s0,s1,s3]
       ·have s36:1≤e:=by have:=F;omega
        obtain s4|s4:=ubS (ubj a) (by decide) 0;obtain s5|s5:=step53 w 28;linarith only[lev,F,J,B,A,un,uv,cm,I,D,t,y,x,s0,s1,s31,s5];linarith only[lev,J,B,K,A,ut,uv,cm,I,D,t,y,x,s2,s33,s5];exact jLb fun O=>FQ.f2 Y4 0 ya s31 s4
      ·linarith only[lev,F,J,N,B,K,A,un,uv,I,D,t,y,x,s0,s2,s21]
      ·linarith only[lev,F,J,M,N,B,A,uv,I,D,ef,y,x,s0,s1,s2,s21]
      ·linarith only[lev,F,J,M,N,B,A,uv,I,D,ef,y,x,s0,s1,s2,s21]
   ·linarith only[lev,F,J,B,K,A,un,uv,cm,I,D,Q,gr,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    rcases hf with s0|s0;linarith only[lev,F,J,M,B,K,A,uv,cm,I,D,Q,ef,her,y2,s0];linarith only[lev,F,J,M,N,B,K,A,uv,cm,I,Q,ef,her,y2,l,s0]
   ·linarith only[lev,F,J,B,K,A,un,uv,cm,I,D,Q,gr,her,z3,y]
  ·linarith only[lev,F,J,B,K,A,un,uv,cm,I,D,Q,ef,gr,her,y]
  ·linarith only[lev,F,J,M,B,A,uv,cm,I,D,Q,ef,gr,her,t,y]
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
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;linarith only[lev,D,F,K,Q,B,I,A,uv,N,J,hg,hs,lmu,xmu,t,y,s0];linarith only[lev,F,B,I,A,un,uv,N,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,D,F,Q,B,I,A,uv,N,J,hg,hs,rv,xmu,t,l,y,s0];linarith only[lev,D,F,K,B,I,A,uv,N,J,hg,hs,xmu,t,l,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,D,F,Q,B,I,A,uv,ue,cm,J,hs,rv,lmu,x,y,g,s0];linarith only[lev,D,F,K,B,I,A,uv,N,J,hg,hs,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 w 0;linarith only[lev,F,re,I,A,un,ue,cm,J,hk,l,x,y,g,s0,s1];obtain s2|s2:=step53 i 0;obtain s3|s3:=h.byR74 0;exact jLb fun O=>FQ.f5 Y5 1 h.q.hv.1 B hs s1 s2 s3;linarith only[lev,D,F,B,I,A,ue,cm,J,hs,l,x,y,g,s0,s3];linarith only[lev,F,B,re,I,A,ut,cm,J,hs,l,x,y,g,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     obtain s1|s1:=h.byR74 0;exact jLb fun O=>FQ.f2 Y4 1 B s07 s1;obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 w 0;linarith only[lev,D,F,K,I,A,uv,cm,J,hk,l,x,y,g,s1,s3];linarith only[lev,F,K,B,I,A,ut,cm,J,hs,l,x,y,g,s03,s3];exact jLb fun O=>FQ.f2 Y4 0 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,D,F,Q,B,I,A,un,uv,N,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0];rcases uca nuq with s1|⟨s1,s11⟩;linarith only[lev,D,F,B,I,A,uv,cm,J,hs,rv,lmu,xmu,g,y,s0,s1];linarith only[lev,D,F,B,I,A,uv,ue,N,J,hs,rv,hX,g,y,s0,s1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.bi
  have N:=h.so
  have Q:=h.q.hc
  have R:=h.vCases
  have S:=h.b0
  have U:=h.q.hp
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
   ·linarith only[lev,S,B,N,A,uv,Q,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,S,K,B,N,A,uv,Q,J,F,hg,high.eq,hw,la,y,t,x]
   ·linarith only[lev,S,K,B,N,A,uv,Q,J,I,hg,high.eq,hw,la,y,t,l]
   ·obtain s0|s0:=ubS U (by decide) 14
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,S,B,A,ut,Q,J,F,I,hg,high.eq,la,y,t,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      exact jLb fun O=>FQ.f7 Y3 0 lev B hg high.eq t s0 s11 s13
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,M,B,N,A,uv,Q,J,F,I,high.eq,la,y,t,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,M,K,A,uv,cm,J,F,I,high.eq,la,g,y,t,s0,s11]
   ·linarith only[lev,D,S,B,N,A,un,uv,Q,J,hg,high.eq,la,y,t,l,x]
   ·obtain s0|s0:=ubS U (by decide) 11
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,S,B,N,A,ut,Q,J,F,hg,high.eq,la,y,t,x,s1]
     ·have s16:1≤e:=by have:=D;omega
      exact jLb fun O=>FQ.f7 Y3 1 lev B hg high.eq t s0 s11 s13
    ·linarith only[lev,D,M,K,B,N,A,uv,cm,J,F,g,y,t,x,s0]
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,M,h.q.ha,B,A,av,cm,J,I,high.eq,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,M,B,A,ut,cm,J,I,high.eq,high.w2,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,M,h.q.ha,B,A,av,cm,J,F,I,high.eq,high.w5,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=D;omega
      linarith only[lev,D,M,B,A,ut,cm,J,F,I,high.eq,high.w2,g,y7,eq7,s0,s01]
    ·linarith only[lev,D,M,B,A,un,uv,cm,J,F,I,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,S,K,B,N,A,uv,J,F,I,high.eq,la,g,cg,y,s0]
   ·linarith only[lev,D,S,K,B,N,A,uv,J,I,high.eq,la,g,cg,y,s0,s02]
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·obtain s2|s2:=ubS U (by decide) 20;linarith only[lev,M,h.q.ha,B,A,ut,J,F,I,high.w2,high.w5,lm,la,cg,y,s0,s2];obtain s3|s3:=ubS (ubj a) (by decide) 0;obtain s4|s4:=step53 e 0;linarith only[lev,D,M,A,ut,J,F,I,high.w2,high.w5,g,cg,y,s0,s1,s4];obtain s5|s5:=step53 i 0;obtain s6|s6:=step53 a 0;linarith only[lev,D,M,A,ut,J,F,I,high.eq,g,cg,y,s0,s1,s2,s4,s6];obtain s7|s7:=ubS U (by decide) 21;exact jLb fun O=>FQ.f6 Jm 0 lev B lm g s5 s6 s7;linarith only[lev,D,M,B,A,ut,J,F,I,high.w5,g,cg,y,s0,s1,s7];linarith only[lev,M,A,ut,ay,J,F,I,high.eq,lm,g,cg,y,s0,s1,s2,s3,s5];linarith only[lev,D,M,B,A,ut,ya,J,F,I,high.eq,lm,g,cg,y,s0,s1,s3]
    ·have s16:1≤e:=by have:=D;omega
     obtain s2|s2:=ubS U (by decide) 21;linarith only[lev,D,M,B,A,ut,J,F,I,high.w2,g,cg,y,s0,s1,s2];linarith only[lev,D,M,K,A,uv,J,F,I,high.eq,high.w2,g,cg,y,s0,s11,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0;linarith only[lev,D,K,B,N,A,uv,J,F,I,high.eq,high.w2,la,g,cg,y,s0];linarith only[lev,D,M,B,N,A,uv,J,high.eq,high.w2,lm,la,g,cg,y,s02,s03];linarith only[lev,D,M,B,N,A,ut,cm,J,F,I,high.eq,high.w2,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,M,B,N,A,uv,J,F,I,high.eq,high.w2,lm,la,g,cg,y]
