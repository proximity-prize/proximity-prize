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
private abbrev JK:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem JA:FQ.allOk 1 JK=true:=by decide +kernel
private abbrev JL:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩]
private theorem JC:FQ.allOk 2 JL=true:=by decide +kernel
private abbrev JY:List FQ.C:=[⟨[Qa,Xo,Qdm,Qll,Qax,Vd],[1,2,1,1,(-3),1]⟩]
private theorem J5:FQ.allOk 6 JY=true:=by decide +kernel
private abbrev JZ:List FQ.C:=[⟨[QY9,Qc3,WPY,QT5,.eq QJW QhR,.le Qhe WQ2,ZH,QnH],[(-9),10,12,(-6),1,10,(-6),2]⟩,⟨[QY9,Qc3,WPY,QT5,.eq QJW Qrh,ZH,QnH,W1x],[(-7),10,12,(-6),1,(-6),2,10]⟩]
private theorem JH:FQ.allOk 7 JZ=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDCE:Rules53 .g 32 ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hX
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩;linarith only[h.q.hi,h.bi,D,A,un,yn,F,h.cz,ezr,erz,kz,l,x,y,B];linarith only[lev,h.q.hi,h.bi,D,A,un,yn,F,h.cz,I,J,ezr,erz,t,y,B];linarith only[lev,h.bi,h.q.hv.2,D,A,uv,yn,F,h.cz,I,J,ezr,erz,t,y,B];linarith only[lev,h.bi,h.q.hv.2,D,A,uv,yn,F,h.cz,I,J,ezr,erz,t,y,B];linarith only[lev,h.q.hi,h.bi,h.q.he.2,A,yn,F,h.cz,I,J,ez,ezr,kz,kwz,t,y]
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
  ·rcases hf with s0|s0;linarith only[lev,J,N,h.q.hK,B,K,A,un,uv,yn,h.q.hc,M,D,I,hg,y,s0];linarith only[lev,F,J,h.q.ha,B,K,A,un,uv,yn,h.q.hc,M,D,I,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x;rcases hf with s0|s0;linarith only[lev,F,J,N,K,A,uv,yn,cm,M,D,her,t,y,x,h.oddLimit,s0];obtain s1|s1:=h.byR74 17;linarith only[lev,F,N,B,K,A,un,av,yn,h.q.hc,M,D,hg,t,y,x,s0,s1];linarith only[lev,F,J,B,K,A,un,uv,av,yn,cm,M,D,t,y,x,s0,s1];linarith only[lev,F,J,B,K,A,un,uv,yn,cm,M,D,I,gr,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,F,J,B,K,A,un,uv,yn,cm,M,I,ef,gr,her,y2,l]
   ·linarith only[lev,F,J,B,K,A,un,uv,yn,cm,M,D,I,gr,her,z3,y]
  ·linarith only[lev,F,J,B,K,A,un,uv,yn,cm,M,D,I,ef,gr,her,y]
  ·linarith only[lev,F,J,N,K,A,uv,yn,cm,M,D,I,ef,gr,her,t,y]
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
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;linarith only[lev,D,I,F,Q,B,J,A,uv,yn,N,K,hg,hs,lmu,xmu,t,y,s0];linarith only[lev,I,F,B,J,A,un,uv,yn,N,K,hg,hs,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,D,I,Q,B,J,A,uv,ue,yn,N,K,hs,rv,xmu,t,l,y,s0];linarith only[lev,D,I,F,B,J,A,uv,yn,N,K,hg,hs,xmu,t,l,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,D,I,Q,B,J,A,uv,ue,yn,cm,K,hs,rv,lmu,x,y,g,s0];linarith only[lev,D,I,F,B,J,A,uv,yn,N,K,hg,hs,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,re,J,ut,ue,yn,cm,K,ie,hk,rv,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     obtain s1|s1:=h.byR74 0;exact jLb fun O=>FQ.f2 JC 0 B s07 s1;linarith only[lev,D,I,J,A,un,uv,yn,cm,K,hs,rv,l,x,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,I,F,Q,B,J,A,un,uv,yn,N,K,h.q.hL,h.q.hX,hg,hs,rv,y,s0];linarith only[lev,D,I,B,J,A,un,uv,yn,cm,K,hs,rv,hX,lmu,g,y,s0]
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
  have V:=h.ubv
  have W:=h.q.ha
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
   ·linarith only[lev,R,K,A,Q,I,uv,ay,M,J,hg,high.eq,hw,la,y,t,l,x]
   ·linarith only[lev,R,K,A,Q,I,uv,ay,M,J,B,hg,high.eq,hw,la,y,t,x]
   ·linarith only[lev,R,K,A,Q,I,uv,ay,M,J,D,hg,high.eq,hw,la,y,t,l]
   ·obtain s0|s0:=ubS U (by decide) 13
    ·linarith only[lev,R,K,A,Q,ut,av,yn,M,J,B,D,hg,high.eq,la,y,t,s0]
    ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
     ·rcases h.fix with s2|⟨s2,s21,s22⟩;exact jLb fun O=>FQ.f1 JA 0 s1 s2;linarith only[lev,R,A,Q,av,yn,M,J,B,D,hg,high.eq,la,y,t,s0,s1,s21]
     ·obtain s2|s2:=ubS U (by decide) 14
      ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only[lev,R,Q,ut,av,yn,M,J,B,D,hg,high.eq,la,y,t,s0,s1,s3]
       ·have s36:1≤e:=by have:=F;omega
        exact jLb fun O=>FQ.f7 JH 0 lev A hg high.eq t s2 s31 s33
      ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only[lev,F,R,Q,I,uv,yn,M,J,B,D,ie,high.eq,la,y,t,s2,s3]
       ·have s36:1≤e:=by have:=F;omega
        linarith only[lev,F,I,un,uv,ay,cm,J,B,D,ie,high.eq,la,g,y,t,s2,s31]
     ·linarith only[lev,R,K,A,Q,I,uv,ay,M,J,B,D,hg,high.eq,la,y,t,s12]
     ·linarith only[lev,R,Q,I,uv,yn,M,J,B,D,hg,ie,high.eq,la,y,t,s0,s11]
     ·linarith only[lev,R,Q,I,uv,yn,M,J,B,D,hg,ie,high.eq,la,y,t,s0,s11]
   ·linarith only[lev,R,K,A,Q,I,un,uv,ay,M,J,hg,high.eq,la,y,t,l,x]
   ·obtain s0|s0:=ubS U (by decide) 10
    ·linarith only[lev,R,K,W,A,Q,ut,av,yn,M,J,B,hg,high.eq,y,t,x,s0]
    ·obtain s1|s1:=step53 e 0
     ·linarith only[lev,F,R,Q,I,av,yn,M,J,B,hg,ie,high.eq,la,y,t,x,s1]
     ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases V high with ⟨s3,s31⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33,s34⟩|⟨s3,s31,s32,s33,s34⟩;rcases h.uCases with s4|⟨s40,s41,s42,s43,s44⟩;linarith only[lev,F,R,Q,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s2,s3,s4];linarith only[lev,F,N,A,Q,uv,ay,M,J,B,high.eq,y,t,x,s0,s2,s3,s42];linarith only[lev,F,R,Q,ut,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s2,s3];linarith only[lev,F,R,Q,ut,yn,M,J,B,high.eq,la,y,t,x,s0,s2,s3,s32];linarith only[lev,Q,ut,av,yn,M,J,B,hg,high.eq,la,y,t,x,s0,s1,s2,s31];linarith only[lev,Q,ut,av,yn,M,J,B,hg,high.eq,la,y,t,x,s0,s1,s2,s31]
      ·have s26:1≤e:=by have:=F;omega
       obtain s3|s3:=ubS U (by decide) 11;exact jLb fun O=>FQ.f7 JH 1 lev A hg high.eq t s21 s23 s3;linarith only[lev,F,Q,I,un,uv,ay,cm,J,B,ie,la,g,y,t,x,s21,s3]
   ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩;exact jLb fun O=>FQ.f1 JA 0 s0 s1;linarith only[lev,N,K,A,av,yn,cm,J,D,high.eq,high.w2,lm,g,y,t,l,s0,s11]
    ·obtain s1|s1:=step53 b 0
     ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only[lev,N,ut,av,yn,cm,J,D,high.eq,high.w2,g,y,t,l,s01,s02,s1,s2]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[lev,F,N,A,ut,ay,cm,J,D,high.eq,high.w2,g,y,t,l,s2,s21,s25]
     ·linarith only[lev,N,K,ut,av,yn,cm,J,D,high.eq,high.w2,g,y,t,l,s0,s02,s1]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,N,A,ut,av,yn,cm,J,D,high.eq,high.w2,lm,g,y,t,l,s0,s1]
     ·have s16:1≤e:=by have:=F;omega
      linarith only[lev,F,N,A,ut,ay,cm,J,D,high.eq,high.w2,g,y,t,l,s1,s11,s15]
    ·linarith only[lev,F,N,ut,ay,cm,J,D,ie,high.eq,lm,g,y,t,l,s0,s01,s02]
    ·linarith only[lev,F,N,ut,ay,cm,J,D,ie,high.eq,lm,g,y,t,l,s0,s01,s02]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·rcases h.fix with s1|⟨s1,s11,s12⟩;exact jLb fun O=>FQ.f1 JA 0 s0 s1;linarith only[lev,N,K,A,av,yn,cm,J,B,D,high.eq,high.w2,lm,g,y7,eq7,s0,s11]
     ·linarith only[lev,F,N,A,ut,uv,ay,cm,J,B,D,high.eq,high.w2,g,y7,eq7,s0,s02]
     ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·linarith only[lev,N,A,ut,av,yn,cm,J,B,D,high.eq,high.w2,lm,g,y7,eq7,s0,s1]
      ·have s16:1≤e:=by have:=F;omega
       linarith only[lev,F,N,A,ut,ay,cm,J,B,D,high.eq,high.w2,g,y7,eq7,s1,s11,s15]
     ·linarith only[lev,N,ut,ay,cm,J,B,D,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s02]
     ·linarith only[lev,N,ut,ay,cm,J,B,D,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s02]
    ·linarith only[lev,F,N,A,I,un,uv,ay,cm,J,B,D,high.eq,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,F,R,K,A,Q,I,uv,ay,J,B,D,high.eq,la,g,cg,y,s0]
   ·linarith only[lev,F,R,K,A,Q,I,uv,ay,J,D,high.eq,la,g,cg,y,s0,s02]
   ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩;exact jLb fun O=>FQ.f1 JA 0 s1 s2;obtain s3|s3:=ubS U (by decide) 20;linarith only[lev,N,K,W,A,av,yn,J,B,D,high.w2,high.w5,lm,cg,y,s0,s1,s3];obtain s4|s4:=step53 e 0;linarith only[lev,N,av,ay,J,B,D,ie,high.eq,high.w2,lm,g,cg,y,s0,s1,s21,s4];rcases h.uCases with s5|⟨s50,s51,s52,s53,s54⟩;linarith only[lev,N,av,yn,J,B,D,high.eq,high.w2,lm,g,cg,y,s0,s1,s21,s3,s5];linarith only[lev,N,K,uv,ay,J,B,D,high.eq,high.w5,lm,g,cg,y,s0,s1,s21,s52]
    ·obtain s2|s2:=ubS U (by decide) 20
     ·linarith only[lev,N,K,W,I,av,yn,J,B,D,high.eq,high.w2,lm,cg,y,s0,s12,s2]
     ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·obtain s4|s4:=step53 e 0;linarith only[lev,F,N,ut,yn,J,B,D,high.eq,high.w2,g,cg,y,s0,s1,s11,s3,s4];linarith only[lev,N,ut,av,yn,J,B,D,ie,high.eq,g,cg,y,s0,s12,s2,s3,s4]
      ·have s36:1≤e:=by have:=F;omega
       obtain s4|s4:=ubS U (by decide) 21;linarith only[lev,N,K,ut,av,yn,J,B,D,high.w2,g,cg,y,s0,s12,s3,s31,s4];linarith only[lev,F,N,ut,uv,ay,J,B,D,high.eq,high.w2,g,cg,y,s0,s31,s35,s4]
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·obtain s3|s3:=ubS U (by decide) 20;linarith only[lev,N,K,W,A,ut,av,yn,J,B,D,high.w2,high.w5,lm,cg,y,s0,s3];linarith only[lev,N,ut,av,yn,J,B,D,high.eq,lm,g,cg,y,s0,s1,s11,s2,s3]
     ·have s26:1≤e:=by have:=F;omega
      exact jLb fun O=>FQ.f6 J5 0 F A high.w2 s12 s2 s21
    ·linarith only[lev,F,N,ut,ay,J,B,D,ie,high.eq,lm,g,cg,y,s0,s1,s11,s12]
    ·linarith only[lev,F,N,ut,ay,J,B,D,ie,high.eq,lm,g,cg,y,s0,s1,s11,s12]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,F,R,K,A,Q,I,uv,ay,J,B,D,high.eq,la,g,cg,y,s0]
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,A,Q,ut,uv,av,yn,J,high.eq,high.w2,lm,la,cg,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=F;omega
     linarith only[lev,F,N,A,ut,ay,cm,J,high.eq,high.w2,la,g,y,s0,s02,s03,s11,s15]
   ·linarith only[lev,F,N,A,Q,ut,uv,ay,cm,J,B,D,high.eq,high.w2,lm,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,F,R,A,Q,I,uv,ay,J,B,D,high.eq,hw,high.w2,la,g,cg,y]
