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
private abbrev Jv:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem Jp:FQ.allOk 1 Jv=true:=by decide +kernel
private abbrev Jw:List FQ.C:=[⟨[Qtw,Zh,QGC],[1,2,1]⟩]
private theorem Jq:FQ.allOk 2 Jw=true:=by decide +kernel
private abbrev JK:List FQ.C:=[⟨[WjU,Qc3,QGF,WeQ,X95,Vd,QnH,.le Qhe Zx7],[(-9),10,12,(-6),1,(-6),2,10]⟩]
private theorem Jr:FQ.allOk 7 JK=true:=by decide +kernel
private abbrev JL:List FQ.C:=[⟨[ZQE,Qk,Qj,Qc,We,WfM,WeU,XE8,Xdm,Zh,Vce],[(-9),4,8,4,8,12,(-6),2,1,8,10]⟩]
private theorem Jo:FQ.allOk 10 JL=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDCD:Rules53 .g 128 ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩;linarith only[D,h.q.hs,h.so,A,ue,yn,F,K,erz,kz,kwz,l,x,y,B];linarith only[lev,D,h.bi,h.q.hv.1,h.q.he.1,A,ur,yn,F,K,I,J,erz,t,y,B];linarith only[lev,D,h.bi,h.q.he.1,A,ur,yn,F,K,I,J,erz,az,ar,t,y,B];linarith only[lev,D,h.bi,h.so,A,ur,yn,ay,F,K,I,J,erz,az,t,y,B];linarith only[lev,D,h.q.he.2,h.so,A,uv,uk,F,K,I,J,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hL
  have F:=h.q.he.2
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
  have M:=h.q.hv.1
  have N:=h.q.hc
  have Q:=h.q.ha
  have R:=h.q.hX
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0;linarith only[lev,B,h.bi,h.q.hK,F,I,A,un,uv,N,J,D,R,hg,y,s0];linarith only[lev,B,K,M,Q,F,I,ut,av,uk,N,J,D,R,hg,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,B,K,I,A,un,uv,yn,cm,J,D,ef,her,y,x,h.oddLimit,s0]
    ·obtain s1|s1:=h.byR74 69
     ·linarith only[lev,K,M,Q,F,I,ut,av,N,J,D,hg,t,y,x,s0,s1]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases h.bucket hg with s3|⟨s3,s31⟩|⟨s3,s31⟩|⟨s3,s31⟩;obtain s4|s4:=step53 e 0;linarith only[lev,B,K,M,Q,I,ut,av,N,J,D,hg,t,y,x,s0,s4];rcases h.fix with s5|⟨s5,s51,s52⟩;obtain s6|s6:=step53 w 115;linarith only[lev,B,h.bi,Q,A,av,N,J,D,t,y,x,s0,s1,s2,s4,s6];linarith only[lev,K,M,F,I,ut,cm,J,D,t,y,x,s1,s3,s5,s6];rcases h.uCases with s6|⟨s60,s61,s62,s63,s64⟩;obtain s7|s7:=h.byT74 0;exact jLb fun O=>FQ.f2 Jq 0 s5 s6 s7;obtain s8|s8:=step53 a 0;obtain s9|s9:=step53 w 115;linarith only[lev,B,h.bi,Q,av,N,J,D,t,y,x,s0,s1,s2,s4,s7,s9];linarith only[lev,K,M,F,I,cm,J,D,t,y,x,s1,s3,s6,s7,s9];obtain s9|s9:=h.byR74 70;linarith only[lev,K,M,F,I,N,J,D,hg,t,y,x,s0,s6,s7,s8,s9];linarith only[lev,B,K,F,I,av,cm,J,D,t,y,x,s0,s3,s7,s8,s9];linarith only[lev,B,K,M,F,I,ut,av,N,J,D,hg,t,y,x,s0,s62];linarith only[lev,B,K,Q,A,uv,J,D,ef,gr,y,x,s0,s1,s2,s3,s31];linarith only[lev,B,K,Q,A,uv,J,D,ef,gr,y,x,s0,s1,s2,s3,s31];linarith only[lev,B,K,Q,I,A,uv,J,D,ef,gr,y,x,s0,s1,s2,s31]
      ·have s26:1≤e:=by have:=B;omega
       linarith only[lev,B,K,F,I,ut,av,N,J,D,hg,t,y,x,s0,s21,s23]
   ·linarith only[lev,B,K,F,I,A,un,uv,cm,J,D,R,ef,gr,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,B,K,F,I,A,un,uv,cm,J,R,ef,gr,her,y2,l]
   ·linarith only[lev,B,K,F,I,A,uv,ue,cm,J,D,R,gr,her,z3,y]
  ·linarith only[lev,B,K,F,I,A,un,uv,cm,J,D,R,ef,gr,her,y]
  ·linarith only[lev,B,K,h.q.hv.2,I,A,uv,cm,J,D,R,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hc
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩;rcases nu with s0|s0;linarith only[lev,D,I,N,B,J,A,uv,uk,F,K,hg,hs,lmu,xmu,t,y,s0];linarith only[lev,D,I,B,J,A,uv,ue,F,K,hg,hs,lmu,xmu,t,y,s0];rcases nu with s0|s0;linarith only[lev,D,I,N,B,J,A,uv,ue,F,K,hs,rv,xmu,t,l,y,s0];linarith only[lev,D,I,B,J,A,uv,ue,F,K,hg,hs,xmu,t,l,y,s0];rcases nu with s0|s0;linarith only[lev,D,I,N,B,re,J,A,ue,cm,K,hs,rv,lmu,x,y,g,s0];linarith only[lev,D,I,B,J,A,uv,ue,cm,K,hs,rv,lmu,xmu,t,y,s0];linarith only[lev,D,I,J,A,un,ue,yn,cm,K,hs,rv,l,x,y,g,h.oddLimit]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,D,I,h.q.hK,N,B,J,A,uv,F,K,h.q.hL,h.q.hX,hg,hs,rv,y,s0];linarith only[lev,D,I,B,J,A,uv,ue,F,K,hs,rv,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.hi
  have B:=h.q.hX
  have D:=h.q.hL
  have F:=h.q.he.2
  have I:=h.cz
  have J:=h.b0
  have K:=h.bi
  have M:=h.so
  have N:=h.q.hv.1
  have Q:=h.q.hc
  have R:=h.q.ha
  have S:=h.pay.pole.1
  have U:=h.q.hp
  have V:=h.vCases
  have W:=h.ubv
  have y0:=h.q.hs
  have y1:=h.uCases
  have y2:=h.modT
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
   ·linarith only[lev,A,J,F,ut,uv,uk,ue,Q,I,hg,high.eq,la,y,t,l,x]
   ·linarith only[lev,J,N,F,M,ut,av,Q,I,D,hg,high.eq,hw,la,y,t,x]
   ·linarith only[lev,A,J,F,y0,um,ut,av,Q,I,B,hg,high.eq,la,y,t,l]
   ·obtain s0|s0:=ubS U (by decide) 56
    ·linarith only[lev,J,N,R,F,M,ut,av,Q,I,D,B,hg,high.eq,y,t,s0]
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases W high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩;rcases y1 with s3|⟨s30,s31,s32,s33,s34⟩;obtain s4|s4:=step53 e 0;obtain s5|s5:=ubS U (by decide) 57;linarith only[lev,J,N,R,M,av,Q,I,D,B,hg,high.eq,y,t,s2,s4,s5];linarith only[lev,A,J,M,cm,I,D,B,ie,g,y,t,s1,s2,s3,s5];obtain s5|s5:=step53 i 0;obtain s6|s6:=ubS U (by decide) 57;exact jLb fun O=>FQ.f10 Jo 0 lev J N R F hg high.eq la t s5 s6;linarith only[lev,A,J,M,av,cm,I,D,B,high.eq,g,y,t,s1,s2,s4,s6];obtain s6|s6:=ubS y2 (by decide) 0;exact jLb fun O=>FQ.f2 Jq 0 s2 s3 s6;obtain s7|s7:=step53 a 0;linarith only[lev,M,cm,I,D,B,high.eq,g,y,t,s0,s1,s3,s4,s5,s6,s7];obtain s8|s8:=ubS U (by decide) 57;linarith only[lev,J,N,F,M,Q,I,D,B,hg,high.eq,y,t,s3,s6,s7,s8];linarith only[lev,J,y0,M,av,cm,I,D,B,high.eq,la,y,t,s3,s5,s6,s8];linarith only[lev,A,J,N,F,M,ut,av,Q,I,D,B,hg,high.eq,y,t,s32];obtain s3|s3:=step53 e 0;obtain s4|s4:=ubS U (by decide) 57;linarith only[lev,J,N,R,M,ut,av,Q,I,D,B,hg,high.eq,y,t,s3,s4];linarith only[lev,A,J,M,ut,cm,I,D,B,ie,g,y,t,s1,s2,s4];obtain s4|s4:=step53 i 0;obtain s5|s5:=ubS U (by decide) 57;exact jLb fun O=>FQ.f10 Jo 0 lev J N R F hg high.eq la t s4 s5;linarith only[lev,A,J,M,ut,av,cm,I,D,B,high.eq,g,y,t,s1,s3,s5];obtain s5|s5:=step53 a 0;linarith only[lev,M,ut,av,cm,I,D,B,high.eq,g,y,t,s0,s1,s3,s4,s5];obtain s6|s6:=ubS U (by decide) 57;linarith only[lev,J,N,F,M,ut,Q,I,D,B,hg,high.eq,y,t,s2,s5,s6];linarith only[lev,J,y0,M,um,ut,av,cm,I,D,B,high.eq,la,y,t,s4,s6];linarith only[lev,A,J,M,um,ut,av,cm,I,D,B,high.eq,la,y,t,s0,s22];linarith only[lev,A,J,y0,M,ut,av,cm,I,D,B,high.eq,la,y,t,s0,s21];linarith only[lev,A,J,y0,M,ut,av,cm,I,D,B,high.eq,la,y,t,s0,s21]
     ·have s16:1≤e:=by have:=A;omega
      obtain s2|s2:=ubS U (by decide) 57;exact jLb fun O=>FQ.f7 Jr 0 lev F hg high.eq t s11 s13 s2;linarith only[lev,A,J,M,ut,uv,av,cm,I,D,B,high.eq,g,y,t,s16,s2]
   ·linarith only[lev,J,N,F,M,um,ut,Q,I,hg,high.eq,lm,la,y,t,l,x]
   ·rcases V with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=ubS y2 (by decide) 12;obtain s2|s2:=ubS y2 (by decide) 2;obtain s3|s3:=ubS U (by decide) 44;linarith only[lev,J,N,F,M,ut,av,Q,I,D,hg,high.eq,la,y,t,x,s3];linarith only[lev,A,J,M,um,ut,av,cm,I,D,high.eq,lm,la,y,t,x,s3];linarith only[lev,A,J,N,F,M,av,Q,I,D,hg,high.eq,la,y,t,x,s2];linarith only[lev,J,N,F,M,um,av,Q,I,D,hg,high.eq,la,y,t,x,s1]
    ·have s06:1≤e:=by have:=A;omega
     linarith only[lev,A,J,F,ut,av,Q,I,D,hg,high.eq,la,y,t,x,s03,s05]
   ·rcases W high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩;exact jLb fun O=>FQ.f1 Jp 0 s0 s1;obtain s2|s2:=ubS U (by decide) 42;linarith only[lev,K,R,F,av,cm,I,B,high.w2,high.w5,lm,g,y,t,l,s0,s2];rcases y1 with s3|⟨s30,s31,s32,s33,s34⟩;linarith only[lev,A,K,cm,I,B,high.eq,high.w2,lm,g,y,t,l,s0,s11,s2,s3];linarith only[lev,A,K,uv,cm,I,B,high.eq,high.w5,lm,g,y,t,l,s0,s11,s32]
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=step53 e 0;obtain s3|s3:=ubS U (by decide) 42;linarith only[lev,K,R,ut,av,cm,I,B,high.w2,high.w5,lm,g,y,t,l,s02,s3];linarith only[lev,A,K,ut,cm,I,B,high.eq,g,y,t,l,s0,s01,s02,s1,s3];linarith only[lev,A,K,R,S,av,cm,I,B,high.eq,g,y,t,l,s02,s1,s2]
     ·have s16:1≤e:=by have:=A;omega
      linarith only[lev,A,K,ut,av,cm,I,B,high.eq,high.w2,g,y,t,l,s02,s11,s16]
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=ubS U (by decide) 42;linarith only[lev,A,K,R,F,S,av,Q,I,B,high.w2,high.w5,lm,y,t,l,s2];linarith only[lev,A,K,ut,cm,I,B,high.w5,g,y,t,l,s0,s01,s1,s2]
     ·have s16:1≤e:=by have:=A;omega
      linarith only[lev,A,K,F,ut,cm,I,B,high.eq,high.w2,g,y,t,l,s1,s11,s15]
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,A,K,ut,cm,I,B,high.eq,high.w2,lm,g,y,t,l,s0,s01,s1]
     ·have s16:1≤e:=by have:=A;omega
      linarith only[lev,K,ut,cm,I,B,high.w2,high.w5,g,y,t,l,s02,s1,s15,s16]
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,A,K,ut,cm,I,B,high.eq,high.w2,lm,g,y,t,l,s0,s01,s1]
     ·have s16:1≤e:=by have:=A;omega
      linarith only[lev,K,ut,cm,I,B,high.w2,high.w5,g,y,t,l,s02,s1,s15,s16]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases W high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩;rcases h.fix with s1|⟨s1,s11,s12⟩;exact jLb fun O=>FQ.f1 Jp 0 s0 s1;linarith only[lev,A,K,R,F,av,cm,I,D,B,high.eq,lm,g,y7,eq7,s0,s11];linarith only[lev,A,K,R,S,uv,av,cm,I,D,B,high.w2,high.w5,g,y7,eq7,s02];linarith only[lev,A,K,F,ut,cm,I,D,B,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0];linarith only[lev,A,K,ut,av,cm,I,D,B,high.w2,high.w5,lm,g,y7,eq7,s0,s02];linarith only[lev,A,K,ut,av,cm,I,D,B,high.w2,high.w5,lm,g,y7,eq7,s0,s02]
    ·linarith only[lev,A,K,R,F,S,uv,cm,I,D,B,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases W high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1;linarith only[lev,A,J,F,um,ut,uv,I,D,B,high.eq,lm,la,g,cg,y,s1];linarith only[lev,A,J,F,um,ut,uv,I,B,high.eq,lm,la,g,cg,y,s1,s12];rcases h.fix with s2|⟨s2,s21,s22⟩;exact jLb fun O=>FQ.f1 Jp 0 s0 s2;obtain s3|s3:=ubS U (by decide) 84;linarith only[lev,K,R,F,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s0,s1,s3];obtain s4|s4:=step53 e 0;obtain s5|s5:=ubS U (by decide) 85;linarith only[lev,K,R,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s0,s1,s4,s5];linarith only[lev,A,K,av,I,D,B,ie,high.eq,lm,g,cg,y,s0,s1,s21,s5];rcases y1 with s5|⟨s50,s51,s52,s53,s54⟩;obtain s6|s6:=ubS y2 (by decide) 0;linarith only[lev,A,K,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s0,s1,s21,s6];obtain s7|s7:=step53 a 0;linarith only[lev,A,K,av,I,D,B,high.eq,g,cg,y,s1,s21,s3,s4,s6,s7];linarith only[lev,A,K,F,I,D,B,high.eq,lm,g,cg,y,s1,s21,s5,s6,s7];linarith only[lev,A,K,uv,I,D,B,high.w2,high.w5,lm,g,cg,y,s0,s1,s21,s52]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,A,J,um,ut,av,I,D,B,high.eq,lm,la,g,cg,y,s02,s1]
    ·linarith only[lev,A,J,M,ut,av,I,B,high.eq,lm,la,g,cg,y,s02,s1,s12]
    ·rcases V with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·obtain s3|s3:=step53 e 0;obtain s4|s4:=ubS U (by decide) 85;linarith only[lev,K,R,ut,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s1,s3,s4];linarith only[lev,A,K,ut,I,D,B,high.eq,high.w5,g,cg,y,s0,s01,s1,s2,s4];linarith only[lev,A,K,R,S,av,I,D,B,high.eq,g,cg,y,s02,s1,s2,s3]
     ·have s26:1≤e:=by have:=A;omega
      linarith only[lev,A,K,ut,av,I,D,B,high.eq,high.w2,g,cg,y,s02,s1,s21,s26]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,A,J,F,um,ut,uv,I,D,B,high.eq,lm,la,g,cg,y,s1]
    ·linarith only[lev,A,J,F,um,ut,uv,I,B,high.eq,lm,la,g,cg,y,s1,s12]
    ·rcases V with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·obtain s3|s3:=ubS U (by decide) 84;linarith only[lev,K,R,F,S,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s1,s3];obtain s4|s4:=step53 e 0;linarith only[lev,A,K,ut,I,D,B,high.w2,high.w5,g,cg,y,s0,s01,s1,s4];obtain s5|s5:=step53 a 0;linarith only[lev,A,K,ut,av,I,D,B,high.eq,g,cg,y,s1,s2,s3,s4,s5];linarith only[lev,A,K,F,ut,I,D,B,high.eq,lm,g,cg,y,s0,s1,s2,s5]
     ·have s26:1≤e:=by have:=A;omega
      linarith only[lev,A,K,F,ut,I,D,B,high.eq,high.w2,g,cg,y,s1,s2,s21,s25]
   ·rcases top with s1|⟨s1,s12⟩|s1;linarith only[lev,A,J,M,ut,av,I,D,B,high.eq,lm,la,g,cg,y,s02,s1];linarith only[lev,A,J,M,ut,av,I,B,high.eq,lm,la,g,cg,y,s02,s1,s12];linarith only[lev,A,K,ut,I,D,B,ie,high.eq,lm,g,cg,y,s0,s01,s02,s1]
   ·rcases top with s1|⟨s1,s12⟩|s1;linarith only[lev,A,J,M,ut,av,I,D,B,high.eq,lm,la,g,cg,y,s02,s1];linarith only[lev,A,J,M,ut,av,I,B,high.eq,lm,la,g,cg,y,s02,s1,s12];linarith only[lev,A,K,ut,I,D,B,ie,high.eq,lm,g,cg,y,s0,s01,s02,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,A,J,F,M,um,ut,I,D,B,high.eq,lm,la,g,cg,y,s0]
   ·rcases W high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩;exact jLb fun O=>FQ.f1 Jp 0 s1 s2;rcases y1 with s3|⟨s30,s31,s32,s33,s34⟩;linarith only[lev,A,J,F,av,I,high.eq,lm,la,g,cg,y,s02,s03,s1,s21,s3];linarith only[lev,A,J,F,M,uv,I,high.w5,lm,g,cg,y,s02,s03,s1,s21,s32]
    ·linarith only[lev,A,J,ut,av,I,high.eq,lm,la,g,cg,y,s0,s02,s03,s1,s12]
    ·rcases V with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,A,J,F,ut,I,high.eq,lm,la,g,cg,y,s0,s02,s03,s1,s2]
     ·have s26:1≤e:=by have:=A;omega
      linarith only[lev,A,J,F,ut,av,I,high.eq,high.w2,la,cg,y,s0,s02,s03,s23,s25]
    ·linarith only[lev,A,J,M,ut,av,I,high.w2,high.w5,lm,la,g,cg,y,s02,s03,s11]
    ·linarith only[lev,A,J,M,ut,av,I,high.w2,high.w5,lm,la,g,cg,y,s02,s03,s11]
   ·linarith only[lev,A,F,ut,uv,av,cm,I,D,B,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,A,J,R,F,S,uv,I,D,B,high.w2,high.w5,lm,la,g,cg,y]
