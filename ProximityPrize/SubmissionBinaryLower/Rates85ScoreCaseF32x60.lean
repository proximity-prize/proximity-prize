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
private abbrev B8:List FQ.C:=[⟨[Vl7,.le Vp Q5,.eq Q5 QI],[(-1),1,1]⟩]
private theorem B1:FQ.allOk 2 B8=true:=by decide +kernel
private abbrev Ug:List FQ.C:=[⟨[QZa,Qc3,.le QF Q3,QRv,.eq QJW QxJ,W1x,ZH,QnH],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem B3:FQ.allOk 7 Ug=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDNe:Rules53 .f 32 ⟨1058394806,690672626,-864746004,139702363,580286906,-243166492,-264625114,-143172484,32878831,0,0,5000000000,-128742713,52025431,18486171,0,1826602⟩:=by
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
  ·linarith only[h.bi,h.q.hr,h.q.he.1,A,un,yn,h.q.hc,h.cz,ezr,erz,kz,l,y,B]
  ·linarith only[lev,h.bi,h.q.hr,h.q.he.1,A,un,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,B]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.q.hi,h.bi,h.q.he.2,A,ue,h.q.hc,h.cz,h.q.hL,ez,kz,low,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.hv.2
  have K:=h.bi
  have M:=h.cz
  have N:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,F,K,A,un,uv,ya,cm,M,I,ef,gr,her,t,y,x,B]
   ·linarith only[lev,F,K,D,h.so,A,un,uv,cm,M,I,her,t,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1;rcases hf with s0|s0;linarith only[lev,F,K,J,D,h.so,A,uv,N,M,I,her,a1,y,B,s0];linarith only[lev,F,K,J,h.q.ha,A,uv,ya,cm,M,I,ef,her,a1,y,B,s0];rcases hf with s0|s0;linarith only[lev,F,K,J,D,A,uv,N,M,hg,ef,a1,l,y,B,s0];linarith only[lev,F,K,J,h.q.ha,A,uv,ya,cm,M,ef,her,a1,l,y,B,s0];rcases hf with s0|s0;linarith only[lev,F,K,D,A,un,uv,N,M,I,hg,hw,ef,y,B,s0];linarith only[lev,F,K,D,A,un,uv,ya,N,M,I,hw,ef,her,y,B,s0]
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
  have R:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;linarith only[lev,F,I,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,t,y,s0];linarith only[lev,I,Q,D,J,A,un,uv,N,K,hg,hs,lmu,t,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,t,y,s0];linarith only[lev,I,Q,D,J,A,un,uv,N,K,hg,hs,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,y,B,s0]
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=step53 w 10;linarith only[lev,I,Q,D,A,ut,N,K,hg,hk,lmu,t,y,B,s0,s1,s2];obtain s3|s3:=h.byR74 7;linarith only[lev,h.q.hv.1,Q,D,J,A,ut,ya,cm,K,hk,l,y,g,h.limit,s2,s3];obtain s4|s4:=step53 w 11;linarith only[lev,F,I,J,A,ut,cm,K,hs,l,y,g,B,s1,s3,s4];linarith only[lev,I,D,J,A,ut,cm,K,hs,l,y,g,B,s1,s3,s4]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[lev,F,I,D,J,A,uv,ya,N,K,hg,hs,rv,lmu,t,y,s0,s11]
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 w 0;linarith only[lev,I,re,J,A,un,ue,cm,K,hs,l,y,g,B,s0,s1];obtain s2|s2:=step53 i 0;linarith only[lev,I,D,re,J,A,ut,cm,K,hk,l,y,g,B,s1,s2];linarith only[lev,I,D,re,J,A,ut,cm,K,hk,l,y,g,B,s0,s2]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hs,rv,l,y,g,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,D,re,J,A,ue,ya,N,K,hs,rv,lmu,g,y,B,s0]
   ·rcases uca nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,F,I,Q,D,J,A,uv,cm,K,hs,lmu,g,y,B,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·exact jLb fun O=>FQ.f2 B1 0 lev g s2
     ·linarith only[lev,F,I,D,J,A,uv,K,hs,rv,g,y,B,s0,s1,s11,s21]
     ·rcases R with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·obtain s4|s4:=step53 w 0;linarith only[lev,I,re,J,A,un,ue,K,hs,y,B,s1,s11,s2,s21,s3,s4];obtain s5|s5:=step53 i 0;linarith only[lev,I,D,re,J,A,ut,K,hk,y,B,s1,s11,s2,s21,s4,s5];linarith only[lev,I,D,re,J,A,ut,K,hk,y,B,s1,s11,s2,s21,s3,s5]
      ·have s36:1≤e:=by have:=F;omega
       have s37:=hv s3
       linarith only[lev,F,I,D,J,A,ue,ya,K,hs,rv,y,s1,s11,s2,s21,s31,s37]
     ·linarith only[lev,F,I,D,J,A,uv,cm,K,hs,rv,y,B,s0,s1,s11,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hc
  have K:=h.oddLimit
  have M:=h.bi
  have N:=h.so
  have Q:=h.q.hv.1
  have R:=h.q.hv.2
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
   ·linarith only[lev,M,B,N,A,uv,J,I,hg,high.eq,hw,high.w2,la,y,t,l,K]
   ·linarith only[lev,M,B,N,A,uv,ya,J,I,F,hg,high.eq,hw,la,y,t,K]
   ·linarith only[lev,D,M,B,N,A,uv,ya,J,I,hg,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,M,B,N,A,uv,ya,J,I,F,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,D,M,B,N,A,uv,ya,J,I,hg,high.w2,lm,la,y,t,l]
   ·obtain s0|s0:=h.byR74 11
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=h.byR74 10;linarith only[lev,h.b0,Q,B,N,A,ut,ya,J,I,F,hg,high.eq,la,y,t,s2];obtain s3|s3:=ubS (ubj a) (by decide) 0;linarith only[lev,D,h.b0,Q,A,ut,ya,J,I,F,hg,high.eq,la,y,t,s2,s3];linarith only[lev,D,M,Q,B,N,A,ut,ya,J,I,F,hg,high.eq,y,t,s3]
     ·have s16:1≤e:=by have:=D;omega
      exact jLb fun O=>FQ.f7 B3 0 lev B hg high.eq t s0 s11 s13
    ·linarith only[lev,D,M,B,N,A,uv,ya,J,I,F,hg,high.eq,high.w2,y,t,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=h.byR74 10;linarith only[lev,M,h.q.ha,B,A,av,ya,J,I,hg,high.eq,high.w2,lm,y,t,l,s1];obtain s2|s2:=ubS (ubj a) (by decide) 1;linarith only[lev,D,M,A,ut,ya,cm,I,high.eq,lm,g,y,t,l,s0,s1,s2];linarith only[lev,D,M,B,A,ut,ya,cm,I,high.w5,lm,g,y,t,l,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,M,B,A,ut,ya,cm,I,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,M,R,B,A,uv,ya,cm,I,F,high.eq,high.w2,high.w5,g,y7,eq7]
    ·linarith only[lev,D,M,B,A,un,uv,ya,cm,I,F,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   linarith only[lev,D,M,R,B,N,A,uv,ya,I,F,high.w2,high.w5,lm,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   linarith only[lev,D,M,R,B,N,A,uv,ya,I,F,high.w2,high.w5,lm,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,M,B,N,A,un,uv,ya,cm,I,F,high.w2,high.w5,lm,cg,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
