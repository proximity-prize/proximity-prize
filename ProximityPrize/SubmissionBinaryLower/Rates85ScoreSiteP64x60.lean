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
private abbrev YD:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩]
private theorem YC:FQ.allOk 2 YD=true:=by decide +kernel
private abbrev YE:List FQ.C:=[⟨[Qk,Xo,XFL,Zh,Qdx,Vca],[4,2,1,3,3,2]⟩]
private theorem YR:FQ.allOk 5 YE=true:=by decide +kernel
private abbrev YJ:List FQ.C:=[⟨[Qqc,Qc3,WqF,WpA,.le W2c WkY,.le Qhe Qkb,QA6,QnH],[(-10),10,12,1,6,10,(-6),2]⟩,⟨[Qqc,Qc3,WqF,Zdi,WpB,WFH,QA6,QnH],[(-7),10,12,(-6),1,10,(-6),2]⟩,⟨[Q2g,Qc3,QUs,.ge (.mul 2 XMd) XIt,.eq QW Qhn,Zh,XFx,.le Qhe Qkx],[(-12),5,3,1,(-4),3,3,6]⟩]
private theorem YB:FQ.allOk 7 YJ=true:=by decide +kernel
private abbrev YK:List FQ.C:=[⟨[QuH,Xe,Xo,QGc,Qdm,WaE,Qax,QRw,Qqn],[(-2),1,3,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem YS:FQ.allOk 8 YK=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
section
theorem uAH6 {P:ℤ} (hp:128≤P):Rules53 .p P ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.he.2
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.q.hv.1
  have N:=h.so
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩;linarith only[K,M,re,h.q.hs,N,A,uk,D,Q,erz,t,l,x,y,B];linarith only[lev,K,M,re,h.q.hs,N,A,uk,D,erz,t,l,x,qz,y,B];linarith only[lev,K,M,h.q.hr,h.q.he.1,A,ut,ya,D,Q,I,J,erz,ar,t,y,B];linarith only[lev,K,h.q.hK,F,re,N,A,ue,D,I,J,erz,t,qz,y,B];linarith only[lev,K,h.q.hK,F,re,N,A,ue,D,Q,I,J,erz,t,y,B];linarith only[lev,K,F,N,A,ue,D,Q,I,ez,kz,kwz,t,x,y,B];linarith only[lev,K,F,N,A,ue,D,I,J,ez,kz,kwz,t,qz,y,B];linarith only[lev,K,F,N,A,D,Q,I,J,ez,ezr,kz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.cz
  have N:=h.bi
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩;rcases hf with s0|s0;linarith only[lev,F,D,Q,A,un,uv,J,M,K,I,ef,her,t,y,B,s0];linarith only[lev,F,N,D,Q,A,un,uv,ya,cm,M,K,I,ef,her,y,B,s0];rcases hf with s0|s0;linarith only[lev,D,Q,A,un,uv,J,M,K,I,hg,ef,her,j,y,B,s0];linarith only[lev,F,N,h.q.hv.2,D,A,uv,ya,J,M,K,I,ef,her,j,y,B,s0];rcases hf with s0|s0;linarith only[lev,N,D,Q,A,un,uv,J,M,I,hg,ef,her,l,y,B,s0];linarith only[lev,F,N,h.q.hv.2,D,A,uv,ya,J,M,I,ef,her,t,l,y,B,s0];rcases hf with s0|s0;linarith only[lev,N,D,Q,A,un,uv,J,M,K,I,hg,ef,her,y,B,s0];linarith only[lev,F,N,D,A,un,uv,ya,J,M,K,I,hw,ef,her,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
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
   ·rcases nu with s0|s0;linarith only[lev,F,I,h.q.ha,D,J,A,un,ue,ya,K,N,hg,hs,lmu,xmu,t,y,s0];linarith only[lev,I,D,J,A,un,uv,K,N,hg,hs,rv,lmu,xmu,t,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,D,re,J,A,ue,ya,K,N,hg,hs,rv,xmu,t,l,y,s0];linarith only[lev,F,I,h.q.hv.2,D,J,A,uv,K,N,hg,hs,xmu,t,l,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,D,re,J,A,ue,ya,cm,N,hs,rv,lmu,xmu,x,y,g,s0];linarith only[lev,F,I,h.q.hv.2,D,J,A,uv,K,N,hg,hs,lmu,xmu,t,y,B,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,D,re,J,A,un,ue,cm,N,hs,l,x,y,g,B,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,N,hs,rv,l,x,y,g,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,F,I,h.q.ha,D,J,A,ue,ya,K,N,h.q.hL,hg,hs,rv,hX,y,B,s0];linarith only[lev,F,I,D,J,A,un,uv,cm,N,hs,rv,lmu,xmu,g,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
  have Q:=h.bi
  have R:=h.vCases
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
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,J,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,J,F,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,J,hg,high.eq,lm,la,y,t,x]
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,D,Q,h.q.ha,B,A,av,ya,cm,I,F,high.eq,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,Q,B,A,ut,ya,cm,I,F,high.eq,high.w2,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,D,Q,h.q.ha,B,A,av,ya,cm,I,J,F,high.eq,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=D;omega
      linarith only[lev,D,Q,B,A,ut,ya,cm,I,J,F,high.eq,high.w2,g,y7,eq7,s0,s01]
    ·linarith only[lev,D,Q,B,A,un,uv,ya,cm,I,J,F,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0;linarith only[lev,D,N,B,K,A,uv,ya,I,J,F,high.eq,lm,la,g,cg,y,s0];linarith only[lev,D,N,B,K,A,uv,ya,I,F,high.eq,lm,la,g,cg,y,s0,s02];linarith only[lev,D,Q,B,A,un,uv,ya,I,J,F,high.eq,high.w2,high.w5,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,N,B,K,A,uv,ya,I,J,F,high.eq,lm,la,g,cg,y,s0]
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,D,Q,B,A,ut,ya,cm,I,high.eq,lm,la,g,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,B,A,ut,ya,I,high.eq,high.w2,la,g,cg,y,s0,s02,s03,s11,s13]
   ·linarith only[lev,D,Q,h.q.hv.2,B,A,uv,ya,cm,I,J,F,high.w2,high.w5,lm,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,Q,B,K,A,uv,ya,cm,I,J,F,high.w2,high.w5,lm,la,cg,y]
end
section
theorem uDNm:Rules53 .p 64 ⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hL
  have F:=h.bi
  have I:=h.so
  have J:=h.q.hX
  have K:=h.q.hv.2
  have M:=h.cz
  have N:=h.q.he.2
  have Q:=h.q.hr
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·obtain s0|s0:=step53 e 0;obtain s1|s1:=step53 w 0;linarith only[F,re,I,A,un,B,M,ezr,erz,l,x,y,s0,s1];linarith only[F,re,I,A,B,M,ez,ezr,erz,t,l,x,y,s1];linarith only[F,re,I,A,B,M,ez,ezr,erz,t,l,x,y,s0]
  ·linarith only[lev,F,Q,re,I,A,B,ez,ezr,erz,kz,l,x,qz,y]
  ·linarith only[lev,F,K,Q,h.q.he.1,A,ut,B,M,D,J,ezr,erz,t,y]
  ·linarith only[lev,F,K,re,I,A,B,D,J,ez,ezr,erz,kz,qz,y]
  ·linarith only[lev,F,K,Q,h.q.he.1,I,A,B,M,D,J,ezr,erz,t,y]
  ·linarith only[lev,F,N,I,A,B,M,D,ez,ezr,kz,kwz,t,x,y]
  ·linarith only[lev,F,K,re,I,A,B,D,J,ez,ezr,erz,kz,qz,y]
  ·obtain s0|s0:=h.byR74 15
   ·linarith only[lev,F,N,I,A,ut,B,M,D,J,ez,kwz,t,y,s0]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,F,N,I,A,uv,B,M,D,J,ez,kz,y,s0,s1]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,F,A,ut,uv,B,M,D,J,ez,kz,t,y,s0,s16]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.oddLimit
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.bi
  have K:=h.cz
  have M:=h.so
  have N:=h.q.ha
  have Q:=h.q.hi
  have R:=h.q.hL
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0;linarith only[lev,J,B,h.q.hK,M,A,un,uv,yn,I,K,R,F,her,y,D,s0];linarith only[lev,J,B,N,M,A,un,uv,yn,I,K,R,F,her,t,y,D,s0]
  ·rcases hf with s0|s0;linarith only[lev,J,B,M,A,un,uv,yn,I,K,R,F,her,j,y,D,s0];linarith only[lev,Q,J,B,N,M,A,uv,yn,I,K,R,F,her,j,y,D,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,J,B,M,A,un,uv,yn,I,K,F,her,t,l,y,D,s0]
   ·obtain s1|s1:=h.byR74 32
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,J,M,A,ut,I,cm,K,F,ie,ef,gr,her,l,y,s2]
     ·have s26:1≤e:=by have:=Q;omega
      exact jLb fun O=>FQ.f7 YB 0 lev h.q.he.2 hg t s0 s1 s21 s23
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩;linarith only[lev,Q,J,B,M,A,uv,cm,K,F,ie,t,l,y,s1,s2];linarith only[lev,J,B,N,M,A,un,uv,K,F,ie,t,l,y,s0,s1,s21];linarith only[lev,Q,J,B,N,M,A,uv,K,F,ie,t,l,y,s0,s1,s21];linarith only[lev,Q,J,B,N,M,A,uv,K,F,ie,t,l,y,s0,s1,s21]
  ·linarith only[lev,Q,J,B,A,uv,cm,K,R,F,hw,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.bi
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
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;linarith only[lev,I,B,N,D,J,A,uv,F,K,hg,hs,rv,lmu,xmu,t,y,s0];linarith only[lev,I,B,D,J,A,un,uv,F,K,hg,hs,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,I,B,N,D,J,A,uv,F,K,hg,hs,rv,xmu,t,l,y,s0];linarith only[lev,I,B,D,J,A,uv,F,K,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,I,B,N,D,re,J,A,uv,cm,K,hs,rv,lmu,xmu,y,g,s0];linarith only[lev,I,B,D,re,J,A,uv,F,K,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,re,J,A,ut,cm,K,ie,hk,rv,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     obtain s1|s1:=h.byR74 0;exact jLb fun O=>FQ.f2 YC 0 D s07 s1;linarith only[lev,I,B,J,A,un,uv,cm,K,hs,rv,l,x,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,I,B,N,D,J,A,uv,F,K,h.q.hL,h.q.hX,hg,hs,rv,y,h.limit,s0];linarith only[lev,I,B,D,re,J,A,uv,F,K,hs,rv,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.q.hX
  have M:=h.so
  have N:=h.q.hc
  have Q:=h.q.hi
  have R:=h.q.hp
  have S:=h.vCases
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
   ·linarith only[lev,I,B,M,A,uv,N,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,I,B,M,A,uv,N,J,F,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,h.q.hv.1,B,M,A,ut,N,J,K,hg,ie,high.eq,hw,la,y,t,l]
   ·linarith only[lev,Q,I,B,M,A,uv,N,J,F,K,hg,ie,high.eq,la,y,t]
   ·obtain s0|s0:=ubS R (by decide) 25
    ·linarith only[lev,I,B,D,A,ut,av,N,J,hg,high.eq,la,y,t,l,x,s0]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,I,M,A,uv,N,J,hg,ie,high.eq,la,y,t,l,x,s0,s1]
     ·have s16:1≤e:=by have:=Q;omega
      linarith only[lev,Q,I,A,un,uv,cm,J,ie,high.eq,g,y,t,l,x,s0,s11]
   ·obtain s0|s0:=ubS R (by decide) 22
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,I,B,M,A,ut,N,J,F,hg,ie,high.eq,la,y,t,x,s1]
     ·have s16:1≤e:=by have:=Q;omega
      linarith only[lev,I,B,D,A,ut,N,J,F,hg,high.eq,la,y,t,x,s0,s11]
    ·linarith only[lev,Q,I,B,M,A,uv,cm,J,F,ie,g,y,t,x,s0]
   ·linarith only[lev,I,B,D,A,un,uv,cm,J,K,high.w2,high.w5,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·obtain s1|s1:=ubS R (by decide) 20;linarith only[lev,I,B,h.q.ha,D,A,ut,cm,J,F,K,high.w5,lm,g,y7,eq7,s1];obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 e 0;linarith only[lev,I,A,ut,cm,J,F,K,ie,high.eq,high.w2,lm,g,y7,eq7,s0,s3];obtain s4|s4:=step53 i 0;linarith only[lev,I,A,ut,cm,J,F,K,high.eq,lm,g,y7,eq7,s0,s1,s3,s4];linarith only[lev,I,A,ut,ay,cm,J,F,K,ie,high.eq,g,y7,eq7,s0,s1,s2,s4];obtain s3|s3:=ubS R (by decide) 21;linarith only[lev,I,B,D,A,ut,ya,cm,J,F,K,high.eq,lm,y7,eq7,s0,s2,s3];linarith only[lev,I,A,ut,cm,J,F,K,ie,high.w2,high.w5,g,y7,eq7,s0,s3]
     ·have s06:1≤e:=by have:=Q;omega
      obtain s1|s1:=ubS R (by decide) 21;exact jLb fun O=>FQ.f8 YS 0 lev B D high.eq high.w2 g s0 s01 s1;linarith only[lev,I,A,ut,cm,J,F,K,ie,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1]
    ·linarith only[lev,I,B,D,A,un,uv,cm,J,F,K,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0;linarith only[lev,I,B,D,M,A,uv,J,F,K,high.eq,high.w2,la,g,cg,y,s0];linarith only[lev,I,B,D,M,A,uv,J,K,high.eq,high.w2,la,g,cg,y,s0,s02];linarith only[lev,I,B,D,M,A,uv,J,F,K,high.w2,high.w5,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,Q,I,B,M,A,uv,J,F,K,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·obtain s2|s2:=ubS R (by decide) 63;linarith only[lev,I,B,D,A,av,J,high.eq,high.w2,lm,la,g,cg,y,s02,s03,s2];linarith only[lev,I,M,A,ut,cm,J,ie,high.eq,lm,la,y,s0,s02,s03,s1,s2]
    ·have s16:1≤e:=by have:=Q;omega
     obtain s2|s2:=ubS R (by decide) 64;linarith only[lev,I,D,A,ut,cm,J,high.eq,high.w2,y,s0,s02,s03,s1,s11,s13,s2];linarith only[lev,I,M,A,un,uv,cm,J,ie,high.eq,high.w2,la,g,y,s02,s03,s2]
   ·linarith only[lev,I,B,D,M,A,ut,cm,J,F,K,high.w2,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,I,B,D,M,A,uv,cm,J,F,K,high.eq,high.w2,lm,la,cg,y]
theorem uDNn:Rules53 .p 64 ⟨318909531,204880126,-321993049,82544294,125419409,-153391497,-76910391,-24254499,10101325,0,0,5000000000,-38959972,20,1255291,4726359,3293293⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.q.he.2
  have N:=h.cz
  have Q:=h.so
  have R:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·obtain s0|s0:=step53 e 0
   ·obtain s1|s1:=step53 w 0
    ·rcases R with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[I,re,Q,A,D,N,ezr,erz,kz,l,x,y,B,s0,s2]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[I,A,un,ya,D,N,ezr,erz,kz,l,x,y,B,s0,s21,s27]
    ·linarith only[F,I,Q,A,uv,D,N,ez,erz,l,x,y,B,s0,s1]
   ·linarith only[F,I,A,un,D,N,ez,ezr,erz,t,l,x,y,B,s0]
  ·obtain s0|s0:=step53 e 0
   ·obtain s1|s1:=step53 w 0
    ·rcases R with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,I,re,Q,A,D,ezr,erz,kwz,l,x,qz,y,B,s0,s2]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[lev,I,A,un,ya,D,ezr,erz,kz,l,x,qz,y,B,s0,s21,s27]
    ·linarith only[lev,F,I,Q,A,uv,D,ez,erz,l,x,qz,y,B,s0,s1]
   ·linarith only[lev,F,I,A,un,D,ez,ezr,erz,t,l,x,qz,y,B,s0]
  ·linarith only[lev,I,h.q.hv.2,h.q.he.1,A,un,uv,yn,D,N,J,K,erz,t,y,B]
  ·linarith only[lev,F,I,A,D,J,K,ez,ezr,erz,kz,kwz,t,qz,y,B]
  ·linarith only[lev,F,I,A,D,N,J,K,ez,ezr,erz,kz,kwz,t,y,B]
  ·linarith only[lev,F,I,M,A,ue,D,N,J,ez,kz,t,x,y,B]
  ·linarith only[lev,F,I,M,A,ue,D,J,K,ez,kz,t,qz,y,B]
  ·obtain s0|s0:=h.byR74 15
   ·linarith only[lev,I,M,Q,A,ut,D,N,J,K,ez,kwz,t,y,B,s0]
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·obtain s2|s2:=step53 w 0;linarith only[lev,F,I,Q,A,ut,D,N,J,K,ez,y,B,s0,s1,s2];linarith only[lev,F,I,M,Q,A,ut,D,N,J,K,ez,t,y,B,s2]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,F,I,Q,A,uv,ya,D,N,J,K,ez,erz,kz,y,s0,s11]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.bi
  have N:=h.cz
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩;rcases hf with s0|s0;linarith only[lev,M,D,Q,A,un,uv,J,N,K,I,hg,her,t,y,B,s0];linarith only[lev,F,M,D,Q,A,un,uv,ya,cm,N,K,I,ef,her,y,B,s0];rcases hf with s0|s0;linarith only[lev,M,D,Q,A,un,uv,J,N,K,I,hg,her,j,y,B,s0];linarith only[lev,F,M,h.q.hv.2,D,A,uv,ya,J,N,K,I,ef,her,j,y,B,s0];rcases hf with s0|s0;linarith only[lev,M,D,Q,A,un,uv,J,N,I,hg,ef,her,l,y,B,s0];linarith only[lev,F,M,h.q.hv.2,D,A,uv,ya,J,N,I,ef,her,t,l,y,B,s0];rcases hf with s0|s0;linarith only[lev,M,D,Q,A,un,uv,J,N,K,I,hg,ef,her,y,B,s0];linarith only[lev,F,M,D,A,un,uv,ya,J,N,K,I,hw,ef,her,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.oddLimit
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
   ·rcases nu with s0|s0;linarith only[lev,F,I,h.q.ha,B,J,A,ue,ya,N,K,hg,hs,rv,lmu,xmu,t,y,s0];linarith only[lev,I,Q,B,J,A,un,uv,N,K,hg,hs,lmu,xmu,t,y,D,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,B,re,J,A,ue,ya,N,K,hg,hs,rv,xmu,t,l,y,s0];linarith only[lev,F,I,Q,B,J,A,uv,N,K,hg,hs,xmu,t,l,y,D,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,B,re,J,A,ue,ya,cm,K,hs,rv,lmu,xmu,y,g,D,s0];linarith only[lev,F,I,Q,B,J,A,uv,N,K,hg,hs,lmu,xmu,t,y,D,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 i 0;obtain s2|s2:=step53 w 0;linarith only[lev,I,re,J,A,un,ue,cm,K,hk,l,x,y,g,D,s0,s2];obtain s3|s3:=h.byR74 0;exact jLb fun O=>FQ.f5 YR 0 h.q.hv.1 B hs s1 s2 s3;linarith only[lev,F,I,B,J,A,ue,cm,K,hs,l,x,y,g,D,s0,s3];obtain s2|s2:=step53 w 1;linarith only[lev,I,re,A,ut,cm,K,ie,hk,l,x,y,g,D,s0,s1,s2];linarith only[lev,I,Q,B,J,A,ut,cm,K,hk,l,x,y,g,D,s0,s2]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     obtain s1|s1:=h.byR74 0;exact jLb fun O=>FQ.f2 YC 0 B s07 s1;linarith only[lev,F,I,B,J,A,un,uv,ya,cm,K,hs,l,x,y,g,s01,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,F,I,h.q.ha,B,J,A,un,ue,ya,N,K,hg,hs,rv,hL,hX,y,s0];linarith only[lev,F,I,B,J,A,un,uv,cm,K,hs,rv,lmu,xmu,g,y,D,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.q.hX
  have M:=h.so
  have N:=h.q.hc
  have Q:=h.vCases
  have R:=h.q.hp
  have S:=h.oddLimit
  have U:=h.q.hv.2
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
   ·linarith only[lev,J,B,M,A,uv,N,F,hg,high.eq,hw,high.w2,la,y,t,l,x,S]
   ·linarith only[lev,D,B,M,A,uv,ya,N,F,I,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,D,J,B,M,A,uv,ya,N,F,K,hg,high.eq,high.w2,la,y,t,l]
   ·linarith only[lev,D,J,U,B,M,A,uv,ya,N,F,I,K,hg,high.eq,la,y,t]
   ·linarith only[lev,D,J,B,M,A,un,uv,ya,N,F,hg,high.eq,la,y,t,l,x]
   ·obtain s0|s0:=ubS R (by decide) 22
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=ubS (ubj a) (by decide) 0;linarith only[lev,D,h.b0,B,A,ut,N,F,I,hg,high.eq,la,y,t,x,s0,s1,s2];linarith only[lev,D,J,B,M,A,ut,ya,N,F,I,hg,high.eq,y,t,x,s1,s2]
     ·have s16:1≤e:=by have:=D;omega
      exact jLb fun O=>FQ.f7 YB 1 lev B hg high.eq t s0 s11 s13
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,J,B,M,A,uv,ya,N,F,I,hg,high.eq,y,t,x,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,B,A,un,uv,ya,cm,F,I,high.eq,la,g,y,t,x,s0,s11]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,D,J,h.q.ha,B,A,av,ya,cm,F,K,high.eq,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,J,B,A,ut,ya,cm,F,K,high.eq,high.w2,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·obtain s1|s1:=ubS R (by decide) 20;linarith only[lev,D,J,B,A,ut,ya,cm,F,I,K,high.w2,high.w5,lm,g,y7,eq7,s1];obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 e 0;linarith only[lev,D,J,A,uv,cm,F,I,K,high.w2,high.w5,g,y7,eq7,s0,s2,s3];obtain s4|s4:=step53 i 0;obtain s5|s5:=step53 a 0;linarith only[lev,D,J,A,ut,cm,F,I,K,high.eq,g,y7,eq7,s0,s1,s2,s3,s5];linarith only[lev,D,J,B,A,ut,cm,F,I,K,high.eq,lm,g,y7,eq7,s0,s2,s5];linarith only[lev,J,B,A,ut,cm,F,I,K,high.eq,lm,g,y7,eq7,s0,s1,s2,s4];obtain s3|s3:=ubS R (by decide) 21;linarith only[lev,J,U,B,A,ut,ya,cm,F,I,K,high.w5,lm,g,y7,eq7,s2,s3];linarith only[lev,D,J,B,A,ut,ya,cm,F,I,K,high.eq,high.w5,g,y7,eq7,s0,s3]
     ·have s06:1≤e:=by have:=D;omega
      linarith only[lev,D,J,B,A,ut,ya,cm,F,I,K,high.eq,high.w2,g,y7,eq7,s0,s01]
    ·linarith only[lev,D,J,B,A,un,uv,ya,cm,F,I,K,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,J,B,M,A,uv,ya,F,I,K,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,D,J,B,M,A,uv,ya,F,K,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,D,J,B,A,ut,ya,F,I,K,high.w2,high.w5,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,J,B,A,ut,ya,F,I,K,high.eq,high.w2,high.w5,g,cg,y,s0,s11]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,J,B,M,A,uv,ya,F,I,K,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·obtain s2|s2:=ubS R (by decide) 63;linarith only[lev,D,J,B,A,ut,ya,F,high.w2,lm,la,g,cg,y,s02,s03,s1,s2];obtain s3|s3:=ubS (ubj a) (by decide) 1;obtain s4|s4:=step53 a 2;obtain s5|s5:=step53 i 0;obtain s6|s6:=ubS (ubj a) (by decide) 0;obtain s7|s7:=step53 e 0;linarith only[lev,D,J,A,uv,F,high.w2,high.w5,lm,la,g,cg,y,s02,s03,s1,s6,s7];linarith only[lev,D,J,A,ut,ay,cm,F,high.eq,g,y,s0,s02,s03,s1,s2,s6,s7];obtain s7|s7:=ubS R (by decide) 64;exact jLb fun O=>FQ.f7 YB 2 lev B ya lm g s5 s6 s7;linarith only[lev,D,J,B,M,A,ut,cm,F,lm,la,y,s0,s02,s03,s1,s3,s7];linarith only[lev,J,B,M,A,ut,ya,F,high.w5,lm,cg,y,s0,s02,s03,s1,s2,s5];linarith only[lev,D,J,B,M,A,ut,F,high.eq,g,cg,y,s0,s02,s03,s1,s3,s4];linarith only[lev,D,J,B,M,A,ut,ya,F,high.eq,g,cg,y,s0,s02,s03,s1,s3]
    ·have s16:1≤e:=by have:=D;omega
     obtain s2|s2:=ubS R (by decide) 64;linarith only[lev,D,J,B,A,ut,ya,F,high.eq,high.w2,cg,y,s0,s02,s03,s1,s11,s2];linarith only[lev,D,J,A,un,uv,ya,cm,F,high.eq,high.w2,la,g,y,s02,s03,s11,s2]
   ·linarith only[lev,D,J,U,B,A,uv,ya,cm,F,I,K,high.eq,high.w2,high.w5,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,J,B,M,A,uv,ya,cm,F,I,K,high.eq,high.w2,lm,la,cg,y]
