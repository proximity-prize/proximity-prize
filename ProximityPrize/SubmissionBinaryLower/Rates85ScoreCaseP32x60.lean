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
private abbrev Jc:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QJI,Qmn,QLo],[1,1,1]⟩]
private theorem Ja:FQ.allOk 2 Jc=true:=by decide +kernel
private abbrev Jd:List FQ.C:=[⟨[Qxg,Qc3,WqF,Zdi,WpB,W1x,QA6,QnH],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem Jb:FQ.allOk 7 Jd=true:=by decide +kernel
private abbrev Jf:List FQ.C:=[⟨[QHO,Qk,Qj,Qp,Qg,We,QcZ,W1U,.eq QF (.sub (.add Vc Q8) QW),W0k,W1D],[(-7),2,14,6,6,10,2,12,(-6),1,10]⟩]
private theorem Jo:FQ.allOk 10 Jf=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDNk:Rules53 .p 32 ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hi
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.q.he.2
  have N:=h.so
  have Q:=h.cz
  have R:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[I,K,h.q.hs,N,A,ue,yn,D,Q,erz,kwz,l,x,y,B]
  ·linarith only[lev,I,K,h.q.hs,N,A,ue,yn,D,erz,kwz,l,x,qz,y,B]
  ·linarith only[lev,I,K,h.q.hv.1,R,A,ur,yn,D,Q,F,J,erz,t,y,B]
  ·linarith only[lev,K,h.q.hr,R,N,A,ur,D,F,J,erz,az,ar,t,qz,y,B]
  ·linarith only[lev,K,h.q.hr,R,N,A,ur,D,Q,F,J,erz,az,ar,t,y,B]
  ·linarith only[lev,I,K,M,N,A,ue,D,Q,F,ez,kwz,t,x,y,B]
  ·linarith only[lev,I,K,M,N,A,ue,D,F,J,ez,kwz,t,qz,y,B]
  ·obtain s0|s0:=h.byR74 7
   ·linarith only[lev,K,h.q.hK,M,A,uk,D,Q,F,J,ez,kwz,t,y,B,s0]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases ubV hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·linarith only[lev,I,K,N,A,D,Q,F,J,ezr,erz,y,B,s0,s1,s2]
     ·obtain s3|s3:=step53 w 0;linarith only[lev,I,K,N,A,ut,D,Q,F,J,t,y,B,s0,s1,s3];linarith only[lev,I,K,M,N,A,ut,D,Q,F,J,t,y,B,s0,s3]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,I,K,N,A,uv,ya,D,Q,F,J,kz,t,y,B,s0,s11]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.he.2
  have M:=h.q.hv.2
  have N:=h.bi
  have Q:=h.cz
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩;rcases hf with s0|s0;linarith only[lev,D,N,K,R,A,un,uv,I,Q,J,F,her,t,y,B,s0];linarith only[lev,D,N,h.q.ha,R,A,un,uv,ya,cm,Q,J,F,her,t,y,B,s0];rcases hf with s0|s0;linarith only[lev,D,N,M,K,R,A,uv,I,Q,J,F,hg,j,y,B,s0];linarith only[lev,D,N,M,h.q.ha,R,A,uv,ya,cm,Q,J,F,her,j,y,B,s0];rcases hf with s0|s0;linarith only[lev,D,N,M,K,R,A,uv,I,Q,F,hg,ef,l,y,B,s0];linarith only[lev,D,N,M,h.q.ha,R,A,uv,ya,I,Q,F,her,t,l,y,B,s0];rcases hf with s0|s0;linarith only[lev,D,N,K,R,A,un,uv,I,Q,J,F,hg,ef,y,B,s0];linarith only[lev,D,N,A,un,uv,ya,I,Q,J,F,ie,hw,ef,her,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;linarith only[lev,F,I,h.q.ha,D,h.q.hs,J,A,ue,ya,N,K,hg,hs,lmu,xmu,t,y,s0];linarith only[lev,I,D,J,A,un,uv,N,K,hg,hs,rv,lmu,xmu,t,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,h.q.ha,re,J,A,ue,ya,N,K,hg,hs,lmu,xmu,l,y,B,s0];linarith only[lev,F,I,D,J,A,ue,N,K,hg,hs,rv,xmu,t,l,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,re,J,A,ue,ya,cm,K,hs,rv,lmu,xmu,x,y,g,B,s0];linarith only[lev,F,I,D,J,A,ue,N,K,hg,hs,rv,lmu,xmu,t,y,B,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 i 0;obtain s2|s2:=step53 w 0;linarith only[lev,I,re,J,A,un,ue,cm,K,hs,l,x,y,g,B,s0,s2];linarith only[lev,I,D,re,J,A,un,ue,cm,K,hs,l,x,y,g,B,s2];linarith only[lev,I,D,re,J,A,ue,cm,K,hs,rv,l,x,y,g,B,s1]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,cm,K,hs,rv,l,x,y,g,B,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,F,I,h.q.hK,h.q.ha,D,J,A,un,ue,ya,N,K,h.q.hL,hg,hs,hX,y,s0];linarith only[lev,F,I,D,J,A,un,ue,N,K,hs,rv,lmu,xmu,g,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hX
  have K:=h.so
  have M:=h.q.hc
  have N:=h.bi
  have Q:=h.vCases
  have R:=h.q.hv.1
  have S:=h.oddLimit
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
   ·linarith only[lev,B,D,K,A,ue,ya,M,I,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,B,D,K,A,uv,ya,M,I,F,hg,high.eq,high.w2,lm,la,y,t,x]
   ·linarith only[lev,B,U,D,h.q.hs,K,A,ut,ya,M,I,J,hg,high.eq,la,y,t,l]
   ·linarith only[lev,B,U,D,h.q.hs,K,A,ut,ya,M,I,F,J,hg,high.eq,la,y,t]
   ·linarith only[lev,B,U,R,D,K,A,ut,ya,M,I,hg,high.eq,la,y,t,l,x]
   ·obtain s0|s0:=h.byR74 11
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=h.byR74 10;linarith only[lev,U,R,D,K,A,ut,ya,M,I,F,hg,high.eq,la,y,t,x,s2];obtain s3|s3:=ubS (ubj a) (by decide) 0;linarith only[lev,B,U,R,K,A,ut,M,I,F,hg,high.eq,la,y,t,x,s0,s3];linarith only[lev,B,N,R,D,K,A,ut,ya,M,I,F,hg,high.eq,y,t,x,s3]
     ·have s16:1≤e:=by have:=B;omega
      linarith only[lev,B,U,K,A,ut,ya,M,I,F,hg,high.eq,la,y,t,x,s11,s13]
    ·linarith only[lev,B,N,K,A,uv,ya,M,I,F,high.eq,high.w2,lm,la,y,t,x,s0]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,B,N,A,ut,ya,cm,I,J,ie,high.eq,high.w2,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=B;omega
     linarith only[lev,B,N,D,A,ut,ya,cm,I,J,high.eq,high.w2,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,B,N,A,ut,ya,cm,I,F,J,ie,high.eq,high.w2,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=B;omega
      linarith only[lev,B,N,D,A,ut,ya,cm,I,F,J,high.eq,high.w2,g,y7,eq7,s0,s01]
    ·linarith only[lev,B,N,K,A,un,uv,ya,cm,I,F,J,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,B,N,D,K,A,uv,ya,I,F,J,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,B,N,D,K,A,ut,ya,I,J,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,B,N,K,A,ut,ya,I,F,J,high.w2,high.w5,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=B;omega
     linarith only[lev,B,N,D,A,ut,ya,I,F,J,high.eq,high.w2,la,cg,y,s0,s11,s13]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,B,D,K,A,uv,ya,I,F,J,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,B,N,K,A,ut,ya,cm,I,high.eq,lm,la,g,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=B;omega
     linarith only[lev,B,N,D,A,ut,ya,I,high.w2,lm,la,g,cg,y,s02,s03,s11,s13]
   ·linarith only[lev,B,N,D,K,A,ut,ya,cm,I,F,J,high.w2,high.w5,lm,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,B,N,D,K,A,uv,ya,cm,I,F,J,high.w2,high.w5,lm,la,cg,y]
theorem uDNl:Rules53 .p 32 ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.he.2
  have K:=h.bi
  have M:=h.cz
  have N:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[B,K,A,un,ue,D,M,ezr,erz,kwz,t,l,x,y]
  ·linarith only[lev,B,K,A,D,ez,ezr,erz,kz,kwz,t,l,x,qz,y]
  ·linarith only[lev,B,K,A,un,ue,yn,D,M,F,I,ezr,erz,t,y,h.oddLimit]
  ·linarith only[lev,B,K,A,cm,F,I,ez,ezr,erz,kz,kwz,t,qz,y]
  ·linarith only[lev,B,K,A,un,D,M,F,I,ez,ezr,erz,kwz,t,y]
  ·linarith only[lev,B,K,J,A,uv,D,M,F,ez,kz,kwz,t,x,y]
  ·linarith only[lev,B,N,A,ue,D,F,I,ez,ezr,erz,kwz,t,qz,y]
  ·obtain s0|s0:=h.byR74 7
   ·linarith only[lev,J,N,A,ut,D,M,F,I,ez,kz,kwz,t,y,s0]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases ubV hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·linarith only[lev,B,K,J,A,uv,D,M,F,I,ez,kz,y,s0,s2]
     ·obtain s3|s3:=step53 w 0;linarith only[lev,B,J,N,A,ut,D,M,F,I,y,s0,s1,s2,s3];linarith only[lev,B,h.b0,J,N,A,ut,D,M,F,I,y,s0,s1,s3]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,B,K,A,uv,D,M,F,I,ez,kz,t,y,s0,s16]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hv.2
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.so
  have N:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩;rcases hf with s0|s0;linarith only[lev,D,h.bi,h.q.hK,B,M,A,un,uv,cm,K,J,F,her,y,s0];linarith only[lev,D,N,h.q.ha,B,M,A,un,uv,cm,K,J,F,ef,her,y,s0];rcases hf with s0|s0;linarith only[lev,D,N,I,B,M,A,uv,cm,K,J,F,ef,her,y,s0];linarith only[lev,D,N,I,h.q.ha,B,M,A,uv,cm,K,J,F,her,j,y,s0];rcases hf with s0|s0;linarith only[lev,D,N,I,B,M,A,uv,cm,K,J,F,ef,her,y,s0];linarith only[lev,D,N,I,B,M,A,un,av,h.q.hc,K,F,hg,t,l,y,s0];linarith only[lev,D,h.bi,I,B,A,uv,cm,K,J,F,hw,ef,gr,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hv.2
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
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
   ·rcases nu with s0|s0;linarith only[lev,D,K,F,Q,B,I,A,uv,N,J,hg,hs,lmu,xmu,t,y,s0];linarith only[lev,K,F,B,I,A,un,uv,N,J,hg,hs,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,D,K,F,Q,B,I,A,uv,N,J,hg,hs,xmu,t,l,y,s0];linarith only[lev,D,K,F,B,I,A,uv,N,J,hg,hs,xmu,t,l,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,D,K,Q,B,I,A,uv,ue,cm,J,hs,rv,lmu,x,y,g,s0];linarith only[lev,D,K,F,B,I,A,uv,N,J,hg,hs,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 i 0;obtain s2|s2:=step53 w 0;linarith only[lev,h.bi,re,I,A,un,ue,cm,J,hk,l,x,y,g,s0,s2];linarith only[lev,K,B,re,I,A,ut,cm,J,hs,l,x,y,g,s1,s2];obtain s2|s2:=step53 w 1;linarith only[lev,K,B,re,I,A,ut,cm,J,l,x,y,g,s0,s1,s2];linarith only[lev,K,B,re,I,A,ut,cm,J,hs,l,x,y,g,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     obtain s1|s1:=h.byR74 0;exact jLb fun O=>FQ.f2 Ja 0 B s07 s1;obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 w 0;linarith only[lev,D,h.bi,F,I,A,uv,cm,J,hk,l,x,y,g,s1,s3];linarith only[lev,h.bi,F,B,I,A,ut,cm,J,hs,l,x,y,g,s03,s3];exact jLb fun O=>FQ.f2 Ja 1 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,D,K,Q,B,I,A,un,uv,N,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0];linarith only[lev,D,K,B,I,A,un,uv,cm,J,hs,rv,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.q.hi
  have M:=h.so
  have N:=h.b0
  have Q:=h.bi
  have R:=h.q.hc
  have S:=h.q.hp
  have U:=h.vCases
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
   ·linarith only[lev,N,D,B,M,A,uv,R,J,hg,high.eq,hw,la,y,t,l,x]
   ·linarith only[lev,N,D,B,M,A,uv,R,J,F,hg,high.eq,hw,la,y,t,x]
   ·linarith only[lev,N,D,B,M,A,uv,R,J,I,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,K,N,D,B,M,A,uv,R,J,F,I,hg,high.eq,la,y,t]
   ·linarith only[lev,N,D,B,M,A,un,uv,R,J,hg,high.eq,la,y,t,l,x]
   ·obtain s0|s0:=ubS S (by decide) 11
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=ubS S (by decide) 10;exact jLb fun O=>FQ.f10 Jo 0 lev N h.q.hv.1 D h.q.ha B M hg high.eq t s2;linarith only[lev,N,B,M,A,ut,cm,J,F,high.eq,la,g,y,t,x,s1,s2]
     ·have s16:1≤e:=by have:=K;omega
      exact jLb fun O=>FQ.f7 Jb 0 lev B hg high.eq t s0 s11 s13
    ·linarith only[lev,K,N,D,B,M,A,uv,cm,J,F,g,y,t,x,s0]
   ·linarith only[lev,K,Q,B,M,A,ut,cm,J,I,high.w2,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,Q,B,A,ut,av,cm,J,F,I,high.eq,high.w2,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,A,ut,cm,J,F,I,high.eq,high.w2,g,y7,eq7,s0,s01]
    ·linarith only[lev,K,Q,B,A,un,uv,cm,J,F,I,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,K,N,D,B,M,A,uv,J,F,I,high.eq,la,g,cg,y,s0]
   ·obtain s1|s1:=ubS S (by decide) 22;linarith only[lev,N,D,B,M,A,ut,J,I,high.eq,la,g,cg,y,s0,s02,s1];linarith only[lev,N,D,B,M,A,un,uv,J,I,high.eq,la,cg,y,s0,s02,s1]
   ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·obtain s2|s2:=ubS S (by decide) 20;linarith only[lev,Q,D,h.q.ha,B,A,ut,J,F,I,high.w2,high.w5,lm,cg,y,s0,s2];obtain s3|s3:=ubS (ubj a) (by decide) 0;obtain s4|s4:=step53 e 0;linarith only[lev,K,Q,A,ut,J,F,I,high.w2,high.w5,g,cg,y,s0,s1,s4];obtain s5|s5:=step53 i 0;obtain s6|s6:=step53 a 0;linarith only[lev,K,Q,A,ut,J,F,I,high.eq,lm,g,cg,y,s0,s1,s2,s6];linarith only[lev,Q,B,A,ut,J,F,I,high.eq,lm,g,cg,y,s0,s1,s5,s6];linarith only[lev,Q,A,ut,ay,J,F,I,high.eq,lm,g,cg,y,s0,s1,s2,s3,s5];linarith only[lev,Q,D,B,A,ut,ya,J,F,I,high.eq,lm,g,cg,y,s0,s1,s3]
    ·have s16:1≤e:=by have:=K;omega
     obtain s2|s2:=ubS S (by decide) 21;linarith only[lev,K,Q,B,A,ut,J,F,I,high.w2,g,cg,y,s0,s1,s2];linarith only[lev,K,Q,B,A,uv,J,F,I,high.eq,high.w2,g,cg,y,s0,s11,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0;linarith only[lev,K,N,D,B,M,A,uv,J,F,I,high.eq,la,g,cg,y,s0];linarith only[lev,K,N,B,M,A,uv,cm,J,high.eq,high.w2,la,g,y,s0,s02,s03];linarith only[lev,K,B,M,A,ut,uv,cm,J,F,I,high.eq,high.w2,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,N,D,B,M,A,uv,J,F,I,high.eq,hw,high.w2,la,g,cg,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
