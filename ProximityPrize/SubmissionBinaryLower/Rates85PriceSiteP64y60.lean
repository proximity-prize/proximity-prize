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
private abbrev BC:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem BA:FQ.allOk 1 BC=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uAWd {P:ℤ} (hp:64≤P):Rules53 .p P ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.he.2
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.so
  have N:=h.q.hK
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩;linarith only[B,K,N,M,A,ue,D,Q,erz,kwz,t,l,x,y];linarith only[lev,B,K,N,F,M,A,ue,cm,erz,kwz,l,x,qz,y];linarith only[lev,B,K,h.q.hv.1,h.q.he.1,A,ur,yn,D,Q,I,J,erz,t,y,h.oddLimit];linarith only[lev,B,K,N,F,M,A,ue,D,I,J,erz,kwz,qz,y];linarith only[lev,B,K,M,A,ur,yn,D,Q,I,J,erz,az,ar,t,y,h.oddLimit];linarith only[lev,B,F,M,A,uv,ue,D,Q,I,kz,kwz,t,x,y];linarith only[lev,B,K,N,F,M,A,ue,D,I,J,erz,kwz,qz,y];linarith only[lev,B,K,F,M,ut,uk,D,Q,I,J,ez,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hX
  have F:=h.oddLimit
  have I:=h.q.hL
  have J:=h.so
  have K:=h.cz
  have M:=h.q.hc
  have N:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩;rcases hf with s0x|s0x;linarith only[lev,B,h.bi,h.q.hK,J,A,un,uv,yn,cm,K,I,D,her,y,F,s0x];linarith only[lev,B,N,h.q.ha,J,A,uv,uk,M,cm,K,I,D,gr,her,y,s0x];rcases hf with s0x|s0x;linarith only[lev,B,N,J,A,uv,yn,M,K,I,D,ie,ef,her,y,F,s0x];linarith only[lev,B,N,h.q.ha,J,A,av,M,K,I,D,ef,gr,her,j,y,s0x];rcases hf with s0x|s0x;linarith only[lev,B,N,J,A,uv,yn,M,K,D,ef,her,t,l,y,F,s0x];linarith only[lev,B,N,h.q.ha,J,A,av,cm,K,D,ie,ef,gr,her,l,y,s0x];linarith only[lev,B,h.bi,h.q.hv.2,A,uv,cm,K,I,D,ie,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hK
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩;rcases nu with s0x|s0x;linarith only[lev,B,h.bi,N,D,I,A,uk,ue,F,J,hg,hs,lmu,xmu,t,y,s0x];linarith only[lev,B,h.b0,D,I,A,uv,ue,F,J,hg,hs,lmu,xmu,t,y,s0x];rcases nu with s0x|s0x;linarith only[lev,B,N,D,re,h.q.hs,I,A,ue,F,J,hg,hs,xmu,t,l,y,s0x];linarith only[lev,B,h.b0,D,I,A,ue,F,J,hg,hs,rv,xmu,t,l,y,s0x];rcases nu with s0x|s0x;linarith only[lev,B,K,N,re,I,A,ue,cm,J,hs,rv,hX,lmu,xmu,y,g,s0x];linarith only[lev,B,h.b0,K,re,I,A,ue,F,J,hs,rv,lmu,xmu,t,y,s0x];linarith only[lev,B,h.b0,I,A,un,ue,yn,cm,J,hs,rv,l,x,y,g,h.oddLimit]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0x|s0x;linarith only[lev,B,h.bi,K,N,D,I,A,uv,ue,F,J,h.q.hL,h.q.hX,hg,hs,y,s0x];linarith only[lev,B,h.b0,I,A,un,ue,F,J,hs,rv,hX,lmu,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.hi
  have B:=h.q.hX
  have D:=h.q.hL
  have F:=h.cz
  have I:=h.so
  have J:=h.b0
  have K:=h.q.hv.1
  have M:=h.q.he.2
  have N:=h.bi
  have Q:=h.q.hc
  have R:=h.vCases
  have S:=h.ubv
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold ubJ at lev;split at lev<;>omega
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
   ·linarith only[lev,A,J,I,h.pay.pole.1,uv,uk,Q,F,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,A,J,h.q.hs,I,ut,uv,Q,F,D,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,J,K,M,I,ut,av,Q,F,B,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,A,J,K,I,um,ut,av,Q,F,D,B,hg,high.eq,la,y,t]
   ·rcases R with s0x|⟨s0x,o,a0,a1,a5,b2⟩
    ·obtain s1x|s1x:=h.byR74 24;linarith only[lev,J,K,M,I,ut,av,Q,F,hg,high.eq,la,y,t,l,x,s1x];obtain s2x|s2x:=step53 k 37;linarith only[lev,J,K,I,ut,av,Q,F,hg,high.eq,la,y,t,l,x,s1x,s2x];obtain s3x|s3x:=h.byR74 25;linarith only[lev,J,K,M,I,ut,av,Q,F,hg,high.eq,la,y,t,l,x,s3x];linarith only[A,J,K,M,I,ut,av,Q,F,hg,high.eq,la,y,t,l,x,s3x]
    ·have b3:1≤e:=by have:=A;omega
     linarith only[lev,A,J,h.q.ha,I,h.pay.pole.1,um,Q,F,hg,high.eq,la,y,t,l,x,a1]
   ·linarith only[lev,A,J,K,M,I,ut,av,Q,F,D,hg,high.eq,la,y,t,x]
   ·linarith only[lev,A,N,ut,uv,av,cm,F,B,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S high with ⟨s0x,o⟩|⟨s0x,o,a0,a1⟩|⟨s0x,o,a0,a1⟩|⟨s0x,o,a0,a1,a5⟩|⟨s0x,o,a0,a1,a5⟩
     ·rcases h.fix with s1x|⟨s1x,a3,s⟩;exact jLb fun O=>FQ.f1 BA 0 s0x s1x;linarith only[lev,A,N,av,cm,F,D,B,ie,high.eq,high.w2,lm,g,y7,eq7,s0x,a3]
     ·rcases R with s1x|⟨s1x,a3,s,a2,b1,a8⟩
      ·linarith only[lev,A,N,ut,av,cm,F,D,B,high.eq,high.w2,lm,g,y7,eq7,s0x,s1x]
      ·have a9:1≤e:=by have:=A;omega
       linarith only[lev,A,N,ut,av,cm,F,D,B,high.eq,high.w2,g,y7,eq7,a0,a3,a9]
     ·rcases R with s1x|⟨s1x,a3,s,a2,b1,a8⟩
      ·linarith only[lev,A,N,ut,av,cm,F,D,B,high.eq,high.w2,lm,g,y7,eq7,s0x,s1x]
      ·have a9:1≤e:=by have:=A;omega
       linarith only[lev,A,N,M,ut,cm,F,D,B,high.eq,high.w2,g,y7,eq7,s1x,a3,a8]
     ·rcases R with s1x|⟨s1x,a3,s,a2,b1,a8⟩
      ·linarith only[lev,A,N,ut,cm,F,D,B,high.eq,high.w2,lm,g,y7,eq7,s0x,o,s1x]
      ·have a9:1≤e:=by have:=A;omega
       linarith only[lev,N,ut,cm,F,D,B,high.w2,high.w5,g,y7,eq7,a0,s1x,a8,a9]
     ·rcases R with s1x|⟨s1x,a3,s,a2,b1,a8⟩
      ·linarith only[lev,A,N,ut,cm,F,D,B,high.eq,high.w2,lm,g,y7,eq7,s0x,o,s1x]
      ·have a9:1≤e:=by have:=A;omega
       linarith only[lev,N,ut,cm,F,D,B,high.w2,high.w5,g,y7,eq7,a0,s1x,a8,a9]
    ·linarith only[lev,A,N,ut,uv,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   rcases S high with ⟨s0x,o⟩|⟨s0x,o,a0,a1⟩|⟨s0x,o,a0,a1⟩|⟨s0x,o,a0,a1,a5⟩|⟨s0x,o,a0,a1,a5⟩;rcases top with s1x|⟨s1x,s⟩|s1x;linarith only[lev,A,J,I,uv,av,F,D,B,high.eq,lm,la,g,cg,y,s0x,s1x];linarith only[lev,A,J,M,I,ut,av,F,B,high.eq,lm,la,g,cg,y,s1x,s];linarith only[lev,A,N,uv,av,F,D,B,high.w2,high.w5,lm,la,g,cg,y,s0x,s1x];rcases top with s1x|⟨s1x,s⟩|s1x;linarith only[lev,A,J,I,ut,uv,av,F,D,B,high.eq,lm,la,g,cg,y,s1x];linarith only[lev,A,J,I,ut,av,F,B,high.eq,lm,la,g,cg,y,a0,s1x,s];linarith only[lev,A,N,I,ut,av,F,D,B,high.w2,high.w5,lm,g,cg,y,a0,s1x];rcases top with s1x|⟨s1x,s⟩|s1x;linarith only[lev,A,J,I,ut,uv,av,F,D,B,high.eq,lm,la,g,cg,y,s1x];linarith only[lev,A,J,I,ut,av,F,B,high.eq,lm,la,g,cg,y,s0x,s1x,s];linarith only[lev,A,N,ut,uv,av,F,D,B,high.w2,high.w5,lm,la,g,cg,y,s1x];rcases top with s1x|⟨s1x,s⟩|s1x;linarith only[lev,A,J,I,ut,uv,av,F,D,B,high.eq,lm,la,g,cg,y,s1x];linarith only[lev,A,J,I,ut,av,F,B,high.eq,lm,la,g,cg,y,a0,s1x,s];linarith only[lev,A,N,I,ut,av,F,D,B,high.w2,high.w5,lm,g,cg,y,a0,s1x];rcases top with s1x|⟨s1x,s⟩|s1x;linarith only[lev,A,J,I,ut,uv,av,F,D,B,high.eq,lm,la,g,cg,y,s1x];linarith only[lev,A,J,I,ut,av,F,B,high.eq,lm,la,g,cg,y,a0,s1x,s];linarith only[lev,A,N,I,ut,av,F,D,B,high.w2,high.w5,lm,g,cg,y,a0,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   rcases S high with ⟨s0x,o⟩|⟨s0x,o,a0,a1⟩|⟨s0x,o,a0,a1⟩|⟨s0x,o,a0,a1,a5⟩|⟨s0x,o,a0,a1,a5⟩;rcases top with s1x|⟨s1x,s,a2⟩|s1x;linarith only[lev,A,J,K,I,um,ut,av,F,D,B,high.eq,la,g,cg,y,s1x];rcases h.fix with s2x|⟨s2x,a4,b4⟩;exact jLb fun O=>FQ.f1 BA 0 s0x s2x;linarith only[lev,A,J,I,av,F,high.eq,lm,la,g,cg,y,s0x,s1x,s,a2,a4];linarith only[lev,A,I,uv,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,s0x,s1x];rcases top with s1x|⟨s1x,s,a2⟩|s1x;linarith only[lev,A,J,K,I,ut,av,F,D,B,high.eq,la,g,cg,y,s0x,s1x];linarith only[lev,A,J,I,ut,av,F,high.eq,high.w2,lm,la,g,cg,y,s0x,s,a2];linarith only[lev,A,I,ut,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,a0,s1x];rcases top with s1x|⟨s1x,s,a2⟩|s1x;linarith only[lev,A,J,K,I,ut,av,F,D,B,high.eq,la,g,cg,y,s0x,s1x];linarith only[lev,A,J,I,ut,F,high.eq,high.w2,lm,la,g,cg,y,s0x,o,s,a2];linarith only[lev,A,I,ut,uv,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,s1x];rcases top with s1x|⟨s1x,s,a2⟩|s1x;linarith only[lev,A,J,K,I,ut,av,F,D,B,high.eq,la,g,cg,y,s0x,s1x];linarith only[lev,A,J,I,ut,av,F,high.w2,high.w5,lm,la,g,cg,y,o,s,a2];linarith only[lev,A,I,ut,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,a0,s1x];rcases top with s1x|⟨s1x,s,a2⟩|s1x;linarith only[lev,A,J,K,I,ut,av,F,D,B,high.eq,la,g,cg,y,s0x,s1x];linarith only[lev,A,J,I,ut,av,F,high.w2,high.w5,lm,la,g,cg,y,o,s,a2];linarith only[lev,A,I,ut,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,a0,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,A,J,I,ut,uv,av,cm,F,D,B,high.w2,high.w5,lm,la,cg,y]
