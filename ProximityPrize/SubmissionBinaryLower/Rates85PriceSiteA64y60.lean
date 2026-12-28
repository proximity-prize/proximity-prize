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
private abbrev Jj:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem Jh:FQ.allOk 1 Jj=true:=by decide +kernel
private abbrev Jk:List FQ.C:=[⟨[QmD,Wxc,W0s],[1,1,1]⟩]
private theorem Jg:FQ.allOk 2 Jk=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDB8 {P:ℤ} (hp:64≤P):Rules53 .a P ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.q.hi
  have B:=h.q.hc
  have D:=h.pay.pole.1
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.oddLimit
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩;linarith only[A,K,D,ue,yn,B,M,ezr,erz,kz,kwz,l,y,J];linarith only[lev,A,h.bi,K,D,ue,yn,B,ezr,erz,kz,l,qz,y,J];linarith only[lev,A,h.bi,h.q.he.1,D,ur,yn,B,M,F,ezr,erz,t,y,J];linarith only[lev,A,K,D,uv,ur,yn,B,F,erz,kz,t,qz,y,J];linarith only[lev,A,K,D,uv,ur,yn,B,M,F,erz,kz,t,y,J];rcases h.ucJ with ⟨s0x,W⟩|⟨s0x,W⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o⟩;rcases h.fix with s1x|⟨s1x,a0,a2⟩;exact jLb fun O=>FQ.f1 Jh 0 s0x s1x;linarith only[lev,A,I,K,uk,B,M,F,kz,kwz,t,y,s0x,a0];obtain s1x|s1x:=h.byR74 7;linarith only[lev,A,h.bi,ut,uk,B,M,F,ez,kz,kwz,t,y,s1x];linarith only[A,h.bi,ut,uk,B,M,F,ez,kz,kwz,t,y,s0x,s1x];linarith only[lev,A,I,K,ut,uv,uk,B,M,F,kz,t,y,W,s];linarith only[lev,A,I,K,ut,uv,uk,B,M,F,kz,t,y,W,s];linarith only[lev,A,I,K,ut,uv,uk,B,M,F,kz,t,y,W,s];linarith only[lev,A,I,K,ut,uv,uk,B,M,F,kz,t,y,W,s];linarith only[lev,A,I,K,ut,uv,uk,B,M,F,kz,t,y,W,s];linarith only[lev,A,I,K,D,ue,B,F,ezr,kz,kwz,t,qz,y];linarith only[lev,A,I,K,D,uv,uk,B,M,F,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hL
  have F:=h.oddLimit
  have I:=h.q.hc
  have J:=h.b0
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩;rcases hf with s0x|s0x;linarith only[lev,B,J,h.q.hK,h.q.he.2,K,A,un,uv,I,M,D,her,y,s0x];linarith only[lev,B,J,h.q.ha,h.q.he.2,K,A,uv,av,I,cm,M,D,her,y,s0x];rcases hf with s0x|s0x;linarith only[lev,B,J,K,A,un,uv,I,cm,M,D,her,t,y,s0x];linarith only[lev,B,J,h.q.ha,K,A,uv,av,I,cm,M,D,her,t,y,s0x];linarith only[lev,B,J,K,A,un,uv,yn,cm,M,gr,her,t,l,y,F];linarith only[lev,B,J,h.q.hv.2,K,A,uv,yn,cm,M,D,gr,her,t,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.b0
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x;linarith only[lev,B,F,N,D,I,A,av,uk,K,J,hg,hs,lmu,t,y,s0x];linarith only[lev,B,F,D,I,A,uv,K,J,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x;linarith only[lev,B,F,N,D,I,A,av,uk,K,J,hg,hs,t,l,y,s0x];linarith only[lev,B,F,D,I,A,uv,K,J,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x;linarith only[lev,B,F,N,D,I,A,uv,ue,K,cm,J,hs,lmu,t,y,s0x];linarith only[lev,B,F,D,I,A,uv,K,J,hg,hk,rv,lmu,t,y,s0x]
   ·rcases h.fix with s0x|⟨s0x,W,s⟩
    ·rcases h.vCases with s1x|⟨s1x,a0,a2,a5,a6,a3⟩
     ·linarith only[lev,B,F,I,A,uk,ue,cm,J,hk,rv,l,y,g,s1x]
     ·have a4:1≤e:=by have:=B;omega
      have a8:=hv s1x
      linarith only[lev,B,F,D,I,ut,ue,cm,J,hk,rv,l,y,g,a8]
    ·linarith only[lev,B,F,I,uv,ue,cm,J,hk,rv,l,y,g,s0x,W]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,B,F,N,D,I,A,uv,ue,cm,J,hs,hL,lmu,g,y,s0x]
   ·rcases uca nuq with s1x|⟨s1x,a0⟩
    ·linarith only[lev,B,F,D,I,A,uv,cm,J,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,a1⟩|⟨s2x,a1⟩|⟨s2x,a1⟩
     ·exact jLb fun O=>FQ.f2 Jg 0 lev g s2x
     ·linarith only[lev,B,F,D,I,A,uv,ue,J,hk,rv,g,y,s0x,s1x,a1]
     ·rcases h.fix with s3x|⟨s3x,a9,b2⟩
      ·rcases h.vCases with s4x|⟨s4x,b3,b4,b5,b6,b7⟩
       ·linarith only[lev,B,F,I,A,uk,ue,J,hk,rv,y,s0x,s1x,s2x,a1,s4x]
       ·have b8:1≤e:=by have:=B;omega
        have b1:=hv s4x
        linarith only[lev,B,F,D,I,ut,ue,J,hk,rv,y,s1x,a0,s2x,a1,b1]
      ·linarith only[lev,B,F,I,uv,ue,J,hk,rv,y,s0x,s1x,s2x,a1,s3x,a9]
     ·linarith only[lev,B,F,D,I,A,uv,ue,cm,J,hk,rv,y,s0x,s1x,a1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.cz
  have I:=h.q.ha
  have J:=h.bi
  have K:=h.q.hp
  have M:=h.q.hc
  have N:=h.q.hL
  have Q:=h.b0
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
   ·linarith only[lev,Q,D,ut,uv,av,uk,M,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,B,Q,D,h.q.hs,ut,uv,av,M,F,N,hg,high.eq,la,y,t]
   ·linarith only[lev,Q,D,h.q.hs,um,ut,uv,av,M,F,hg,high.eq,la,y,t,l]
   ·linarith only[lev,B,Q,D,A,ut,uv,av,M,F,N,hg,high.eq,lm,la,y]
   ·linarith only[lev,Q,A,uv,uk,ur,ue,M,cm,F,high.eq,high.w2,lm,la,y,l]
   ·linarith only[lev,B,Q,h.q.hv.1,D,h.so,ut,av,M,F,N,hg,high.eq,la,y,t]
   ·rcases h.ubv high with ⟨s0x,W⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o⟩|⟨s0x,W,s,o,a7⟩|⟨s0x,W,s,o,a7⟩
    ·rcases h.fix with s1x|⟨s1x,a0,a2⟩;exact jLb fun O=>FQ.f1 Jh 0 s0x s1x;linarith only[lev,B,J,I,D,av,cm,F,high.eq,lm,g,y,t,l,s0x,a0]
    ·rcases h.vCases with s1x|⟨s1x,a0,a2,a5,a6,a3⟩
     ·obtain s2x|s2x:=ubS K (by decide) 20;linarith only[lev,J,I,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s,s2x];obtain s3x|s3x:=step53 k 53;linarith only[lev,B,J,A,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s,s3x];obtain s4x|s4x:=ubS K (by decide) 21;linarith only[B,J,I,A,av,cm,F,high.w2,lm,g,y,t,l,s,s3x,s4x];linarith only[B,J,I,A,av,cm,F,high.eq,lm,g,y,t,l,s,s1x,s4x]
     ·have a4:1≤e:=by have:=B;omega
      linarith only[lev,B,J,ut,av,cm,F,high.w2,high.w5,g,y,t,l,s,a0,a4]
    ·rcases h.vCases with s1x|⟨s1x,a0,a2,a5,a6,a3⟩
     ·obtain s2x|s2x:=ubS K (by decide) 20;linarith only[lev,J,I,D,A,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s2x];obtain s3x|s3x:=step53 w 85;linarith only[lev,B,J,I,A,av,M,F,high.w2,lm,y,t,l,s1x,s2x,s3x];obtain s4x|s4x:=step53 i 0;obtain s5x|s5x:=ubS K (by decide) 21;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s3x,s5x];obtain s6x|s6x:=step53 w 89;linarith only[B,J,I,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s5x,s6x];obtain s7x|s7x:=ubS K (by decide) 22;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s6x,s7x];obtain s8x|s8x:=step53 w 93;linarith only[B,J,I,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s7x,s8x];obtain s9x|s9x:=ubS K (by decide) 23;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s8x,s9x];obtain s10x|s10x:=step53 w 97;linarith only[B,J,I,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s9x,s10x];obtain s11x|s11x:=ubS K (by decide) 24;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s10x,s11x];obtain s12x|s12x:=step53 w 101;linarith only[B,J,A,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s11x,s12x];obtain s13x|s13x:=ubS K (by decide) 25;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s12x,s13x];obtain s14x|s14x:=step53 w 105;linarith only[B,J,A,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s13x,s14x];obtain s15x|s15x:=ubS K (by decide) 26;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s14x,s15x];obtain s16x|s16x:=step53 w 109;linarith only[B,J,A,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s15x,s16x];obtain s17x|s17x:=ubS K (by decide) 27;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s16x,s17x];obtain s18x|s18x:=step53 w 113;linarith only[B,J,ut,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s17x,s18x];obtain s19x|s19x:=ubS K (by decide) 28;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s18x,s19x];obtain s20x|s20x:=step53 w 117;linarith only[B,J,ut,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s19x,s20x];obtain s21x|s21x:=ubS K (by decide) 29;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s20x,s21x];obtain s22x|s22x:=step53 w 121;linarith only[B,J,ut,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s21x,s22x];obtain s23x|s23x:=ubS K (by decide) 30;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s22x,s23x];obtain s24x|s24x:=step53 w 125;linarith only[B,J,ut,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s23x,s24x];obtain s25x|s25x:=ubS K (by decide) 31;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s24x,s25x];obtain s26x|s26x:=step53 w 129;linarith only[B,J,ut,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s25x,s26x];obtain s27x|s27x:=ubS K (by decide) 32;linarith only[J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s26x,s27x];linarith only[B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s27x];linarith only[lev,J,D,A,uv,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s4x]
     ·have a4:1≤e:=by have:=B;omega
      linarith only[lev,B,J,D,ut,cm,F,high.w2,high.w5,g,y,t,l,s1x,a3]
    ·linarith only[lev,B,J,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,W]
    ·linarith only[lev,B,J,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,W]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,B,Q,D,A,uv,av,cm,F,N,high.w2,high.w5,lm,la,y7,eq7]
    ·linarith only[lev,B,Q,D,A,uv,av,cm,F,N,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   linarith only[lev,B,Q,h.so,A,uv,uk,ue,F,N,high.eq,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   linarith only[lev,B,Q,h.so,A,uv,uk,ue,F,N,high.eq,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,B,Q,h.so,A,uv,uk,ue,cm,F,N,high.eq,high.w2,la,cg,y]
