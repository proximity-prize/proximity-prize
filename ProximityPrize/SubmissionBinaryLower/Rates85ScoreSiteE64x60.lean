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
private abbrev Bp:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QJI,Qmn,QLo],[1,1,1]⟩,⟨[QJl,Wxc,W0s],[(-1),1,1]⟩,⟨[QbV,Qgx,Vi],[1,1,1]⟩]
private theorem Bo:FQ.allOk 2 Bp=true:=by decide +kernel
private abbrev Bw:List FQ.C:=[⟨[QuH,Qc3,WPY,QT5,.eq QJW Qrh,WFH,ZH,QnH],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem BF:FQ.allOk 7 Bw=true:=by decide +kernel
private abbrev Bx:List FQ.C:=[⟨[QlW,Xe,Xo,Qsj,Qdm,QWg,Qax,Vd,Qqn],[(-2),1,3,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem BG:FQ.allOk 8 Bx=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
section
theorem uAXH {P:ℤ} (hp:128≤P):EvenRules53 P ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.bi
  have F:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
   ·obtain s1|s1:=step53 e 0;obtain s2|s2:=step53 w 0;linarith only[D,re,F,A,un,yn,B,t,s0,s1,s2];obtain s3|s3:=h.byR74 0;linarith only[h.q.hv.1,F,A,un,yn,B,ez,t,s1,s2,s3];linarith only[D,F,A,un,ay,B,ez,erz,az,s0,s1,s3];linarith only[D,h.q.hv.1,F,A,un,ay,B,ez,erz,az,t,s1]
   ·obtain ⟨s06,s07,s08,_⟩:=hz.hv s0
    linarith only[D,F,A,un,yn,B,ez,erz,s03,s06,s07]
  ·linarith only[lev,D,h.q.hK,re,F,A,un,yn,B,ez,erz,t]
  ·linarith only[lev,D,h.q.he.2,re,F,A,un,yn,B,ez,erz,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain s0|s0:=step53 k 2
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·linarith only[lev,I,B,D,re,J,A,un,yn,F,hg,hw,s1]
   ·have s16:1≤e:=by have:=h.q.hi;omega
    linarith only[lev,I,B,D,re,J,A,un,yn,F,hg,s0,s13]
  ·obtain s1|s1:=h.byR74 0;linarith only[lev,I,B,D,A,un,uv,yn,F,hg,hw,s0,s1];obtain s2|s2:=step53 k 3;linarith only[lev,I,B,D,J,A,un,yn,F,hg,hw,s1,s2];linarith only[lev,I,B,D,J,A,un,uv,yn,F,hg,hw,s2]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.bi
  have I:=h.q.hc
  have J:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases u7H h.q.hH hb0 with s0|s0|s0
  ·linarith only[lev,F,h.q.hv.1,B,D,J,A,un,ay,I,hg,high.eq,la,s0]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·obtain s3|s3:=ubS (ubj a) (by decide) 1;linarith only[lev,F,B,D,A,un,ay,cm,high.eq,lm,s0,s1,s2,s3];linarith only[lev,F,B,D,A,un,ya,cm,high.w5,lm,s0,s1,s2,s3]
    ·have s26:1≤e:=by have:=h.q.hi;omega
     linarith only[lev,F,B,D,A,un,ay,cm,high.eq,high.w2,s0,s1,s2,s21]
   ·linarith only[lev,F,B,D,J,A,un,ay,hg,high.w2,high.w5,lm,la,s11]
   ·linarith only[lev,F,B,D,J,A,un,ay,high.w2,lm,la,s0,s1,s11]
   ·linarith only[lev,F,B,D,J,A,un,ay,cm,high.w2,high.w5,lm,la,s11]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·linarith only[lev,F,B,D,J,A,un,ay,cm,high.eq,high.w2,high.w5,s0,s1]
   ·linarith only[lev,F,B,D,J,A,un,ay,high.w2,high.w5,lm,la,s1,s11]
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·linarith only[lev,F,B,D,J,A,un,ay,high.eq,lm,la,s1,s11,s2]
    ·have s26:1≤e:=by have:=h.q.hi;omega
     linarith only[lev,F,B,D,A,un,ay,high.w2,high.w5,la,s1,s11,s21,s23]
   ·linarith only[lev,F,B,D,J,A,un,ay,cm,high.w2,high.w5,lm,la,s11]
theorem uBGK {P:ℤ} (hp:128≤P):EvenRules53 P ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t;linarith only[h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,t,B];linarith only[lev,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,az,ar,t,B];linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,t,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain s0|s0:=step53 k 2
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·linarith only[lev,F,h.bi,D,h.so,A,un,ue,h.q.hc,hg,hw,B,s1]
   ·have s16:1≤e:=by have:=F;omega
    linarith only[lev,F,h.bi,h.so,A,un,ue,ya,h.q.hc,hg,hw,B,s0,s11]
  ·linarith only[lev,F,h.bi,D,h.so,A,un,uv,h.q.hc,hg,hw,B,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.oddLimit
  have F:=h.q.he.1
  have I:=h.so
  have J:=h.q.hs
  have K:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases u7H h.q.hH hb0 with s0|s0|s0
  ·linarith only[lev,B,h.b0,h.q.hv.1,h.q.he.2,I,A,un,ya,h.q.hc,hg,high.eq,la,s0]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·linarith only[lev,B,K,A,un,ya,cm,ie,high.eq,high.w5,lm,s0,s1,s2]
    ·have s26:1≤e:=by have:=B;omega
     linarith only[lev,B,K,A,un,ya,cm,high.eq,high.w2,high.w5,s0,s1,s21,s26]
   ·linarith only[lev,B,F,J,I,A,un,ya,high.w2,high.w5,lm,la,s1,s11]
   ·linarith only[lev,B,J,I,A,un,ya,high.w2,high.w5,lm,la,s0,s1,s11]
   ·linarith only[lev,B,F,J,I,A,un,ya,cm,high.w2,high.w5,lm,la,s11]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·linarith only[lev,B,K,I,A,un,uv,ya,cm,ie,high.w5,lm,s0,s1]
   ·linarith only[lev,B,F,J,I,A,un,ya,high.w2,high.w5,lm,la,s1,s11]
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·linarith only[lev,B,K,I,A,un,ya,high.eq,high.w2,lm,la,s1,s11,s2]
    ·have s26:1≤e:=by have:=B;omega
     linarith only[lev,B,K,I,A,un,ya,high.w2,high.w5,lm,la,s1,s11,s23]
   ·linarith only[lev,B,F,J,I,A,un,ya,cm,high.w2,high.w5,lm,la,s11]
end
section
theorem uDNW:Rules53 .a 64 ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hL
  have F:=h.bi
  have I:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩;linarith only[F,re,h.so,A,un,B,h.cz,ezr,erz,kz,t,l,y];linarith only[lev,F,re,h.so,A,un,B,ezr,erz,kz,t,l,qz,y];linarith only[lev,F,h.q.hv.2,h.q.hr,h.q.he.1,A,un,B,h.cz,D,ezr,erz,t,y];linarith only[lev,F,A,un,B,D,ez,ezr,erz,kz,kwz,t,qz,y];linarith only[lev,F,h.q.hv.2,A,un,uv,yn,B,h.cz,D,ezr,erz,t,y,h.oddLimit];linarith only[lev,I,F,A,ut,uv,B,h.cz,D,ez,kz,kwz,t,y];linarith only[lev,I,F,A,B,D,ez,ezr,erz,kz,kwz,t,qz,y];linarith only[lev,I,F,h.so,A,uv,B,h.cz,D,ez,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.hv.2
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩;rcases hf with s0|s0;linarith only[lev,J,I,h.q.hK,B,K,A,un,uv,h.q.hc,M,D,her,y,s0];linarith only[lev,F,J,h.q.ha,B,K,A,un,uv,h.q.hc,cm,M,D,her,y,s0];rcases hf with s0|s0;linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,her,t,y,s0];linarith only[lev,F,J,I,h.q.ha,B,K,A,uv,h.q.hc,cm,M,D,her,y,s0];linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,gr,her,t,y];linarith only[lev,F,J,I,B,K,A,uv,cm,M,D,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hi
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
   ·rcases nu with s0|s0;linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,lmu,t,y,s0];linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,lmu,t,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,t,l,y,s0];linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,t,l,y,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,D,Q,B,re,I,A,uv,N,J,hs,rv,lmu,t,y,s0];linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,lmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=step53 w 0;linarith only[lev,F,re,I,A,ut,ue,cm,J,hk,l,y,g,s0,s1];obtain s2|s2:=step53 i 0;linarith only[lev,B,re,I,A,ut,cm,J,hk,l,y,g,s0,s1,s2];linarith only[lev,F,B,re,I,A,ut,cm,J,hk,l,y,g,s0,s2]
    ·have s06:1≤e:=by have:=K;omega
     have s07:=hv s0
     obtain s1|s1:=h.byR74 0;exact jLb fun O=>FQ.f2 Bo 0 B s07 s1;obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 w 0;linarith only[lev,K,F,I,A,un,uv,cm,J,hk,l,y,g,s1,s3];linarith only[lev,F,D,B,I,A,uv,cm,J,hs,l,y,g,s1,s3];exact jLb fun O=>FQ.f2 Bo 1 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,D,Q,B,I,A,uv,cm,J,hs,rv,hL,lmu,g,y,s0]
   ·rcases uca nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,F,D,B,I,A,un,uv,cm,J,hk,lmu,g,y,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·exact jLb fun O=>FQ.f2 Bo 2 lev g s2
     ·linarith only[lev,F,D,B,I,A,uv,ue,J,hk,rv,g,y,s1,s11,s21]
     ·obtain s3|s3:=h.byR74 0
      ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
       ·linarith only[lev,F,B,re,I,A,ut,ue,J,hk,y,s1,s11,s2,s21,s4]
       ·have s46:1≤e:=by have:=K;omega
        have s47:=hv s4
        exact jLb fun O=>FQ.f2 Bo 3 B s3 s47
      ·linarith only[lev,K,F,B,I,A,un,uv,J,hk,y,s1,s11,s2,s21,s3]
     ·linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,y,s1,s11,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.cz
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.ha
  have N:=h.q.hi
  have Q:=h.q.hp
  have R:=h.so
  have S:=h.b0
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
   ·linarith only[lev,S,D,M,B,A,uv,I,F,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,S,D,M,B,A,uv,I,F,J,hg,high.eq,hw,la,y,t]
   ·linarith only[lev,S,D,M,B,A,uv,I,F,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,D,M,B,A,uv,I,F,J,hg,high.eq,hw,high.w2,la,y,t]
   ·linarith only[lev,D,B,re,R,A,uv,I,F,J,high.eq,hw,high.w2,la,y,h.limit]
   ·obtain s0|s0:=ubS Q (by decide) 22
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=ubS Q (by decide) 21;linarith only[lev,S,D,B,A,ut,av,I,F,J,hg,high.eq,la,y,t,s3];linarith only[lev,S,B,R,A,ut,I,cm,F,J,high.eq,la,y,t,s1,s3];linarith only[lev,D,B,R,A,ut,ya,I,F,J,hg,high.eq,la,y,t,s1,s2]
     ·have s16:1≤e:=by have:=N;omega
      exact jLb fun O=>FQ.f7 BF 0 lev B hg high.eq t s0 s11 s13
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,B,R,A,uv,I,cm,F,J,high.eq,lm,la,y,t,s0,s1]
     ·have s16:1≤e:=by have:=N;omega
      linarith only[lev,N,K,D,R,A,uv,cm,F,J,high.eq,g,y,t,s0,s11]
   ·rcases U with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=ubS Q (by decide) 20;linarith only[lev,K,D,M,B,A,ut,cm,F,high.w5,lm,g,y,t,l,s1];obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 i 0;obtain s4|s4:=step53 a 0;obtain s5|s5:=step53 e 0;linarith only[lev,K,D,A,ut,cm,F,high.w2,high.w5,g,y,t,l,s0,s5];linarith only[lev,N,K,A,ut,cm,F,high.eq,g,y,t,l,s0,s1,s4,s5];linarith only[lev,K,B,A,ut,cm,F,high.eq,lm,g,y,t,l,s0,s3,s4];linarith only[lev,K,A,ut,ay,cm,F,ie,high.eq,g,y,t,l,s0,s1,s2,s3];obtain s3|s3:=ubS Q (by decide) 21;linarith only[lev,K,D,B,A,ut,ya,cm,F,high.eq,lm,y,t,l,s0,s2,s3];linarith only[lev,K,D,B,A,ut,cm,F,high.w5,g,y,t,l,s0,s3]
    ·have s06:1≤e:=by have:=N;omega
     obtain s1|s1:=ubS Q (by decide) 21;exact jLb fun O=>FQ.f8 BG 0 lev D B high.eq high.w2 g s0 s01 s1;linarith only[lev,N,K,A,un,uv,cm,F,high.eq,high.w2,g,y,t,l,s01,s1]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,K,D,B,A,ut,uv,cm,F,J,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,K,D,M,B,A,uv,cm,F,J,high.eq,high.w2,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   linarith only[lev,D,B,R,A,uv,ue,F,J,hg,high.eq,hw,high.w2,la,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   linarith only[lev,D,B,R,A,uv,ue,F,J,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,B,re,R,A,uv,F,J,hg,high.eq,hw,high.w2,la,cg,y]
theorem uDNX:Rules53 .a 64 ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[F,J,K,A,ue,yn,D,M,ezr,erz,kwz,l,y,B]
  ·linarith only[lev,F,J,K,A,ue,yn,D,ezr,erz,kz,l,qz,y,B]
  ·linarith only[lev,F,J,h.q.he.1,A,ur,yn,D,M,I,ezr,erz,t,y,B]
  ·linarith only[lev,F,J,K,A,ue,yn,D,I,ezr,erz,t,qz,y,B]
  ·linarith only[lev,F,J,h.q.he.1,A,uv,ur,yn,D,M,I,erz,t,y,B]
  ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
   ·obtain s1|s1:=h.byR74 7;linarith only[lev,N,K,A,ut,uk,D,M,I,ez,kwz,t,y,B,s1];linarith only[lev,F,J,K,A,ut,D,M,I,kz,t,y,B,s0,s1]
   ·obtain ⟨s06,s07,s08,_⟩:=hz.hv s0
    linarith only[lev,F,J,K,A,ya,D,M,I,ezr,kz,kwz,t,y,s01,s06]
  ·linarith only[lev,F,J,N,A,ue,D,I,ez,kz,t,qz,y,B]
  ·linarith only[lev,F,N,K,A,uv,D,M,I,ez,kz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩;rcases hf with s0|s0;linarith only[lev,D,h.bi,h.q.hK,I,N,A,un,uv,M,J,F,her,y,B,s0];linarith only[lev,D,Q,h.q.ha,N,A,uv,ya,M,cm,J,F,her,t,y,B,s0];rcases hf with s0|s0;linarith only[lev,D,Q,I,N,A,un,uv,M,J,F,her,t,y,B,s0];linarith only[lev,D,Q,h.q.ha,N,A,uv,ya,M,cm,J,F,her,j,y,B,s0];rcases hf with s0|s0;linarith only[lev,D,Q,I,N,A,un,uv,cm,J,her,t,l,y,B,s0];linarith only[lev,D,Q,K,h.q.ha,N,A,uv,ya,cm,J,her,t,l,y,B,s0];linarith only[lev,D,h.bi,K,I,A,uv,cm,J,F,hw,gr,her,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.b0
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
   ·rcases nu with s0|s0;linarith only[lev,F,I,Q,D,J,A,uv,ue,ya,N,K,hg,hs,lmu,t,y,s0];linarith only[lev,F,I,D,J,A,uv,N,K,hg,hk,rv,lmu,t,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,Q,D,J,A,uv,ue,ya,N,K,hg,hs,t,l,y,s0];linarith only[lev,F,I,D,J,A,uv,N,K,hg,hk,rv,t,l,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,Q,D,J,A,uv,ue,ya,N,K,hs,rv,lmu,t,y,s0];linarith only[lev,I,h.q.hv.2,D,J,A,un,uv,N,K,hg,hk,lmu,t,y,B,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,I,re,J,A,ue,cm,K,hk,rv,l,y,g,B,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hk,rv,l,y,g,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,Q,D,J,A,uv,ue,ya,N,K,hs,rv,lmu,g,y,s0]
   ·rcases uca nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,I,D,J,A,un,uv,cm,K,hk,rv,lmu,g,y,B,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·exact jLb fun O=>FQ.f2 Bo 2 lev g s2
     ·linarith only[lev,F,I,D,J,A,uv,ue,K,hk,rv,g,y,B,s0,s1,s21]
     ·obtain s3|s3:=h.byR74 0
      ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
       ·linarith only[lev,I,re,J,A,un,ue,K,hk,y,B,s0,s1,s11,s2,s21,s4]
       ·have s46:1≤e:=by have:=F;omega
        have s47:=hv s4
        linarith only[lev,F,I,D,J,A,ue,ya,K,hk,rv,y,s1,s11,s2,s21,s41,s47]
      ·linarith only[lev,F,I,D,J,A,uv,K,hk,rv,y,B,s1,s11,s2,s21,s3]
     ·linarith only[lev,F,I,D,J,A,uv,ue,cm,K,hk,rv,y,B,s0,s1,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hL
  have J:=h.q.hc
  have K:=h.b0
  have M:=h.oddLimit
  have N:=h.so
  have Q:=h.bi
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
   ·linarith only[lev,D,K,B,A,uv,ue,ya,J,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,K,B,N,A,ut,uv,ya,J,F,I,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,K,B,N,A,ut,uv,ya,J,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,D,K,B,A,uv,ue,ya,J,F,I,hg,high.eq,high.w2,lm,la,y]
   ·linarith only[lev,D,K,B,A,uv,ue,ya,J,F,high.eq,high.w2,lm,la,y,l,M]
   ·obtain s0|s0:=ubS R (by decide) 22
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=ubS R (by decide) 21;linarith only[lev,K,h.q.hv.1,h.q.ha,B,N,A,ut,ya,J,F,I,hg,high.eq,y,t,s3];linarith only[lev,D,K,A,ut,ya,J,F,I,hg,high.eq,la,y,t,s1,s2,s3];linarith only[lev,K,h.q.hv.1,B,N,A,ut,ya,J,F,I,hg,high.eq,la,y,t,s2]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,K,B,N,A,ut,ya,J,F,I,hg,high.eq,la,y,t,s11,s13]
    ·linarith only[lev,D,K,N,A,ut,uv,ya,J,cm,F,I,high.eq,high.w2,la,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·obtain s1|s1:=ubS R (by decide) 20;linarith only[lev,Q,h.q.ha,B,A,av,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s1];obtain s2|s2:=ubS (ubj a) (by decide) 0;obtain s3|s3:=step53 i 0;obtain s4|s4:=step53 a 0;obtain s5|s5:=step53 e 0;obtain s6|s6:=ubS R (by decide) 21;linarith only[lev,Q,h.q.ha,A,ut,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s5,s6];linarith only[lev,D,Q,A,ut,cm,F,high.w2,high.w5,g,y,t,l,s2,s5,s6];linarith only[lev,D,Q,A,ut,cm,F,high.eq,g,y,t,l,s0,s1,s2,s4,s5];linarith only[lev,D,Q,B,A,ut,cm,F,high.eq,lm,g,y,t,l,s0,s2,s4];linarith only[lev,Q,B,A,ut,cm,F,high.w2,high.w5,g,y,t,l,s1,s2,s3];linarith only[lev,D,Q,B,A,ut,ya,cm,F,high.eq,lm,g,y,t,l,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,Q,B,A,ut,ya,cm,F,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,B,A,ut,uv,ya,cm,F,I,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,D,K,B,A,uv,av,ya,cm,F,I,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   linarith only[lev,D,K,B,N,A,uv,ue,F,I,high.eq,high.w2,la,g,cg,y,M]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   linarith only[lev,D,K,B,A,uv,ue,F,I,high.eq,high.w2,lm,la,g,cg,y,M]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,K,B,N,A,uv,ue,cm,F,I,high.eq,high.w2,la,cg,y,M]
end
section
