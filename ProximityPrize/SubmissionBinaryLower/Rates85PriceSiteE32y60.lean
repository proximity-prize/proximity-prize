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
private abbrev JH:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem JD:FQ.allOk 1 JH=true:=by decide +kernel
private abbrev JI:List FQ.C:=[⟨[Qc3,QBe,WP,XM],[3,1,1,2]⟩]
private theorem Jy:FQ.allOk 3 JI=true:=by decide +kernel
private abbrev JO:List FQ.C:=[⟨[QY9,Qc3,Xfk,.ge (.mul 2 ZVY) (.add (.mul 3 QNF) QJ),WaE,Zh,Vs4,W1x],[(-4),5,3,1,(-4),3,3,6]⟩,⟨[QY9,Qc3,QT5,VbX,WaE,Zh,.le Qhe (.mul 2 QkT),.le XgC QW],[(-6),7,(-5),1,(-6),5,9,5]⟩,⟨[QY9,Qc3,QT5,VbX,WaE,Zh,Q2k,.le Qhe (.mul 2 QqQ)],[(-6),7,(-5),1,(-6),5,5,9]⟩]
private theorem Jz:FQ.allOk 7 JO=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDB9:EvenRules53 32 ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t;linarith only[h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,B,A,un,yn,h.q.hc,erz,t];linarith only[lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,B,A,un,ay,h.q.hc,erz,az,t];linarith only[lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,B,A,un,ay,h.q.hc,erz,az,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·linarith only[lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,h.q.hc,hg,s0]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.so,h.pay.pos,un,yn,h.q.hc,h.pay.floor,rb,hg,hw,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.bi
  have J:=h.so
  have K:=h.q.hi
  have M:=h.q.hv.2
  have N:=h.q.hp
  have Q:=h.q.hv.1
  have R:=h.b0
  have S:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases ubV hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·obtain s1|s1:=step53 e 0;linarith only[lev,K,R,Q,J,A,B,un,ay,S,hg,high.eq,la,s0,s1];obtain s2|s2:=step53 i 0;obtain s3|s3:=ubS N (by decide) 12;linarith only[lev,R,Q,D,J,A,B,un,yn,S,hg,high.eq,la,s0,s3];linarith only[lev,K,R,Q,D,J,A,B,un,ay,S,hg,high.eq,s0,s3];linarith only[lev,R,Q,D,J,A,B,un,yn,S,hg,high.eq,la,s0,s2]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.ubv high.toHigh53 with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩;exact jLb fun O=>FQ.f1 JD 0 s2 s3;obtain s4|s4:=step53 e 0;linarith only[lev,I,A,un,yn,cm,F,high.eq,high.w5,lm,s0,s1,s21,s31,s4];obtain s5|s5:=ubS (ubj a) (by decide) 1;obtain s6|s6:=step53 i 0;obtain s7|s7:=h.byT74 2;linarith only[lev,I,A,av,yn,cm,high.eq,high.w2,high.w5,s0,s1,s21,s31,s6,s7];linarith only[lev,I,D,un,ay,cm,F,high.eq,high.w5,lm,s0,s1,s31,s6,s7];obtain s7|s7:=ubS N (by decide) 10;linarith only[lev,I,D,A,un,yn,cm,high.eq,high.w2,lm,s0,s1,s21,s6,s7];linarith only[lev,I,A,un,ay,cm,high.eq,s0,s1,s21,s31,s4,s5,s6,s7];obtain s6|s6:=h.byT74 2;rcases h.uCases with s7|⟨s70,s71,s72,s73,s74⟩;linarith only[lev,I,M,A,ya,cm,high.w5,lm,s0,s1,s21,s31,s5,s6,s7];obtain s8|s8:=h.byT74 1;linarith only[lev,I,M,D,A,ya,cm,high.w5,lm,s0,s1,s21,s31,s5,s8];obtain s9|s9:=step53 i 0;linarith only[lev,I,D,A,ya,cm,high.w5,lm,s0,s1,s21,s31,s5,s70,s9];linarith only[lev,I,D,A,ya,cm,high.w5,lm,s0,s1,s31,s5,s70,s8,s9];obtain s7|s7:=step53 i 0;linarith only[lev,I,D,un,ya,cm,F,high.w5,lm,s0,s1,s31,s5,s6,s7];linarith only[lev,I,D,A,un,ya,cm,high.w5,lm,s0,s1,s31,s5,s6,s7]
    ·linarith only[lev,I,M,h.q.ha,B,un,yn,cm,high.eq,high.w2,s0,s1,s21,s22,s23]
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·obtain s4|s4:=step53 e 0;linarith only[lev,I,A,B,un,ay,cm,high.w5,lm,s0,s1,s21,s23,s3,s4];obtain s5|s5:=step53 i 0;obtain s6|s6:=ubS N (by decide) 12;obtain s7|s7:=ubS (ubj a) (by decide) 2;obtain s8|s8:=ubS N (by decide) 11;linarith only[lev,I,D,B,un,ay,cm,high.w5,lm,s0,s1,s23,s3,s5,s8];linarith only[lev,I,A,B,un,ay,cm,high.eq,high.w5,s0,s1,s23,s3,s7,s8];obtain s8|s8:=step53 a 6;obtain s9|s9:=ubS N (by decide) 11;exact jLb fun O=>FQ.f7 Jz 0 lev D ya lm s1 s5 s7 s9;linarith only[lev,I,A,B,un,cm,high.eq,high.w5,s0,s1,s23,s3,s7,s8,s9];exact jLb fun O=>FQ.f7 Jz 1 lev D high.eq high.w5 s1 s5 s6 s8;obtain s7|s7:=ubS (ubj a) (by decide) 4;linarith only[lev,I,B,un,ay,cm,F,high.eq,high.w5,s0,s1,s3,s4,s6,s7];obtain s8|s8:=step53 a 10;linarith only[lev,K,I,B,un,cm,F,high.eq,s0,s1,s3,s4,s6,s7,s8];obtain s9|s9:=ubS N (by decide) 13;exact jLb fun O=>FQ.f7 Jz 2 lev D high.eq high.w5 s1 s5 s8 s9;linarith only[lev,I,D,B,un,ay,cm,F,high.eq,high.w5,s0,s1,s3,s5,s9];exact jLb fun O=>FQ.f3 Jy 0 D s21 s3 s5
     ·have s36:1≤e:=by have:=K;omega
      linarith only[lev,I,D,B,un,ay,cm,high.eq,high.w2,high.w5,s0,s1,s23,s3,s31]
    ·linarith only[lev,I,M,A,B,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s23]
    ·linarith only[lev,I,M,A,B,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s23]
   ·linarith only[lev,R,D,J,A,B,un,ay,F,high.w2,high.w5,lm,la,s0,s11]
   ·rcases ubV hb0 (by have:=h.q.hH;omega) (7) with s2|s2
    ·linarith only[lev,K,R,D,J,A,B,un,ay,high.w5,lm,la,s1,s11,s2]
    ·rcases ubV hb0 (by have:=h.q.hH;omega) (8) with s3|s3
     ·linarith only[lev,K,R,D,J,A,B,un,ay,high.eq,lm,la,s1,s11,s3]
     ·linarith only[lev,K,D,J,A,B,un,ay,cm,high.w2,high.w5,lm,la,s11,s3]
   ·linarith only[lev,R,D,J,A,B,un,ay,cm,F,high.w2,high.w5,lm,la,s11]
