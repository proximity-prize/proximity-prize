import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uvB
namespace ProximityPrize.SubmissionBinaryLower.uAoV
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower.uAoV
open ProximityPrize.SubmissionBinaryLower.uAoV
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9


section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSg:Rules53 .p 32 ⟨48595782181440,48595782181440,-81784100749184,13465480935724,27426569438868,-40892050374592,-12067777119508,0,4561084674908,81784100749184,743952391168,1096001290560,-13132816848238,0,855670904869,751417289778,1242646893238⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.he.1
  have u0:=h.q.hr
  have u1:=h.q.hv.2
  have u4:=h.pay.pole.1
  have u6:=h.limit
  have u7:=h.q.hv.1
  have u9:=h.q.hi
  have v0:=hz.hw
  have v1:=h.pay.pos
  have v3:=hz.hv
  have v6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨s,m,m0,s0⟩|⟨s,m,m0,s0,d1⟩|⟨s,m⟩|⟨s,m,m0⟩|⟨s,m⟩|⟨s,m,m0⟩|⟨s,m,m0⟩|⟨s,m⟩
  ·linarith only[J,s,erz,ezr,n,u9,v1,u4,un,m,m0,s0]
  ·linarith only[J,s,erz,ezr,n,u9,v1,u4,un,m,m0,d1]
  ·rcases h.noGPay with j|⟨j,d0⟩|j
   ·rcases h.ucJ with ⟨l,e0⟩|⟨l,e0⟩|⟨l,e0,l0,j0⟩|⟨l,e0,l0,j0⟩|⟨l,e0,l0,j0⟩|⟨l,e0,l0,j0⟩|⟨l,e0,l0,j0⟩
    ·rcases h.cash67 with o|⟨o,h0⟩;exact q1 Afw 1 o l;linarith only[J,ezr,u0,y,az,j,n,v0,h0,erz,t,x,m,v1,s]
    ·linarith only[J,u7,h.so,u6,u1,n,h.b0,e0,v1,l,ut,t,x,m,j,s]
    ·rcases h.ucM with o|o|o|o|⟨o,h0⟩|o|o|o;exact q1 Afw 0 o l;exact q3 AfA 1 o e0;linarith only[J,j0,ezr,y,erz,n,v0,u4,un,t,x,m,o,s];linarith only[J,o,erz,u1,n,v0,y,u0,l,ut,t,x,m,u6,s];linarith only[J,u6,u7,u1,n,ezr,erz,h0,u4,un,t,x,m,y,s];linarith only[J,o,u1,ezr,erz,n,y,l0,l,ut,t,x,m,s];linarith only[J,o,erz,ezr,u6,n,y,un,u4,u1,t,x,m,u7,s];linarith only[J,o,erz,ezr,u6,n,y,u7,u0,ut,t,x,m,u1,s]
    ·rcases h.vCases with o|⟨o,h0,o0,r0,a1,z0⟩
     ·rcases h.zero66 with a0|a0|a0|a0;exact q1 Afw 0 a0 l;exact q3 AfA 0 e0 a0;rcases h.ufO l e0 with ⟨d,alignedPay⟩|⟨⟨d,x0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with k0|k0;linarith only[J,j0,u0,y,j,n,ezr,erz,u4,un,t,x,m,k0,s];linarith only[J,k0,v0,u6,u0,ut,n,u1,l,erz,t,x,m,y,s];rcases alignedPay with k0|⟨k0,r1⟩;linarith only[J,j0,erz,y,u0,n,ezr,j,u4,un,t,x,m,k0,s];linarith only[J,u6,r1,u1,y,n,ezr,erz,u4,un,t,x,m,u7,s];linarith only[J,j0,d,y,u0,n,o,erz,l,ut,t,x,m,s];rcases alignedPay with k0|k0;linarith only[J,erz,u0,y,j,n,ezr,j0,u4,un,t,x,m,k0,s];linarith only[J,k0,y,erz,u0,n,o,u6,l,ut,t,x,m,u1,s];rcases alignedPay with k0|k0;linarith only[J,erz,y,j0,u0,n,ezr,j,u4,un,t,x,m,k0,s];linarith only[J,k0,y,u6,u0,n,ezr,erz,l,ut,t,x,m,u1,s];linarith only[J,j0,a0,ez,j,n,l0,o,l,ut,t,x,m,erz,s]
     ·obtain ⟨ve,vr,vw,_⟩:=v3 o
      exact q7 AfI 9 vr y j l0 o u1 vw s
    ·linarith only[J,j0,u1,ezr,n,erz,l0,l,ut,t,x,m,s]
    ·rcases h.vCases with o|⟨o,h0,o0,r0,a1,z0⟩
     ·rcases h.zero66 with a0|a0|a0|a0;exact q1 Afw 0 a0 l;exact q3 AfA 0 e0 a0;rcases h.ufO l e0 with ⟨d,alignedPay⟩|⟨⟨d,x0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with k0|k0;linarith only[J,j0,erz,re,k0,n,ezr,o,j,ut,t,x,m,u0,s];linarith only[J,u0,k0,y,u7,u6,n,l,erz,ut,t,x,m,u1,s];rcases alignedPay with k0|⟨k0,r1⟩;linarith only[J,j0,k0,j,erz,y,n,ezr,u4,un,t,x,m,u0,s];linarith only[J,erz,u1,u6,y,n,ezr,r1,u0,u7,t,x,m,ut,s];linarith only[J,j0,d,y,ezr,n,erz,u1,u0,l,ut,t,x,m,s];rcases alignedPay with k0|k0;linarith only[J,j0,erz,y,u0,n,ezr,j,u4,un,t,x,m,k0,s];linarith only[J,k0,ezr,y,u1,n,erz,u6,u0,l,ut,t,x,m,s];rcases alignedPay with k0|k0;linarith only[J,j0,erz,u4,un,n,y,j,ezr,u0,t,x,m,k0,s];linarith only[J,k0,ezr,u1,n,erz,u6,u0,l,ut,t,x,m,y,s];linarith only[J,j0,ez,erz,j,n,o,a0,l0,l,ut,t,x,m,s]
     ·obtain ⟨ve,vr,vw,_⟩:=v3 o
      exact q7 AfI 10 vw y j o vr l0 u1 s
    ·rcases h.vCases with o|⟨o,h0,o0,r0,a1,z0⟩
     ·rcases h.zero66 with a0|a0|a0|a0;exact q1 Afw 0 a0 l;exact q3 AfA 0 e0 a0;rcases h.ufO l e0 with ⟨d,alignedPay⟩|⟨⟨d,x0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with k0|k0;linarith only[J,j0,erz,k0,o,n,ut,re,j,ezr,t,x,m,u0,s];linarith only[J,u0,k0,ut,u6,n,l,erz,u7,y,t,x,m,u1,s];rcases alignedPay with k0|⟨k0,r1⟩;linarith only[J,j0,erz,u0,y,n,ezr,j,u4,un,t,x,m,k0,s];linarith only[J,r1,ut,u6,y,n,ezr,u1,u0,u7,t,x,m,erz,s];linarith only[J,j0,d,y,n,erz,u1,u0,l,ut,t,x,m,ezr,s];rcases alignedPay with k0|k0;linarith only[J,j0,erz,y,u0,n,ezr,j,u4,un,t,x,m,k0,s];linarith only[J,u6,k0,y,n,erz,u1,u0,l,ut,t,x,m,ezr,s];rcases alignedPay with k0|k0;linarith only[J,j0,erz,y,u0,n,ezr,j,u4,un,t,x,m,k0,s];linarith only[J,u6,k0,y,n,erz,u1,u0,l,ut,t,x,m,ezr,s];linarith only[J,j0,ez,erz,j,n,o,a0,l0,l,ut,t,x,m,s]
     ·obtain ⟨ve,vr,vw,_⟩:=v3 o
      exact q7 AfI 11 y j o vr vw l0 u1 s
   ·rcases h.cash67 with l|⟨l,e0⟩;exact q1 Afw 1 l j;linarith only[J,v6,u0,y,ezr,n,v0,e0,erz,v1,t,x,m,av,s]
   ·rcases h.ucJ with ⟨l,e0⟩|⟨l,e0⟩|⟨l,e0,l0,j0⟩|⟨l,e0,l0,j0⟩|⟨l,e0,l0,j0⟩|⟨l,e0,l0,j0⟩|⟨l,e0,l0,j0⟩
    ·rcases h.cash67 with o|⟨o,h0⟩;exact q1 Afw 1 o l;linarith only[J,j,ezr,u7,az,n,v0,h0,erz,u1,t,x,m,av,s]
    ·linarith only[J,j,u6,ez,ezr,u1,n,e0,u4,un,t,x,m,u9,s]
    ·rcases h.ucM with o|o|o|o|⟨o,h0⟩|o|o|o;exact q1 Afw 0 o l;exact q3 AfA 0 e0 o;linarith only[J,j0,ezr,y,erz,n,v0,u4,un,t,x,m,o,s];linarith only[J,o,erz,u1,n,v0,y,u0,l,ut,t,x,m,u6,s];linarith only[J,u0,erz,u1,n,u4,u7,h0,ezr,u6,t,x,m,y,s];linarith only[J,o,u1,ezr,erz,n,y,l0,l,ut,t,x,m,s];linarith only[J,o,u1,u4,n,y,u7,erz,ezr,un,t,x,m,u6,s];linarith only[J,o,u1,ezr,u4,n,y,u7,u6,un,t,x,m,erz,s]
    ·rcases h.vCases with o|⟨o,h0,o0,r0,a1,z0⟩
     ·rcases h.zero66 with a0|a0|a0|a0;exact q1 Afw 0 a0 l;exact q3 AfA 0 e0 a0;rcases h.ufO l e0 with ⟨d,alignedPay⟩|⟨⟨d,x0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with k0|k0;linarith only[J,u0,y,erz,n,ezr,d,u4,u7,t,x,m,k0,s];linarith only[J,k0,u7,u0,y,n,erz,u6,l,ut,t,x,m,u1,s];rcases alignedPay with k0|⟨k0,r1⟩;linarith only[J,x0,y,u0,n,ezr,erz,u4,un,t,x,m,k0,s];linarith only[J,u6,r1,erz,y,n,ezr,u1,l,ut,t,x,m,u0,s];linarith only[J,j0,d,y,erz,n,ezr,u4,un,t,x,m,u0,s];rcases alignedPay with k0|k0;linarith only[J,d,u0,y,erz,n,ezr,j0,u4,un,t,x,m,k0,s];linarith only[J,k0,erz,y,u1,n,ezr,u6,l,ut,t,x,m,u0,s];rcases alignedPay with k0|k0;linarith only[J,d,y,j0,u0,n,ezr,erz,u4,un,t,x,m,k0,s];linarith only[J,k0,y,u6,erz,n,ezr,u1,l,ut,t,x,m,u0,s];rcases h.zero67 with d|d|d|⟨d,x0⟩|d|d|d;exact q1 Afw 0 d l;exact q3 AfA 1 d e0;linarith only[J,u7,u0,y,n,a0,d,l,ut,t,x,m,erz,s];linarith only[J,re,y,u9,a0,erz,n,o,d,l,ut,t,x,m,s];linarith only[J,j0,d,y,re,n,o,erz,l,ut,t,x,m,s];linarith only[J,d,a0,erz,y,n,o,j0,u0,l,ut,t,x,m,s];linarith only[J,d,a0,u9,u0,n,o,l0,l,ut,t,x,m,erz,s]
     ·obtain ⟨ve,vr,vw,_⟩:=v3 o
      linarith only[J,j0,vr,ez,erz,n,u9,u1,uv,ut,t,x,m,h0,s]
    ·linarith only[J,j0,u1,ezr,n,erz,l0,l,ut,t,x,m,s]
    ·rcases h.vCases with o|⟨o,h0,o0,r0,a1,z0⟩
     ·rcases h.ufO l e0 with ⟨a0,alignedPay⟩|⟨⟨a0,n0⟩,alignedPay⟩|⟨a0,alignedPay⟩|⟨a0,alignedPay⟩|⟨a0,alignedPay⟩;rcases alignedPay with d|d;linarith only[J,v0,ut,y,n,a0,u0,l,erz,t,x,m,d,s];linarith only[J,u0,d,u6,ez,y,n,u7,erz,l,ut,t,x,m,s];rcases alignedPay with d|⟨d,x0⟩;linarith only[J,d,n0,u0,erz,n,ezr,u4,un,t,x,m,y,s];linarith only[J,u1,x0,u6,u0,erz,n,ezr,u4,u7,t,x,m,y,s];linarith only[J,j0,a0,y,ezr,n,erz,u1,u0,l,ut,t,x,m,s];rcases alignedPay with d|d;linarith only[J,j0,a0,y,u0,n,ezr,erz,u4,un,t,x,m,d,s];linarith only[J,d,ezr,y,u1,n,erz,u6,u0,l,ut,t,x,m,s];rcases alignedPay with d|d;linarith only[J,j0,a0,u4,un,n,y,erz,ezr,u0,t,x,m,d,s];linarith only[J,d,ezr,u1,n,erz,u6,u0,l,ut,t,x,m,y,s]
     ·obtain ⟨ve,vr,vw,_⟩:=v3 o
      linarith only[J,j0,erz,ez,u1,n,u9,vr,uv,ut,t,x,m,h0,s]
    ·rcases h.vCases with o|⟨o,h0,o0,r0,a1,z0⟩
     ·rcases h.ufO l e0 with ⟨a0,alignedPay⟩|⟨⟨a0,n0⟩,alignedPay⟩|⟨a0,alignedPay⟩|⟨a0,alignedPay⟩|⟨a0,alignedPay⟩;rcases alignedPay with d|d;linarith only[J,v0,ut,y,n,a0,u0,l,erz,t,x,m,d,s];linarith only[J,u0,d,u6,ez,y,n,u7,erz,l,ut,t,x,m,s];rcases alignedPay with d|⟨d,x0⟩;linarith only[J,n0,u0,y,n,ezr,erz,u4,un,t,x,m,d,s];linarith only[J,x0,u6,u0,y,n,ezr,erz,u4,u7,t,x,m,u1,s];linarith only[J,j0,a0,y,n,erz,u1,u0,l,ut,t,x,m,ezr,s];rcases alignedPay with d|d;linarith only[J,j0,a0,y,u0,n,ezr,erz,u4,un,t,x,m,d,s];linarith only[J,u6,d,y,n,erz,u1,u0,l,ut,t,x,m,ezr,s];rcases alignedPay with d|d;linarith only[J,j0,a0,y,u0,n,ezr,erz,u4,un,t,x,m,d,s];linarith only[J,u6,d,y,n,erz,u1,u0,l,ut,t,x,m,ezr,s]
     ·obtain ⟨ve,vr,vw,_⟩:=v3 o
      linarith only[J,j0,erz,ez,u1,n,u9,vr,uv,ut,t,x,m,h0,s]
  ·linarith only[J,u0,y,erz,v6,n,av,ezr,u4,un,v1,t,x,m0,s]
  ·rcases h.fix with j|⟨j,d0,f0⟩;rcases h.noGPay with l|⟨l,e0⟩|l;linarith only[J,u7,ez,az,v0,n,l,u1,v1,j,ut,t,x,m,s];exact q1 Afw 0 l j;linarith only[J,l,u0,h.q.ha,az,ez,n,erz,u1,j,ut,t,x,m,s];rcases h.cash67 with l|⟨l,e0⟩;exact q1 Afw 0 j l;linarith only[J,v6,y,ezr,u1,n,erz,e0,av,v0,t,x,m,u0,s]
  ·linarith only[J,kz,kwz,ez,n,u9,v1,uk,ut,t,m,m0,uv,s]
  ·linarith only[J,kz,kwz,ez,n,u9,v1,uk,ut,t,x,m0,uv,s]
  ·rcases h.vCases with j|⟨j,d0,f0,i0,y0,a2⟩
   ·linarith only[J,h.q.hK,h.q.he.2,kwz,ut,n,u9,uk,v1,j,t,x,m,s]
   ·obtain ⟨ve,vr,vw,_⟩:=v3 j
    linarith only[J,ut,ez,kwz,u9,n,kz,v1,j,t,x,m,uv,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.q.hX
  have t:=h.q.hc
  have x:=h.pay.pos
  have y:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases ucN cost hp with ⟨s,l⟩|⟨s,l,m0⟩|⟨s,l,m0⟩|⟨s,l⟩;rcases hf with j|j;linarith only[J,m,j,ie,uk,h.so,t,h.b0,x,uv,ut,h.q.hL,n,l,h.q.he.2,hg];linarith only[J,s,j,ie,h.so,h.q.ha,t,h.b0,y,m,x,av,ut,h.q.hL,n,l,hg];rcases hf with j|j;linarith only[J,h.so,l,ie,m,t,h.b0,j,x,uv,ut,h.q.hL,n,m0,y,hg];linarith only[J,h.so,l,ie,y,m,t,h.b0,av,j,x,h.pay.pole.1,un,h.q.hL,n,m0,hg];rcases hf with j|j;linarith only[J,x,h.so,j,ie,m,t,h.b0,hg,uv,ut,l,n,m0,y,s];linarith only[J,x,h.so,j,ie,y,m,t,h.b0,av,hg,un,h.pay.pole.1,l,n,m0,s];linarith only[J,hw,h.pay.floor,ie,h.q.he.2,her,gr,av,cm,m,uv,ut,h.q.hL,n,l,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.1
  have s:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[J,hk,n,h.so,h.q.ha,j,s,h.b0,ie,l,m,av,ut,wax0,hX,wax1,lmu,hg];linarith only[J,h.so,hk,l,j,s,h.b0,ie,m,uv,ut,wax0,hX,wax1,lmu,n,hg];rcases nu with j|j;linarith only[J,hk,n,h.so,h.q.ha,wax3,s,h.b0,ie,l,m,av,ut,hg,wax0,j,xmu,wax1];linarith only[J,h.so,hk,l,wax3,s,h.b0,ie,m,uv,ut,hg,wax0,j,xmu,n,wax1];rcases nu with j|j;linarith only[J,hk,n,h.so,h.q.ha,wax0,s,h.b0,ie,l,m,av,ut,hg,j,xmu,lmu,wax3];linarith only[J,h.so,hk,l,wax0,s,h.b0,ie,m,uv,ut,hg,j,xmu,lmu,n,wax3];linarith only[J,h.b0,re,ur,ie,g0x0,hk,h.so,l,m,uk,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[J,hk,n,h.so,h.q.ha,j,l,h.b0,ie,cm,m,av,ut,y,hX,xmu,lmu,g0x0];linarith only[J,h.so,hk,l,j,ie,h.b0,n,cm,m,ut,y,rv,xmu,lmu,ur,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have s:=h.q.hX
  have t:=h.q.hL
  have x:=h.q.hi
  have u1:=h.q.he.1
  have u2:=h.pay.pos
  have u5:=h.q.hv.1
  have u6:=h.q.ha
  have v1:=h.pay.floor
  have v2:=h.q.hc
  have v3:=high.w2
  have v4:=h.q.hp
  have v7:=h.q.hv.2
  have v8:=h.pay.pole.1
  have v9:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact q8 AfM 6 hw m h.b0 v7 u5 h.so u6 wax0 hg
   ·exact q8 AfM 7 u5 hw v7 u6 h.so h.b0 wax0 m hg
   ·linarith only[J,hw,m,ut,u5,u6,h.so,v2,h.b0,av,hg,ie,u2,wax1,s,wax2,wax0]
   ·obtain j|j:=ubS v4 (by decide) 14;linarith only[J,h.so,m,u6,ie,av,v2,h.b0,j,hg,u2,v8,u5,t,s,wax1,wax0];linarith only[J,j,v2,av,x,cm,m,h.b0,wax0,u2,u1,ut,t,s,wax1,h.so,ie]
   ·obtain j|j:=step53 r 25;linarith only[J,j,m,h.b0,u5,u6,v2,h.so,u2,hg,ie,av,ut,wax1,wax2,wax3,wax0];rcases h.uCases with l|⟨l,d,l0,j0,b1⟩;rcases h.vCases with o|⟨o,h0,o0,r0,a1,z0⟩;obtain n|n:=step53 k 19;linarith only[J,u2,u5,h.so,l,n,j,g0x0,h.b0,ie,cm,ut,wax1,wax2,wax3,wax0];linarith only[J,u1,j,x,n,l,g0x0,o,cm,u2,ut,wax1,wax2,wax3,wax0];linarith only[J,ie,h.so,x,l,h0,u2,v2,o,h.b0,hg,m,ut,wax1,wax2,wax3,wax0];linarith only[J,x,h.so,wax0,d,l0,v2,u1,uv,hg,h.b0,m,l,wax1,wax2,wax3,u2]
   ·obtain j|j:=step53 r 22;obtain l|l:=ubS v4 (by decide) 10;exact q9 AfO 10 v7 u5 l u6 m v9 h.b0 hg h.so wax0;exact q9 AfO 11 ie m u5 j u6 h.so h.b0 hg l wax0;rcases h.uCases with l|⟨l,d,l0,j0,b1⟩;rcases h.vCases with o|⟨o,h0,o0,r0,a1,z0⟩;obtain n|n:=ubS v4 (by decide) 11;linarith only[J,x,u2,h.so,cm,g0x0,h.b0,o,n,j,l,ut,t,wax1,wax2,wax0];obtain g0|g0:=step53 k 21;linarith only[J,cm,l,u2,ie,g0x0,h.so,n,h.b0,g0,ut,t,wax1,wax2,u5,wax0];linarith only[J,cm,n,u2,x,g0x0,o,u1,l,ut,t,wax1,wax2,g0,wax0];obtain n|n:=ubS v4 (by decide) 11;exact q6 AfG 23 m h0 v9 r0 hg n wax0;linarith only[J,m,v1,o,uv,cm,x,g0x0,n,ie,ut,t,wax1,wax2,h0,wax0];obtain o|o:=step53 k 21;obtain n|n:=step53 e 0;exact q9 AfO 12 m n o u5 h.so h.b0 hg l0 ie wax0;linarith only[J,m,n,o,uv,u2,h.b0,v2,h.so,hg,l0,d,l,t,wax1,wax2,wax0];rcases h.fix with n|⟨n,n0,q0⟩;exact q1 Afw 0 d n;rcases h.cash67 with g0|⟨g0,x0⟩;exact q1 Afw 0 d g0;obtain k0|k0:=step53 r 24;exact q5 AfE 8 m o l0 hg k0 wax0;linarith only[J,u2,k0,u1,m,l,g0x0,uv,x0,o,x,t,wax1,wax2,cm,wax0]
   ·rcases h.vCases with j|⟨j,d0,f0,i0,y0,a2⟩;rcases h.ubv high with ⟨l,d⟩|⟨l,d,l0,j0⟩|⟨l,d,l0,j0⟩|⟨l,d,l0,j0,b1⟩|⟨l,d,l0,j0,b1⟩;rcases h.cash67 with o|⟨o,h0⟩;exact q1 Afw 0 l o;linarith only[J,v1,cm,j,ie,m,g0x0,lm,h0,x,v3,av,wax1,s,wax2,wax0];linarith only[J,j0,j,u1,d,lm,m,g0x0,cm,u6,l,ut,wax1,s,wax2,wax0];linarith only[J,j0,m,cm,u6,g0x0,x,d,lm,l,ut,wax1,s,wax2,j,wax0];linarith only[J,j0,x,d,m,ie,g0x0,lm,cm,u1,l,ut,wax1,s,wax2,wax0];linarith only[J,j0,x,cm,u1,m,g0x0,ie,d,lm,l,ut,wax1,s,wax2,wax0];linarith only[J,j,v1,x,m,g0x0,ie,cm,v3,uv,ut,wax1,s,wax2,d0,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,d0⟩|⟨j,d0,f0,i0⟩|⟨j,d0,f0,i0⟩|⟨j,d0,f0,i0,y0⟩|⟨j,d0,f0,i0,y0⟩;rcases h.cash67 with l|⟨l,d⟩;exact q1 Afw 0 j l;rcases h.vCases with o|⟨o,h0,o0,r0,a1,z0⟩;obtain n|n:=ubS v4 (by decide) 10;linarith only[J,u5,n,v9,v1,lm,v2,u6,d,v3,v7,av,t,s,wax1,wax0];rcases h.uCases with g0|⟨g0,x0,n2,f3,g3⟩;obtain k0|k0:=h.byT74 26;obtain p0|p0:=step53 k 34;linarith only[J,u5,cm,m,p0,ie,n,g0x0,lm,d,k0,g0,t,s,wax1,wax0];linarith only[J,k0,x,u1,eq7,n,m,g0x0,o,d,p0,g0,t,s,wax1,cm];obtain p0|p0:=step53 k 34;linarith only[J,lm,g0,m,d,g0x0,cm,p0,ie,v1,n,t,s,wax1,u5,wax0];obtain v0|v0:=step53 T 110;obtain u0|u0:=h.byT74 27;linarith only[J,u1,g0,p0,u0,o,d,g0x0,cm,x,m,n,t,s,wax1,eq7];exact q2 Afy 17 u0 un v0;obtain u0|u0:=ubS (ubj a) (by decide) 0;obtain c1|c1:=h.byT74 27;exact q2 Afy 18 v0 c1 g0;linarith only[J,o,v1,u1,cm,m,g0x0,g0,c1,n,ay,x,t,s,wax1,u0,wax0];linarith only[J,o,v1,p0,v0,u0,v2,g0,ya,x,u1,cm,t,s,wax1,m,eq7];obtain k0|k0:=ubS v4 (by decide) 11;linarith only[J,m,cm,ie,k0,lm,g0x0,n2,d,v1,um,t,s,wax1,o,wax0];obtain p0|p0:=h.byT74 26;linarith only[J,p0,cm,m,high.w5,x,ie,g0x0,d,u1,um,t,s,wax1,k0,wax0];linarith only[J,um,u1,p0,o,high.w5,g0x0,ie,m,v1,k0,t,s,wax1,cm,wax0];exact q1 Afw 0 j a1;obtain l|l:=ubS v4 (by decide) 10;linarith only[J,i0,av,v7,lm,d0,v2,hg,v9,v8,un,t,s,wax1,l,wax0];rcases h.vCases with o|⟨o,h0,o0,r0,a1,z0⟩;obtain n|n:=step53 p 239;linarith only[J,i0,n,o,m,ie,g0x0,d0,cm,j,ut,t,s,wax1,l,wax0];linarith only[J,m,u1,o,l,g0x0,cm,x,wax0,j,ut,t,s,wax1,d0,n];linarith only[J,i0,m,v3,x,o,g0x0,ie,cm,uv,ut,t,s,wax1,h0,wax0];rcases h.vCases with l|⟨l,d,l0,j0,b1,t0⟩;linarith only[J,i0,cm,u6,lm,g0x0,x,d0,l,j,ut,t,s,wax1,m,wax0];exact q6 AfG 1 x f0 v3 v9 l d;linarith only[J,i0,x,cm,m,ie,d0,g0x0,u1,lm,j,ut,t,s,wax1,wax0];linarith only[J,i0,cm,u1,d0,m,g0x0,x,lm,j,ut,t,s,wax1,ie,wax0]
    ·linarith only[J,ge8,v1,m,lm,x,ie,g0x0,cm,v3,av,ut,t,s,wax1,uv]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,av,m,u1,g0x1,x,lm,h.b0,ie,h.so,u2,v8,un,t,s,y,g0x0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,d0,f0⟩|j;linarith only[J,x,g0x1,u1,j,u6,m,h.b0,ie,h.so,u2,av,ut,t,s,y,g0x0];linarith only[J,u2,g0x1,x,av,u1,m,v3,h.b0,ie,g0x0,v8,h.so,d0,f0,y,u6];linarith only[J,j,g0x0,x,lm,m,ie,v1,cm,v3,av,ut,t,s,y,uv]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,av,m,u1,x,g0x1,lm,h.b0,ie,h.so,u2,v8,un,t,s,y,cm]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
