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
namespace ProximityPrize.SubmissionBinaryLower.uAod
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower.uAod
open ProximityPrize.SubmissionBinaryLower.uAod
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQe:Rules53 .a 256 ⟨37509918576056273123144591870246400,37509918576056273123144591870246400,-242298112333844351493334001953336320,37509918576056273123144591870246400,83639137590865902623522409106421760,-121149056166922175746667000976668160,0,0,16667744711099026186152191033516045,-10112828540025129987189766113280,4181956879543295131176120455321088,6272935319314942696764180682981632,-73260772012460337741625578152404772,11558367163883244346779086023474962,5876637043933603481387340546799308,8260162920471966528181840975681920,1670363561590005912515032606721910⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hX
  have y:=h.q.hv.2
  have u2:=h.pay.pos
  have u5:=h.q.he.1
  have u6:=h.pay.pole.1
  have u7:=h.q.hr
  have u8:=h.q.he.2
  have v1:=h.limit
  have v3:=h.q.hv.1
  have v4:=hz.hw
  have v5:=h.q.hi
  have v6:=h.pay.floor
  have v8:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨s,l,d,y0⟩|⟨s,l,d,y0,f1⟩|⟨s,l⟩|⟨s,l,d⟩|⟨s,l⟩|⟨s,l,d⟩|⟨s,l,d⟩|⟨s,l⟩
  ·linarith only[J,m,h.cz,u2,u6,un,ezr,erz,s,l,d,y0]
  ·linarith only[J,m,u8,h.b0,h.so,u2,u6,un,ezr,s,l,d,y0,f1]
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0
   ·linarith only[J,m,n,t,v3,y,h.cz,v1,u2,um,ut,ez,az,s,l,c0]
   ·rcases h.cash67 with x|⟨x,f0⟩;linarith only[J,m,n,t,u8,v3,y,h.cz,v1,re,ut,az,s,l,k0,x];linarith only[J,m,n,t,u5,u7,h.cz,v6,av,ez,ezr,erz,v4,s,l,f0]
   ·rcases h.ucJ with ⟨x,f0⟩|⟨x,f0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩
    ·rcases h.cash67 with o|⟨o,j0⟩;linarith only[J,m,n,t,u5,v3,y,h.cz,re,ut,erz,az,s,l,f0,o];linarith only[J,m,n,t,y,h.cz,v1,u2,re,ez,ezr,az,s,l,c0,j0]
    ·linarith only[J,m,n,t,u8,v3,y,h.cz,v1,u6,ezr,s,l,c0,f0]
    ·rcases h.ucM with o|o|o|o|⟨o,j0⟩|o|o|o;exact q1 Afw 1 x o;linarith only[J,m,n,t,u8,v5,y,h.cz,v1,u2,u6,ezr,s,l,l0,o];linarith only[J,m,n,t,u5,v3,y,u7,h.cz,ut,erz,s,l,x,l0,o];linarith only[J,m,n,t,u5,v3,y,h.cz,v1,ut,erz,s,l,x,o];linarith only[J,m,n,t,u5,y,h.cz,v1,u6,re,un,ezr,s,l,o,j0];linarith only[J,m,n,t,u5,y,u7,h.cz,ut,erz,v4,s,l,x,o0,o];linarith only[J,m,n,t,u5,y,h.cz,v1,re,ut,erz,v4,s,l,x,o];linarith only[J,m,n,t,y,u7,h.cz,v1,re,ut,erz,v4,s,l,x,o]
    ·rcases h.ufO x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;linarith only[J,m,n,t,u5,y,u7,h.cz,u6,ezr,erz,s,l,l0,o,j];linarith only[J,m,n,t,u5,v3,y,h.cz,v1,ut,erz,s,l,x,j];rcases alignedPay with j|⟨j,h0⟩;linarith only[J,m,n,t,v3,y,u7,h.cz,u6,un,ezr,s,l,l0,j0,j];linarith only[J,m,n,t,u5,y,h.cz,v1,u6,re,un,ezr,s,l,j,h0];linarith only[J,m,n,t,y,u7,h.cz,re,ut,ezr,erz,v4,s,l,l0,o];rcases alignedPay with j|j;linarith only[J,m,n,t,y,u7,h.cz,u6,ezr,erz,s,l,o0,l0,o,j];linarith only[J,m,n,t,y,u7,h.cz,v1,re,ut,ezr,erz,v4,s,l,j];rcases alignedPay with j|j;linarith only[J,m,n,t,u8,y,u7,h.cz,u6,ezr,erz,s,l,l0,o,j];linarith only[J,m,n,t,y,u7,h.cz,v1,re,ut,ezr,erz,v4,s,l,j]
    ·linarith only[J,m,n,t,v3,y,h.cz,ut,ezr,erz,s,l,x,o0,l0]
    ·rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩
     ·rcases h.ufO x f0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with d0|d0;linarith only[J,m,n,t,u5,y,u7,h.cz,u6,ezr,erz,s,l,l0,j,d0];linarith only[J,m,n,t,u5,v3,h.cz,v1,ut,ez,erz,s,l,x,d0];rcases alignedPay with d0|⟨d0,u0⟩;linarith only[J,m,n,t,y,u7,h.cz,u6,re,ezr,s,l,l0,o,h0,d0];linarith only[J,m,n,t,u5,y,u7,h.cz,v1,u6,un,ezr,s,l,d0,u0];linarith only[J,m,n,t,u5,y,u7,h.cz,ut,erz,v4,s,l,x,l0,j];rcases alignedPay with d0|d0;linarith only[J,m,n,t,u5,y,u7,h.cz,u6,ezr,erz,s,l,l0,j,d0];linarith only[J,m,n,t,y,u7,h.cz,v1,re,ut,ezr,erz,v4,s,l,d0];rcases alignedPay with d0|d0;linarith only[J,m,n,t,u5,y,u7,h.cz,u6,ezr,erz,s,l,l0,j,d0];linarith only[J,m,n,t,y,u7,h.cz,v1,re,ut,ezr,erz,v4,s,l,d0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
      rcases h.zero67 with j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 x j;linarith only[J,m,n,t,u5,v3,y,h.cz,un,rb,ezr,s,l,c0,j0,j];linarith only[J,m,n,t,u5,y,h.cz,ut,av,erz,s,l,l0,j0,vr,j];linarith only[J,m,n,t,v5,y,h.cz,u6,ezr,s,l,l0,j0,ve,vr,h0];linarith only[J,m,n,t,u5,y,h.cz,u6,ezr,erz,s,l,l0,j0,vr,j];linarith only[J,m,n,t,u5,y,h.cz,u6,ezr,erz,s,l,l0,j0,vr,j];linarith only[J,m,n,t,u5,y,h.cz,ut,ezr,erz,s,l,l0,j0,vr,j]
    ·rcases h.ufO x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;linarith only[J,m,n,t,u5,y,u7,h.cz,u6,ezr,erz,s,l,l0,o,j];linarith only[J,m,n,t,u5,v3,y,h.cz,v1,ut,erz,s,l,x,j];rcases alignedPay with j|⟨j,h0⟩;linarith only[J,m,n,t,u5,u7,h.cz,u6,ez,ezr,erz,s,l,l0,j0,j];linarith only[J,m,n,t,u5,y,u7,h.cz,v1,u6,un,ezr,s,l,j,h0];linarith only[J,m,n,t,u5,y,u7,h.cz,ut,ezr,erz,v4,s,l,l0,o];rcases alignedPay with j|j;linarith only[J,m,n,t,u5,y,h.cz,u6,re,ezr,erz,s,l,l0,o,j];linarith only[J,m,n,t,y,u7,h.cz,v1,re,ut,ezr,erz,v4,s,l,j];rcases alignedPay with j|j;linarith only[J,m,n,t,u5,y,u7,h.cz,u6,ezr,erz,s,l,l0,o,j];linarith only[J,m,n,t,y,u7,h.cz,v1,re,ut,ezr,erz,v4,s,l,j]
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0;linarith only[J,m,n,t,v3,y,v1,v6,um,ut,ez,az,s,l,d,c0];rcases h.cash67 with x|⟨x,f0⟩;linarith only[J,m,n,t,u5,v3,y,re,um,erz,az,s,l,d,k0,x];linarith only[J,m,n,t,y,u7,v1,u2,re,ezr,erz,az,s,l,d,f0];linarith only[J,m,n,t,y,u2,ut,av,ez,ezr,az,v4,s,l,d,c0]
  ·linarith only[J,m,n,t,v3,y,h.cz,v1,v6,re,rb,ez,ezr,az,s,l]
  ·rcases h.vCases with c0|⟨c0,k0,s0,m0,v0,l1⟩
   ·rcases h.fix with x|⟨x,f0,o0⟩;obtain o|o:=ubS v8 (by decide) 31;linarith only[J,m,n,u8,h.cz,u2,ut,uk,ez,kwz,s,l,d,x,o];rcases h.ucJ with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 x j;obtain d0|d0:=ubS (ubj a) (by decide) 0;linarith only[J,m,n,v5,h.b0,h.so,h.cz,u2,ut,ay,s,l,d,c0,x,o,h0,d0];obtain e0|e0:=step53 k 0;linarith only[J,m,n,h.b0,h.so,h.cz,u2,ut,ez,s,l,d,c0,x,o,e0];linarith only[J,m,n,u8,v5,h.cz,u2,ut,l,d,c0,x,o,e0];linarith only[J,m,n,h.q.hs,h.b0,h.so,h.cz,u2,u6,v6,av,ez,s,l,d,h0,n0];linarith only[J,m,n,u8,v3,y,h.b0,h.so,h.cz,u6,v6,av,s,l,d,h0,n0];linarith only[J,m,n,h.q.hs,h.b0,h.so,h.cz,u2,u6,v6,av,ez,s,l,d,h0,n0];linarith only[J,m,n,u8,v5,y,h.b0,h.so,h.cz,u2,ut,l,d,x,o,h0,q0];linarith only[J,m,n,h.q.hs,h.b0,h.so,h.cz,u2,u6,av,ez,s,l,d,h0,n0,q0];rcases h.cash67 with o|⟨o,j0⟩;exact q1 Afw 0 x o;rcases h.uCases with j|⟨j,h0,n0,q0,a1⟩;obtain d0|d0:=ubS v8 (by decide) 31;linarith only[J,m,n,u8,h.cz,u2,av,uk,ez,kwz,s,l,d,x,j0,d0];linarith only[J,m,n,h.b0,h.so,h.cz,u2,v6,ez,az,s,l,d,c0,o0,j,d0];obtain d0|d0:=ubS v8 (by decide) 31;linarith only[J,m,n,u8,h.cz,u2,uk,ez,kwz,s,l,d,j0,j,n0,d0];linarith only[J,m,n,u8,h.cz,u2,uv,uk,ez,s,l,d,j0,j,n0,d0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
    rcases h.neg hz with x|⟨x,f0⟩;linarith only[J,m,n,y,h.b0,h.so,h.cz,u2,ut,av,s,l,d,k0,m0,ve,x];obtain o|o:=ubS v8 (by decide) 32;linarith only[s,c0,ve,f0,o];linarith only[J,m,n,u5,v5,y,h.cz,v6,ut,av,s,l,d,k0,x,o]
  ·rcases h.vCases with c0|⟨c0,k0,s0,m0,v0,l1⟩
   ·rcases h.fix with x|⟨x,f0,o0⟩;obtain o|o:=ubS v8 (by decide) 31;linarith only[J,m,n,t,u8,u2,ut,uk,ez,kwz,s,l,d,x,o];rcases h.ucJ with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 x j;obtain d0|d0:=ubS (ubj a) (by decide) 0;obtain e0|e0:=step53 r 64;linarith only[J,m,n,t,h.b0,h.so,u2,ut,s,l,d,c0,x,o,e0];linarith only[J,m,n,t,u8,v5,u2,ut,ay,s,l,d,c0,x,h0,d0,e0];obtain e0|e0:=step53 k 0;obtain g0|g0:=step53 r 64;linarith only[J,m,n,t,h.b0,h.so,u2,ut,s,l,d,c0,x,o,g0];linarith only[J,m,n,t,u8,h.b0,h.so,u2,ut,ez,s,l,d,x,e0,g0];linarith only[J,m,n,t,u8,v5,u2,ut,l,d,c0,x,o,e0];linarith only[J,m,n,t,h.q.hs,h.b0,h.so,u2,u6,v6,av,ez,s,l,d,h0,n0];linarith only[J,m,n,t,u8,v5,y,h.q.hK,u6,av,s,l,d,h0,n0,q0];linarith only[J,m,n,t,h.q.hs,h.b0,h.so,u2,v6,ut,av,ez,s,l,d,h0,n0];linarith only[J,m,n,t,u8,v5,y,h.b0,h.so,u2,ut,l,d,x,o,h0,q0];linarith only[J,m,n,t,u8,v5,y,h.b0,h.so,u2,ut,l,d,x,o,h0,q0];rcases h.cash67 with o|⟨o,j0⟩;exact q1 Afw 0 x o;rcases h.uCases with j|⟨j,h0,n0,q0,a1⟩;obtain d0|d0:=ubS v8 (by decide) 31;linarith only[J,m,n,t,u8,u2,av,uk,ez,kwz,s,l,d,x,j0,d0];linarith only[J,m,n,t,u8,h.b0,h.so,u2,s,l,d,c0,x,j,d0];obtain d0|d0:=ubS v8 (by decide) 31;linarith only[J,m,n,t,u8,u2,uk,ez,kwz,s,l,d,j0,j,n0,d0];obtain e0|e0:=step53 T 10;linarith only[J,m,n,t,v5,uk,ez,s,l,d,c0,j0,j,n0,e0];obtain g0|g0:=step53 a 3;obtain r0|r0:=h.byT74 2;linarith only[J,m,n,t,u8,u2,av,uk,l,d,d0,e0,g0,r0];linarith only[J,m,n,t,u8,u2,av,uk,l,d,c0,d0,g0,r0];linarith only[J,m,n,t,u8,u2,uv,uk,ez,s,l,d,j0,j,d0,g0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
    rcases h.neg hz with x|⟨x,f0⟩;linarith only[J,m,n,t,y,h.b0,h.so,u2,ut,av,s,l,d,k0,m0,ve,x];obtain o|o:=ubS v8 (by decide) 32;linarith only[s,c0,ve,f0,o];linarith only[J,m,n,t,u5,v5,y,v6,ut,av,s,l,d,k0,x,o]
  ·linarith only[J,m,n,t,u8,h.q.ha,h.b0,h.so,h.cz,u2,u6,v6,uv,ez,kwz,s,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hv.2
  have y:=h.pay.floor
  have o:=h.pay.pos
  have d:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases ucN cost hp with ⟨s,l⟩|⟨s,l,m⟩|⟨s,l,m⟩|⟨s,l⟩;rcases hf with j|j;linarith only[J,h.q.hc,h.q.hL,n,t,h.q.hv.1,x,h.q.hK,h.b0,h.so,h.cz,y,ut,uv,av,hg,l,j];linarith only[J,h.q.hc,h.q.hL,n,t,x,h.q.ha,h.b0,h.so,h.cz,o,d,y,av,hg,s,l,j];rcases hf with j|j;linarith only[J,h.q.hc,h.q.hL,n,t,x,h.q.ha,h.q.hs,h.cz,o,y,uv,hg,lf,s,m,j];linarith only[J,h.q.hc,h.q.hL,n,t,x,h.q.ha,h.b0,h.so,h.cz,o,y,ut,av,hg,l,m,j];linarith only[J,n,t,x,h.q.ha,h.b0,h.so,h.cz,o,d,y,uv,cm,gr,her,s,l,m];linarith only[J,h.q.hL,n,t,x,h.b0,h.cz,d,y,uv,av,cm,ef,gr,her,hw,s,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have s:=h.pay.pos
  have u2:=h.q.hv.2
  have u4:=h.q.hi
  have u5:=h.q.hv.1
  have u6:=h.q.hc
  have u7:=h.pay.floor
  have u8:=h.q.ha
  have u9:=h.pay.pole.1
  have v0:=h.q.hK
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with n|n;linarith only[J,u6,l,u2,u8,h.b0,h.so,h.cz,s,u9,u7,av,hg,hs,lmu,xmu,wax0,wax1,n];linarith only[J,u6,l,u5,u2,v0,h.q.hs,h.cz,u7,um,ut,av,hg,hX,lmu,wax0,wax1,n]
   ·rcases nu with n|n;linarith only[J,u6,l,u2,u8,h.q.hs,h.cz,s,u7,ut,av,hg,hs,xmu,wax0,wax1,wax3,n];linarith only[J,u6,l,u5,u2,h.b0,h.so,h.cz,s,uv,rb,hg,hk,xmu,wax0,wax1,wax3,n]
   ·rcases nu with n|n;linarith only[J,u6,l,u4,u2,u8,v0,h.cz,s,av,rb,hg,hs,lmu,xmu,wax1,wax3,n];linarith only[J,u6,l,u4,u2,h.b0,h.so,h.cz,s,u9,uv,hg,hk,lmu,xmu,wax0,wax3,n]
   ·rcases nu with n|n
    ·linarith only[J,u6,l,u4,u2,u8,v0,h.cz,s,av,rb,hs,rv,lmu,xmu,wax0,wax2,n]
    ·rcases h.vCases with d|⟨d,f0,o0,l0,w0,c1⟩
     ·rcases uca nuq with o|⟨o,j0⟩;linarith only[J,l,u5,u2,u8,h.b0,h.so,h.cz,u7,uv,cm,rb,hk,g0x0,wax0,wax1,wax2,n,o];rcases h.cash67 with j|⟨j,h0⟩;obtain m|m:=step53 k (-1);linarith only[l,u5,h.q.hs,re,ie,hk,m];obtain x|x:=step53 i 0;obtain g0|g0:=step53 k 0;linarith only[J,h.b0,h.so,h.cz,s,re,ut,cm,ie,hk,g0x0,wax1,wax2,o,j,x,g0];linarith only[J,l,u4,h.cz,s,re,ut,cm,g0x0,wax1,wax2,d,o,j,g0];linarith only[J,l,u2,h.cz,s,re,ut,cm,g0x0,wax1,wax2,o,j,m,x];rcases h.uCases with m|⟨m,u0,h1,k1,m1⟩;linarith only[J,l,h.b0,h.so,h.cz,s,re,cm,hk,g0x0,wax1,wax2,d,o,j,m];obtain x|x:=step53 T 7;obtain g0|g0:=h.byT74 1;linarith only[J,l,h.cz,av,uk,cm,ie,hk,g0x0,wax0,wax1,wax2,d,h0,m,g0];linarith only[m,x,g0];obtain g0|g0:=h.byT74 1;linarith only[u5,uv,x,g0];linarith only[J,l,h.cz,s,re,um,uk,cm,g0x0,wax0,wax1,wax2,d,g0]
     ·have vr:=hv d
      rcases uca nuq with o|⟨o,j0⟩;linarith only[J,l,u4,u2,h.q.hs,h.cz,s,u9,av,cm,hk,g0x0,wax0,wax1,wax2,n,f0,o];obtain j|j:=h.byR74 0;exact q2 Afy 1 l vr j;obtain m|m:=step53 k 2;linarith only[J,u4,h.cz,s,ut,av,cm,ie,hk,g0x0,wax1,wax2,f0,l0,o,j,m];linarith only[J,l,u4,h.cz,s,u9,av,cm,ie,g0x0,wax1,wax2,f0,o,j,m]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with n|n
   ·linarith only[J,l,u4,u2,u8,v0,h.cz,s,u9,av,cm,hs,hL,lmu,xmu,g0x0,y,n]
   ·rcases uca nuq with d|⟨d,f0⟩
    ·linarith only[J,l,u5,u2,h.q.hs,h.cz,u9,u7,um,av,cm,hk,lmu,xmu,g0x0,y,n,d]
    ·rcases h.bucket hg with o|⟨o,j0⟩|⟨o,j0⟩|⟨o,j0⟩
     ·exact q1 Afw 5 g0x0 o
     ·linarith only[J,l,u5,u2,v0,h.q.hs,h.cz,h.limit,u7,re,av,rb,xmu,g0x0,y,d,f0,j0]
     ·rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩
      ·rcases h.cash67 with m|⟨m,u0⟩;obtain x|x:=step53 k (-1);linarith only[l,u5,h.q.hs,re,ie,hk,x];obtain g0|g0:=step53 i 0;obtain r0|r0:=step53 k 0;linarith only[J,h.b0,h.so,h.cz,s,re,ut,ie,hk,xmu,y,d,f0,o,j0,m,g0,r0];linarith only[J,l,u4,h.cz,s,re,ut,xmu,y,d,f0,o,j0,j,m,r0];linarith only[J,l,u2,h.cz,s,re,ut,xmu,y,d,f0,o,j0,m,x,g0];rcases h.uCases with x|⟨x,b1,n1,j1,e1⟩;linarith only[J,l,h.b0,h.so,h.cz,s,re,hk,xmu,y,d,f0,o,j0,j,m,x];obtain g0|g0:=step53 T 7;obtain r0|r0:=h.byT74 1;linarith only[J,l,u2,h.cz,av,uk,hk,xmu,y,d,f0,o,j0,j,u0,x,r0];linarith only[x,g0,r0];obtain r0|r0:=h.byT74 1;linarith only[um,g0,r0];linarith only[J,l,u2,h.cz,s,re,uk,ur,xmu,y,d,f0,o,j0,j,r0]
      ·have vr:=hv j
       obtain m|m:=h.byR74 0;exact q2 Afy 1 l vr m;obtain x|x:=step53 k 2;linarith only[J,h.b0,h.so,h.cz,u7,ut,av,ie,hk,xmu,y,d,f0,o,j0,h0,q0,m,x];linarith only[J,l,u4,u2,h.cz,s,ut,xmu,y,d,f0,o,j0,a1,m,x]
     ·linarith only[J,l,u4,u2,v0,h.cz,h.limit,s,ut,av,cm,rv,xmu,y,d,f0,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.he.2
  have n:=h.q.hv.2
  have s:=h.q.hX
  have d:=h.pay.pos
  have u1:=h.q.hL
  have u2:=h.q.ha
  have u3:=h.q.hv.1
  have u5:=high.w2
  have u6:=h.q.hc
  have u7:=h.pay.pole.1
  have u8:=h.pay.floor
  have v1:=high.w5
  have v4:=h.q.he.1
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
   ·linarith only[J,u6,m,n,u2,h.q.hs,h.cz,d,u7,av,hg,hw,l,wax0,wax1,wax2,wax3]
   ·exact q8 AfK 5 u3 n u2 h.b0 h.so hg hw l wax0
   ·linarith only[J,u6,s,m,u3,n,u2,h.b0,h.so,h.cz,u7,u8,av,hg,l,wax0,wax1,wax2]
   ·obtain x|x:=h.byR74 114;linarith only[m,u3,n,u2,h.b0,hg,la,l,wax0,x];rcases h.vCases with t|⟨t,f0,o0,l0,w0,c1⟩;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;linarith only[J,u1,s,m,h.b0,h.so,h.cz,d,ut,cm,g0x0,wax0,wax1,x,t,o];obtain j|j:=step53 r 231;linarith only[u3,n,h.b0,h.so,hg,l,wax0,t0,j];linarith only[J,u6,u1,s,m,n,h.b0,h.so,h.cz,d,ut,uv,l,wax0,wax1,t,t0,j];obtain o|o:=h.byR74 115;exact q6 AfG 20 m hg l wax0 f0 l0 o;linarith only[J,u1,s,m,h.q.hi,h.cz,d,ut,av,cm,ie,l,g0x0,wax0,wax1,f0,o]
   ·linarith only[J,u6,m,u3,n,h.b0,h.so,h.cz,u7,u8,av,hg,la,l,wax0,wax1,wax2,wax3]
   ·obtain x|x:=step53 r 178;linarith only[J,u6,u1,u3,n,u2,h.b0,h.cz,d,u7,av,hg,la,l,wax0,wax1,wax2,x];rcases h.vCases with t|⟨t,f0,o0,l0,w0,c1⟩;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;obtain j|j:=step53 k 165;exact q8 AfK 19 u3 n u2 h.b0 h.so hg l wax0 j;obtain d0|d0:=step53 i 0;linarith only[J,u6,u1,m,h.b0,h.cz,d,u7,ut,av,hg,la,l,wax0,wax1,wax2,t,d0];linarith only[J,u1,m,h.cz,d,ut,cm,g0x0,wax1,wax2,x,t,o,j,d0];linarith only[J,u6,u1,m,h.q.hi,n,h.b0,h.so,h.cz,d,av,hg,l,wax0,wax1,wax2,j0,t0];obtain o|o:=step53 r 180;exact q5 AfE 1 hg l wax0 f0 l0 o;linarith only[J,u1,m,h.q.hi,n,h.cz,d,ut,uv,cm,l,g0x0,wax0,wax1,wax2,f0,o]
   ·rcases h.ubv high with ⟨x,k0⟩|⟨x,k0,s0,m0⟩|⟨x,k0,s0,m0⟩|⟨x,k0,s0,m0,v0⟩|⟨x,k0,s0,m0,v0⟩;rcases h.cash67 with t|⟨t,f0⟩;linarith only[J,s,v4,u3,n,u2,h.cz,av,cm,lm,v1,g0x0,wax0,wax1,wax2,k0,t];rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;obtain j|j:=h.byR74 84;linarith only[J,u6,s,m,u3,n,u2,h.cz,u8,av,lm,u5,wax0,wax1,wax2,f0,j];rcases h.uCases with d0|⟨d0,u0,h1,k1,m1⟩;linarith only[J,s,m,h.cz,u8,cm,ie,lm,l,g0x0,wax0,wax1,wax2,f0,o,j,d0];obtain e0|e0:=h.byR74 85;linarith only[J,u6,s,m,u3,n,h.cz,u8,av,lm,v1,wax0,wax1,wax2,f0,h1,e0];linarith only[J,s,m,h.cz,u8,uv,cm,ie,lm,l,g0x0,wax0,wax1,wax2,f0,o,e0];linarith only[J,s,m,h.cz,av,cm,l,u5,v1,g0x0,wax0,wax1,wax2,f0,j0,p0,z0];obtain t|t:=h.byR74 84;linarith only[J,u6,s,m,n,u2,h.cz,u7,av,l,u5,wax0,wax1,wax2,k0,m0,t];rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;obtain j|j:=step53 p 798;linarith only[J,s,m,h.cz,ut,cm,ie,l,g0x0,wax0,wax1,wax2,x,k0,m0,t,j];obtain d0|d0:=step53 a 0;linarith only[J,s,v4,n,h.cz,u7,av,cm,l,u5,g0x0,wax0,wax1,wax2,m0,t,d0];linarith only[J,s,h.cz,ut,cm,l,g0x0,wax0,wax1,wax2,x,k0,s0,t,o,j,d0];linarith only[J,s,m,n,h.cz,ut,av,cm,l,u5,g0x0,wax0,wax1,wax2,m0,o,j0];rcases h.vCases with t|⟨t,f0,o0,l0,w0,c1⟩;linarith only[J,s,m,h.cz,ut,cm,lm,l,g0x0,wax0,wax1,wax2,x,k0,m0,t];linarith only[J,s,m,h.cz,ut,av,cm,l,u5,g0x0,wax0,wax1,wax2,s0,m0,t,f0];linarith only[J,s,v4,u3,n,h.cz,h.limit,u7,av,cm,u5,v1,g0x0,wax0,wax1,wax2,m0];linarith only[J,s,v4,u3,n,h.cz,h.limit,u7,av,cm,u5,v1,g0x0,wax0,wax1,wax2,m0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[J,u1,s,m,n,u2,h.cz,d,u8,ut,av,cm,lm,v1,g0x0,wax0,wax1]
    ·linarith only[J,u1,s,m,n,h.cz,d,u8,av,cm,lm,lb,u5,v1,g0x0,wax1,ge8]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u1,s,m,h.q.hi,n,h.q.hK,h.b0,h.cz,d,ut,av,la,l,u5,g0x0,g0x1,y]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u1,s,m,h.q.hi,n,u2,h.q.hs,h.cz,d,um,ut,l,u5,g0x0,g0x1,y]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u1,s,m,n,u2,h.q.hs,h.cz,d,u8,ut,av,cm,l,u5,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end


section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQg:Rules53 .a 64 ⟨6795913303973451082526313984,8308214524840706917287233120,-35455410786661863284835998720,6634832593518797804456265740,11092872799812133837961733620,-17727705393330931642417999360,-161080710454653278070048244,0,4924117959572970235033372064,2404351405836921871089366016,410076131230431323514022528,1011163982689661791286364032,-10218754482088914372123180448,2474389439277498446747376300,661905162591064770278192083,461720077843636391380657122,412398239879583074457896050⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.hv.2
  have d:=h.q.he.1
  have u2:=h.q.hr
  have u5:=h.pay.pole.1
  have u7:=h.limit
  have u9:=h.pay.pos
  have v2:=h.q.hv.1
  have v3:=h.q.he.2
  have v5:=h.q.hi
  have v6:=hz.hw
  have v8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨s,l,i0,y0⟩|⟨s,l,i0,y0,f1⟩|⟨s,l⟩|⟨s,l,i0⟩|⟨s,l⟩|⟨s,l,i0⟩|⟨s,l,i0⟩|⟨s,l⟩
  ·linarith only[J,m,h.b0,h.cz,u9,u5,un,ezr,erz,s,l,i0,y0]
  ·linarith only[J,m,h.b0,u9,u5,un,ezr,erz,s,l,i0,y0,f1]
  ·rcases h.fix with c0|⟨c0,k0,s0⟩
   ·rcases h.noGPay with a0|⟨a0,f0⟩|a0
    ·linarith only[J,m,n,x,v2,y,h.b0,h.cz,u9,ut,ez,az,v6,s,l,c0,a0]
    ·linarith only[J,m,n,x,v3,v2,y,h.b0,h.cz,u7,re,ut,az,s,l,c0,f0]
    ·rcases h.ucJ with ⟨o,j0⟩|⟨o,j0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩
     ·linarith only[J,m,n,x,d,v2,y,u2,h.b0,h.cz,um,erz,az,s,l,c0,j0]
     ·linarith only[J,m,n,x,v3,v5,y,u2,h.b0,h.cz,u7,u5,ezr,s,l,a0,j0]
     ·rcases h.ucM with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 c0 j;linarith only[J,m,n,x,v3,v5,y,h.b0,h.so,h.cz,u7,ut,ezr,s,l,p0,j];linarith only[J,m,n,x,d,v2,y,u2,h.b0,h.cz,u5,ezr,erz,s,l,p0,j];linarith only[J,m,n,x,d,v2,y,h.b0,h.cz,u7,ut,ezr,erz,s,l,c0,j];linarith only[J,m,n,x,d,u2,h.b0,h.cz,u7,ut,ez,ezr,erz,s,l,j,h0];linarith only[J,m,n,x,d,y,h.b0,h.cz,ut,ezr,erz,v6,s,l,c0,t0,j];linarith only[J,m,n,x,y,u2,h.b0,h.cz,u7,re,ut,ezr,erz,v6,s,l,j];linarith only[J,m,n,x,y,u2,h.b0,h.cz,u7,re,ut,ezr,erz,v6,s,l,j]
     ·rcases h.ucM with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 c0 j;linarith only[J,m,n,x,v3,v5,y,h.b0,h.cz,u7,re,ut,ezr,s,l,a0,j];linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,u5,un,ezr,s,l,t0,p0,j];linarith only[J,m,n,x,d,v2,y,h.b0,h.cz,u7,ut,ezr,erz,s,l,c0,j];linarith only[J,m,n,x,d,u2,h.b0,h.cz,u7,ut,ez,ezr,erz,s,l,j,h0];linarith only[J,m,n,x,d,u2,h.b0,h.cz,ut,ez,ezr,erz,v6,s,l,p0,j];linarith only[J,m,n,x,d,v2,y,h.b0,h.cz,u7,u5,un,ezr,erz,s,l,j];linarith only[J,m,n,x,d,v2,y,u2,h.b0,h.cz,u7,u5,ezr,erz,s,l,j]
     ·linarith only[J,m,n,x,v2,y,h.b0,h.cz,ut,ezr,erz,s,l,c0,t0,p0]
     ·rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩
      ·rcases h.neg hz with d0|⟨d0,u0⟩;rcases h.ufO o j0 with ⟨t,alignedPay⟩|⟨⟨t,b1⟩,alignedPay⟩|⟨t,alignedPay⟩|⟨t,alignedPay⟩|⟨t,alignedPay⟩;rcases alignedPay with g0|g0;linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,u5,ezr,erz,s,l,p0,t,g0];linarith only[J,m,n,x,d,v2,y,h.b0,h.cz,u7,ut,ezr,erz,s,l,c0,g0];rcases alignedPay with g0|⟨g0,d1⟩;linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,u5,un,ezr,s,l,p0,b1,g0];linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,u7,u5,un,ezr,erz,s,l,g0];linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,ut,ezr,erz,v6,s,l,p0,t];rcases alignedPay with g0|g0;linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,u5,un,ezr,s,l,p0,t,g0];linarith only[J,m,n,x,y,u2,h.b0,h.cz,u7,re,ut,ezr,erz,v6,s,l,g0];rcases alignedPay with g0|g0;linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,u5,ezr,erz,s,l,p0,t,g0];linarith only[J,m,n,x,y,u2,h.b0,h.cz,u7,re,ut,ezr,erz,v6,s,l,g0];rcases h.zero67 with t|t|t|⟨t,b1⟩|t|t|t;exact q1 Afw 1 c0 t;linarith only[J,m,n,x,v3,v5,y,h.b0,h.cz,u7,re,ut,ezr,s,l,a0,t];linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,u7,u5,ezr,erz,s,l,d0,t];linarith only[J,m,n,x,d,v2,y,h.b0,h.cz,u7,un,rb,ezr,s,l,d0,b1];linarith only[J,m,n,x,d,h.q.ha,h.b0,h.cz,u7,u5,av,ez,s,l,j,d0,t];linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,u5,un,ezr,s,l,a0,d0,t];linarith only[J,m,n,x,v5,y,u2,h.b0,h.cz,u7,u5,re,ezr,s,l,d0,t]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
       linarith only[J,m,n,x,v5,y,h.b0,h.cz,u5,ezr,s,l,a0,p0,h0,ve,vr]
     ·rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩
      ·rcases h.ufO o j0 with ⟨d0,alignedPay⟩|⟨⟨d0,u0⟩,alignedPay⟩|⟨d0,alignedPay⟩|⟨d0,alignedPay⟩|⟨d0,alignedPay⟩;rcases alignedPay with t|t;linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,u5,ezr,erz,s,l,p0,d0,t];linarith only[J,m,n,x,d,v2,y,h.b0,h.cz,u7,ut,ezr,erz,s,l,c0,t];rcases alignedPay with t|⟨t,b1⟩;linarith only[J,m,n,x,d,v2,h.b0,h.cz,u5,un,ez,ezr,s,l,p0,u0,t];linarith only[J,m,n,x,v2,y,u2,h.b0,h.cz,u7,ut,ezr,erz,s,l,t,b1];linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,ut,ezr,erz,v6,s,l,p0,d0];rcases alignedPay with t|t;linarith only[J,m,n,x,d,y,u2,h.b0,h.cz,u5,un,ezr,s,l,p0,d0,t];linarith only[J,m,n,x,d,v2,y,u2,h.b0,h.cz,u7,u5,ezr,erz,s,l,t];rcases alignedPay with t|t;linarith only[J,m,n,x,d,v2,y,u2,h.b0,h.cz,u5,ezr,erz,s,l,d0,t];linarith only[J,m,n,x,d,v2,y,u2,h.b0,h.cz,u7,u5,ezr,erz,s,l,t]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
       linarith only[J,m,n,x,v5,y,h.b0,h.cz,u5,rb,ezr,s,l,p0,h0,ve,vr]
   ·rcases h.cash67 with a0|⟨a0,f0⟩;linarith only[J,m,n,x,v3,v2,y,h.b0,h.cz,u7,re,ut,az,s,l,s0,a0];linarith only[J,m,n,x,y,u2,h.b0,h.cz,u7,u9,re,ezr,erz,az,s,l,f0]
  ·linarith only[J,m,n,x,y,h.b0,u9,re,ut,rb,ezr,erz,s,l,i0]
  ·linarith only[J,m,n,x,d,v2,u2,h.b0,h.cz,v8,rb,ez,ezr,erz,az,s,l]
  ·rcases h.vCases with c0|⟨c0,k0,s0,m0,v0,l1⟩
   ·rcases h.fix with a0|⟨a0,f0,o0⟩;obtain o|o:=h.byR74 7;linarith only[J,m,n,v3,h.b0,h.cz,u9,ut,uk,ez,kwz,s,l,i0,a0,o];rcases h.ucJ with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 a0 j;obtain d0|d0:=ubS (ubj a) (by decide) 0;obtain t|t:=step53 r 16;linarith only[J,m,n,h.b0,h.so,h.cz,u9,ut,s,l,i0,c0,a0,o,t];linarith only[J,m,n,v5,h.b0,h.cz,u9,ut,ay,s,l,i0,c0,a0,o,h0,d0,t];obtain t|t:=step53 k 0;obtain g0|g0:=step53 r 16;linarith only[J,m,n,h.b0,h.cz,u9,ut,kz,s,l,i0,c0,a0,o,g0];linarith only[J,m,n,v2,h.b0,h.so,h.cz,u9,ut,ez,s,l,i0,a0,t,g0];linarith only[J,m,n,v3,v5,h.b0,h.cz,u9,ut,s,l,i0,c0,a0,o,t];linarith only[J,m,n,v3,h.b0,h.so,h.cz,u9,ut,av,ez,s,l,i0,h0,n0,q0];linarith only[J,m,n,v3,v5,y,h.q.hs,h.b0,h.cz,u9,u5,av,s,l,i0,h0,n0];linarith only[J,m,n,h.q.hs,h.b0,h.so,h.cz,u9,v8,uv,rb,ez,s,l,i0,h0,n0];linarith only[J,m,n,v3,h.b0,h.so,h.cz,u9,ut,av,ez,s,l,i0,h0,n0,q0];linarith only[J,m,n,v3,h.b0,h.so,h.cz,u9,ut,av,ez,s,l,i0,h0,n0,q0];rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;obtain j|j:=h.byR74 7;linarith only[J,m,n,v3,h.b0,h.cz,u9,av,uk,ez,kwz,s,l,i0,a0,o0,j];obtain d0|d0:=h.byT74 0;exact q2 Afy 2 a0 o d0;obtain t|t:=step53 k 0;linarith only[J,m,n,h.b0,h.so,h.cz,u9,ez,s,l,i0,c0,o,j,d0,t];linarith only[J,m,n,v3,v5,h.b0,h.cz,u9,s,l,i0,c0,o,j,d0,t];rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 a0 j;obtain d0|d0:=h.byR74 7;linarith only[J,m,n,v3,h.b0,h.cz,u9,uk,ez,kwz,s,l,i0,a0,t0,h0,d0];obtain t|t:=step53 T 10;linarith only[J,m,n,v3,h.b0,h.cz,uk,ez,s,l,i0,c0,o,t0,h0,d0,t];linarith only[J,m,n,v3,h.b0,h.cz,u9,uv,uk,s,l,i0,c0,d0,t]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
    rcases h.neg hz with a0|⟨a0,f0⟩;linarith only[J,m,n,h.b0,h.so,h.cz,u9,ut,av,ez,s,l,i0,k0,m0,ve,a0];obtain o|o:=h.byR74 8;linarith only[s,c0,ve,f0,o];linarith only[J,m,n,d,v5,y,h.b0,h.cz,v8,ut,av,s,l,i0,k0,a0,o]
  ·linarith only[J,m,n,x,v3,h.q.ha,h.b0,h.so,u9,u5,v8,uv,ez,kwz,s,l,i0]
  ·linarith only[J,m,n,x,v3,h.q.ha,h.b0,h.so,h.cz,u9,u5,v8,uv,ez,kwz,s,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hv.2
  have y:=h.pay.pos
  have o:=h.pay.floor
  have d:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases ucN cost hp with ⟨s,l⟩|⟨s,l,m⟩|⟨s,l,m⟩|⟨s,l⟩;rcases hf with j|j;linarith only[J,h.q.hc,h.q.hL,n,t,h.q.hi,x,h.q.hK,h.b0,h.so,h.cz,y,d,um,hg,l,j];linarith only[J,h.q.hc,h.q.hL,n,t,x,h.q.ha,h.b0,h.so,h.cz,y,d,o,av,hg,s,l,j];rcases hf with j|j;linarith only[J,h.q.hc,h.q.hL,n,t,x,h.q.ha,h.q.hs,h.b0,h.cz,y,o,uv,hg,lf,s,m,j];linarith only[J,h.q.hc,h.q.hL,n,t,x,h.q.ha,h.b0,h.so,h.cz,y,o,ut,av,hg,l,m,j];linarith only[J,n,t,x,h.b0,h.so,h.cz,y,d,o,uv,av,cm,gr,her,s,l,m];linarith only[J,h.q.hL,n,t,x,h.b0,h.cz,d,o,uv,av,cm,ef,gr,her,hw,s,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have d:=h.pay.pos
  have u2:=h.q.hv.2
  have u4:=h.pay.floor
  have u5:=h.q.hi
  have u6:=h.q.hc
  have u7:=h.pay.pole.1
  have u8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with x|x;linarith only[J,u6,l,u2,h.q.ha,h.b0,h.so,h.cz,d,u4,ut,av,hg,hs,lmu,xmu,wax0,wax1,x];linarith only[J,u6,l,u5,u2,h.q.hs,h.b0,h.cz,u4,um,ut,av,hg,hk,hX,lmu,wax0,wax1,x]
   ·rcases nu with x|x;linarith only[J,u6,l,u2,h.q.ha,h.b0,h.so,h.cz,d,u4,ut,av,hg,hs,xmu,wax0,wax1,wax3,x];linarith only[J,u6,l,u5,u2,h.q.hK,h.q.hs,h.b0,h.cz,d,um,ut,hg,xmu,wax0,wax1,wax3,x]
   ·rcases nu with x|x;linarith only[J,u6,l,u2,h.q.ha,h.b0,h.so,h.cz,d,u7,u4,av,hg,hs,lmu,xmu,wax0,wax3,x];linarith only[J,u6,l,u2,h.b0,h.so,h.cz,d,u7,uv,rb,hg,hk,lmu,xmu,wax0,wax3,x]
   ·rcases nu with x|x
    ·linarith only[J,u6,l,u5,u2,h.b0,h.so,h.cz,h.limit,d,u7,re,av,cm,lmu,xmu,wax0,wax2,x]
    ·rcases h.vCases with a0|⟨a0,f0,o0,l0,w0,c1⟩
     ·rcases uca nuq with o|⟨o,j0⟩;linarith only[J,l,u8,u2,h.q.ha,h.b0,h.so,h.cz,u4,uv,cm,rb,hk,g0x0,wax0,wax1,wax2,x,o];rcases h.cash67 with j|⟨j,h0⟩;obtain m|m:=step53 k (-1);linarith only[l,u8,h.q.hs,re,ie,hk,m];obtain n|n:=step53 i 0;obtain s|s:=step53 k 0;linarith only[J,h.b0,h.so,h.cz,d,re,ut,cm,hk,g0x0,wax0,wax1,wax2,a0,j,n,s];linarith only[J,l,u5,h.b0,h.cz,d,re,ut,cm,hk,g0x0,wax1,wax2,a0,o,j,s];linarith only[J,l,u2,h.b0,h.cz,d,re,ut,cm,hk,g0x0,wax1,wax2,o,j,m,n];rcases h.uCases with m|⟨m,u0,h1,k1,m1⟩;obtain n|n:=h.byT74 0;exact q2 Afy 2 j m n;linarith only[J,l,h.b0,h.so,h.cz,d,re,cm,hk,g0x0,wax1,wax2,a0,o,m,n];obtain n|n:=step53 T 7;obtain s|s:=h.byT74 1;linarith only[J,l,h.b0,h.cz,re,av,uk,cm,ie,hk,g0x0,wax0,wax1,wax2,a0,h0,m,s];linarith only[m,n,s];obtain s|s:=h.byT74 1;linarith only[J,l,u2,h.b0,h.so,h.cz,d,av,ur,cm,hk,g0x0,wax1,wax2,o,h0,n,s];linarith only[J,l,h.b0,h.so,h.cz,d,re,uv,uk,cm,g0x0,wax1,wax2,o,m,s]
     ·have vr:=hv a0
      rcases uca nuq with o|⟨o,j0⟩;linarith only[J,l,u2,h.b0,h.so,h.cz,d,u7,u4,av,cm,hk,g0x0,wax0,wax1,wax2,x,f0,o];obtain j|j:=h.byR74 0;exact q2 Afy 1 l vr j;obtain m|m:=step53 k 2;linarith only[J,h.b0,h.so,h.cz,u7,u4,av,cm,ie,hk,g0x0,wax1,wax2,f0,l0,o,j,m];linarith only[J,l,u5,u2,h.b0,h.cz,d,u7,av,cm,hk,g0x0,wax1,wax2,f0,o,j,m]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with x|x
   ·linarith only[J,l,u8,u2,h.q.ha,h.b0,h.so,h.cz,u7,u4,av,cm,rb,hs,lmu,xmu,g0x0,y,x]
   ·rcases uca nuq with a0|⟨a0,f0⟩
    ·linarith only[J,l,u5,u2,h.b0,h.so,h.cz,d,um,ut,cm,hk,lmu,xmu,g0x0,y,x,a0]
    ·rcases h.bucket hg with o|⟨o,j0⟩|⟨o,j0⟩|⟨o,j0⟩
     ·exact q1 Afw 3 g0x0 o
     ·linarith only[J,l,u8,h.b0,h.so,h.cz,d,ut,uv,hk,rv,xmu,g0x0,y,a0,f0,j0]
     ·rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩
      ·rcases h.cash67 with m|⟨m,u0⟩;obtain n|n:=step53 k (-1);linarith only[l,u8,h.q.hs,re,ie,hk,n];obtain s|s:=step53 i 0;obtain r0|r0:=step53 k 0;linarith only[J,h.b0,h.so,h.cz,d,re,ut,hk,xmu,y,a0,f0,o,j0,j,m,s,r0];linarith only[J,l,u5,h.b0,h.cz,d,re,ut,hk,xmu,y,a0,f0,o,j0,j,m,r0];linarith only[J,l,u2,h.b0,h.cz,d,re,ut,hk,xmu,y,a0,f0,o,j0,m,n,s];rcases h.uCases with n|⟨n,b1,n1,j1,e1⟩;obtain s|s:=h.byT74 0;exact q2 Afy 2 m n s;linarith only[J,l,h.b0,h.so,h.cz,d,re,hk,xmu,y,a0,f0,o,j0,j,n,s];obtain s|s:=step53 T 7;obtain r0|r0:=h.byT74 1;linarith only[J,l,h.b0,h.cz,re,av,uk,ie,hk,xmu,y,a0,f0,o,j0,j,u0,n,r0];linarith only[n,s,r0];obtain r0|r0:=h.byT74 1;linarith only[um,s,r0];linarith only[J,l,u2,h.q.hs,h.b0,h.cz,d,uv,uk,xmu,y,a0,f0,o,j0,j,j1,r0]
      ·have vr:=hv j
       obtain m|m:=h.byR74 0;exact q2 Afy 1 l vr m;obtain n|n:=step53 k 2;exact q6 AfG 9 u5 ie hk j q0 m n;linarith only[J,l,u5,u2,h.b0,h.cz,d,ut,hk,xmu,y,a0,f0,o,j0,a1,m,n]
     ·linarith only[J,l,u8,u2,h.b0,h.so,h.cz,u4,ut,uv,av,cm,hk,rv,xmu,y,a0,f0,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=high.eq
  have s:=h.q.hv.2
  have t:=h.q.hX
  have x:=h.pay.pos
  have u0:=h.q.hL
  have u1:=high.w2
  have u3:=h.q.hc
  have u4:=h.q.ha
  have u5:=h.pay.pole.1
  have u6:=h.q.hv.1
  have u9:=h.pay.floor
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
   ·linarith only[J,u3,l,u4,h.q.hs,h.b0,h.cz,x,u5,av,hg,ie,hw,m,wax0,wax1,wax2,wax3]
   ·exact q8 AfK 6 u6 s u4 h.b0 h.so hg hw m wax0
   ·linarith only[J,u3,t,l,s,u4,h.b0,h.so,h.cz,x,u5,u9,av,hg,m,wax0,wax1,wax2]
   ·linarith only[J,u3,u0,t,l,h.q.hi,s,u4,h.b0,h.cz,x,u5,um,hg,la,m,wax0,wax1]
   ·linarith only[J,u3,l,s,h.b0,h.so,h.cz,x,u5,av,la,m,u1,wax0,wax1,wax2,wax3]
   ·obtain d|d:=h.byR74 21;linarith only[l,u6,s,u4,h.b0,hg,la,m,wax0,d];rcases h.vCases with n|⟨n,f0,o0,l0,w0,c1⟩;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;rcases h.ueM high with ⟨j,h0⟩|j|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;obtain d0|d0:=h.byT74 0;linarith only[J,u3,u0,l,s,h.b0,h.so,h.cz,x,av,hg,m,wax0,wax1,wax2,j,d0];linarith only[J,u0,l,h.b0,h.so,h.cz,x,cm,g0x0,wax0,wax1,wax2,d,n,o,d0];obtain d0|d0:=step53 i 0;linarith only[J,u3,u0,l,u4,h.b0,h.cz,x,ut,av,hg,la,m,wax0,wax1,wax2,n,d0];linarith only[J,u0,h.b0,h.cz,x,ut,cm,ie,m,g0x0,wax0,wax1,wax2,d,n,o,j,d0];linarith only[J,u3,u0,l,s,h.b0,h.so,h.cz,x,ut,hg,m,wax0,wax1,wax2,n,j,h0];linarith only[J,u3,u0,l,h.q.hi,s,h.b0,h.so,h.cz,x,ut,uv,m,wax0,wax1,wax2,d,n0];linarith only[J,u3,u0,l,s,h.b0,h.so,h.cz,x,ut,av,hg,m,wax0,wax1,wax2,n,t0];obtain o|o:=h.byR74 22;linarith only[l,hg,m,wax0,f0,l0,o];linarith only[J,u0,l,h.q.hi,h.b0,h.cz,x,ut,av,cm,ie,m,g0x0,wax0,wax1,wax2,f0,o]
   ·rcases h.ubv high with ⟨d,k0⟩|⟨d,k0,s0,m0⟩|⟨d,k0,s0,m0⟩|⟨d,k0,s0,m0,v0⟩|⟨d,k0,s0,m0,v0⟩;rcases h.cash67 with n|⟨n,f0⟩;linarith only[J,t,l,u6,h.b0,h.cz,av,cm,ie,lm,u1,high.w5,g0x0,wax0,wax1,wax2,k0,n];linarith only[J,t,l,h.q.hi,s,u4,h.b0,h.cz,u9,av,cm,lm,m,g0x0,wax0,wax1,wax2,f0];obtain n|n:=h.byR74 20;linarith only[J,u3,t,l,s,u4,h.b0,h.cz,u5,av,m,u1,wax0,wax1,wax2,k0,m0,n];rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;obtain j|j:=step53 p 158;linarith only[J,t,l,h.b0,h.cz,ut,cm,ie,m,g0x0,wax0,wax1,wax2,d,k0,m0,n,j];obtain d0|d0:=step53 a 0;linarith only[J,t,h.b0,h.cz,u5,av,cm,m,u1,g0x0,wax0,wax1,wax2,m0,n,o,j,d0];linarith only[J,t,h.b0,h.cz,ut,cm,m,g0x0,wax0,wax1,wax2,d,k0,s0,n,o,j,d0];linarith only[J,t,l,s,h.b0,h.cz,ut,av,cm,m,u1,g0x0,wax0,wax1,wax2,m0,o,j0];rcases h.vCases with n|⟨n,f0,o0,l0,w0,c1⟩;obtain o|o:=step53 i 0;linarith only[J,t,l,u4,h.b0,h.cz,ut,cm,lm,m,g0x0,wax0,wax1,wax2,d,m0,n,o];exact q3 AfA 10 l s k0 o;linarith only[J,t,l,h.b0,h.cz,ut,av,cm,m,u1,g0x0,wax0,wax1,wax2,s0,m0,n,f0];linarith only[J,t,h.q.he.1,u6,s,h.b0,h.cz,u5,um,av,cm,u1,high.w5,g0x0,wax0,wax1,wax2,m0];linarith only[J,t,h.q.he.1,u6,s,h.b0,h.cz,ut,cm,m,u1,high.w5,g0x0,wax0,wax1,wax2,d,m0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[J,u0,t,l,s,h.b0,h.cz,x,u9,ut,av,cm,lm,u1,high.w5,g0x0,wax0,wax1]
    ·linarith only[J,u0,t,l,s,h.b0,h.cz,x,ut,uv,av,cm,lm,lb,u1,g0x0,wax1,ge8]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u0,t,l,s,h.b0,h.so,h.cz,x,ut,av,la,m,u1,g0x0,g0x1,y]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u0,t,l,s,h.b0,h.so,h.cz,x,ut,av,la,m,u1,g0x0,g0x1,y]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u0,t,l,s,h.b0,h.so,h.cz,x,ut,av,la,m,u1,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
