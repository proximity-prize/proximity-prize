import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → f0
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofA3263x288
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgX:Rules53 .a 32 ⟨30000003000,10600397611,-29999997000,7484816471,15992632671,-23477433142,769719451,0,8024429180,27255329671,854635224,2788799831,-15090665610,3911725813,1140340250,249998776,651954285⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.he.1
  have d:=h.q.hv.1
  have u0:=h.q.hr
  have u1:=h.limit
  have u3:=h.q.hv.2
  have u7:=h.pay.pole.1
  have u9:=h.pay.pos
  have v3:=h.q.hi
  have v6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,n,u8,v9⟩|⟨m,n,u8,v9,y1⟩|⟨m,n⟩|⟨m,n,u8⟩|⟨m,n⟩|⟨m,n,u8⟩|⟨m,n,u8⟩|⟨m,n⟩
  ·linarith only[ζ,s,h.bi,h.cz,u9,u7,h.oddLimit,re,un,ue,yn,ezr,erz,m,n,u8,v9]
  ·linarith only[ζ,s,h.bi,u9,u7,h.oddLimit,re,un,ue,yn,ezr,erz,m,n,u8,v9,y1]
  ·rcases h.noGPay with v0|⟨v0,y2⟩|v0
   ·rcases h.ucJ with ⟨l,u5⟩|⟨l,u5⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩
    ·rcases h.cash67 with o|⟨o,v1⟩;exact j0 Y0 0 l o;linarith only[ζ,s,t,x,y,d,u3,h.q.ha,h.bi,h.cz,u9,av,ezr,erz,m,n,v1]
    ·linarith only[ζ,s,t,x,y,d,h.so,h.cz,u1,u9,ut,ez,m,n,v0,l,u5]
    ·rcases h.ucM with o|o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;linarith only[ζ,s,t,x,d,u0,h.bi,h.cz,u7,un,ezr,hz.hw,m,n,v2,u2,o];obtain j|j:=step53 a 10;linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,h.bi,h.cz,u1,u9,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,v1];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,v2,o];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o]
    ·rcases h.zero67 with o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,d,u0,h.bi,h.cz,u7,un,ez,ezr,m,n,u2,o,j];linarith only[ζ,s,t,x,y,d,u3,h.bi,h.cz,u1,ut,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,u0,h.bi,h.cz,u7,re,un,ez,ezr,m,n,u2,v1,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,ut,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,o];rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,u0,h.bi,h.cz,u7,re,un,ez,ezr,m,n,u2,o,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o]
    ·linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,v2,u2]
    ·rcases h.zero67 with o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,y,u0,h.bi,h.cz,u7,un,ez,ezr,m,n,u2,o,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j,u4];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,u3,u0,h.bi,h.cz,u7,re,un,ezr,m,n,u2,v1,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,ut,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,ut,erz,m,n,l,u2,o];rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,u3,u0,h.bi,h.cz,u7,re,un,ezr,m,n,u2,o,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,ut,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,o]
    ·rcases h.zero67 with o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,y,u0,h.bi,h.cz,u7,un,ez,ezr,m,n,u2,o,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j,u4];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,u3,u0,h.bi,h.cz,u7,re,un,ezr,m,n,u2,v1,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,ut,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,o];rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,y,u0,h.bi,h.cz,u7,un,ez,ezr,m,n,u2,o,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o]
   ·rcases h.cash67 with l|⟨l,u5⟩;exact j0 Y0 0 v0 l;linarith only[ζ,s,t,x,y,d,u3,h.q.ha,h.bi,h.cz,u9,av,ezr,erz,m,n,u5]
   ·rcases h.ucJ with ⟨l,u5⟩|⟨l,u5⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩
    ·rcases h.cash67 with o|⟨o,v1⟩;exact j0 Y0 0 l o;linarith only[ζ,s,t,x,y,d,u3,h.q.ha,h.bi,h.cz,av,erz,az,m,n,v0,v1]
    ·linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,m,n,v0,l,u5]
    ·rcases h.ucM with o|o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;linarith only[ζ,s,t,x,d,u0,h.bi,h.cz,u7,un,ezr,hz.hw,m,n,v2,u2,o];obtain j|j:=step53 a 10;linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,h.bi,h.cz,u1,u9,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,u0,h.bi,h.cz,u1,ut,ez,ezr,m,n,l,o,v1];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,v2,o];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o]
    ·rcases h.neg hz with o|⟨o,v1⟩;rcases h.zero67 with j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;rcases h.ucM with u6|u6|u6|u6|⟨u6,v8⟩|u6|u6|u6;exact j0 Y0 1 l u6;exact f0 Y1 0 u5 u6;linarith only[ζ,s,t,x,d,u0,h.bi,h.cz,u7,un,ez,ezr,m,n,u2,j,u6];linarith only[ζ,s,t,x,y,h.bi,h.cz,u1,ut,ez,erz,hz.hw,m,n,l,u2,u6];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,v8];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,u6];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u6];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u6];rcases h.ucM with u6|u6|u6|u6|⟨u6,v8⟩|u6|u6|u6;exact j0 Y0 1 l u6;exact f0 Y1 0 u5 u6;linarith only[ζ,s,t,x,y,d,u3,h.bi,h.cz,u7,un,ezr,m,n,u2,u4,u6];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u2,u6];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,v8];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,ut,erz,m,n,l,u2,u6];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u6];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u6];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,j];rcases h.ucM with u6|u6|u6|u6|⟨u6,v8⟩|u6|u6|u6;exact j0 Y0 1 l u6;exact f0 Y1 0 u5 u6;linarith only[ζ,s,t,x,u0,h.bi,h.cz,u7,re,un,ez,ezr,m,n,u2,j,u6];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u2,u6];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,v8];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,u6];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u6];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u6];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];rcases h.zero67 with j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,y,v3,u0,h.bi,h.cz,u1,u7,un,ezr,m,n,o,j];linarith only[ζ,s,t,x,d,u3,u0,h.bi,h.cz,u1,u7,un,ezr,m,n,o,u4];linarith only[ζ,s,t,x,y,u0,h.q.ha,h.bi,h.cz,u7,un,ez,ezr,m,n,o,j];linarith only[ζ,s,t,x,y,u0,h.bi,h.cz,u1,u7,un,ez,ezr,m,n,o,j];linarith only[ζ,s,t,x,y,u0,h.bi,h.cz,u1,u7,un,ez,ezr,m,n,o,j]
    ·linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,v2,u2]
    ·rcases h.zero67 with o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,y,u0,h.bi,h.cz,u7,un,ez,ezr,m,n,u2,o,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,u3,u0,h.bi,h.cz,u7,re,un,ezr,m,n,u2,v1,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,ut,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,ut,erz,m,n,l,u2,o];rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,u3,u0,h.bi,h.cz,u7,re,un,ezr,m,n,u2,o,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,ut,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,o]
    ·rcases h.zero67 with o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,y,u0,h.bi,h.cz,u7,un,ez,ezr,m,n,u2,o,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,u3,u0,h.bi,h.cz,u7,re,un,ezr,m,n,u2,v1,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,ut,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,o];rcases h.ucM with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;linarith only[ζ,s,t,x,y,u0,h.bi,h.cz,u7,un,ez,ezr,m,n,u2,o,j];linarith only[ζ,s,t,x,y,d,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o,j];linarith only[ζ,s,t,x,y,d,u3,u0,h.bi,h.cz,u1,ut,erz,m,n,l,u4];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,ut,ez,erz,m,n,l,u2,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,j];linarith only[ζ,s,t,x,y,d,u0,h.bi,h.cz,u1,ut,ez,erz,m,n,l,o]
  ·linarith only[ζ,s,t,x,d,u0,h.bi,u9,u7,h.pay.floor,re,av,ezr,erz,m,n,u8]
  ·linarith only[ζ,s,t,x,y,d,h.bi,h.cz,h.pay.floor,ut,rb,ez,ezr,erz,az,m,n]
  ·rcases h.vCases with v0|⟨v0,y2,y5,y3,y6,y0⟩
   ·rcases h.fix with l|⟨l,u5,v2⟩;obtain o|o:=h.byR74 3;linarith only[d,ez,kwz,m,o];rcases h.ucJ with ⟨j,u4⟩|⟨j,u4⟩|⟨j,u4,v4,v7⟩|⟨j,u4,v4,v7⟩|⟨j,u4,v4,v7⟩|⟨j,u4,v4,v7⟩|⟨j,u4,v4,v7⟩;exact j0 Y0 1 l j;obtain u6|u6:=ubS (ubj a) (by decide) 0;obtain v5|v5:=step53 r 8;linarith only[ζ,s,t,v3,h.bi,h.so,h.cz,u9,ut,m,n,u8,v0,l,o,v5];linarith only[ζ,s,t,v6,v3,h.bi,h.cz,u9,ut,ay,m,n,u8,v0,l,u4,u6,v5];obtain v5|v5:=step53 w 0;linarith only[ζ,s,t,v3,h.q.hK,h.bi,h.cz,u9,ut,m,n,u8,v0,l,o,v5];linarith only[ζ,s,t,v6,d,h.bi,h.so,h.cz,u9,ut,ez,m,n,u8,l,v5];linarith only[ζ,s,t,v6,v3,h.bi,h.so,h.cz,u9,ut,m,n,u8,v0,l,u4,v4];linarith only[ζ,s,t,v6,v3,h.bi,h.so,h.cz,u9,ut,m,n,u8,v0,l,u4,v4];linarith only[ζ,s,t,v6,v3,h.bi,h.so,h.cz,u9,ut,m,n,u8,v0,l,u4,v4];linarith only[ζ,s,t,v6,d,h.bi,h.so,h.cz,ut,ez,m,n,u8,l,u4,v4,v7];linarith only[ζ,s,t,v6,d,h.bi,h.so,h.cz,ut,ez,m,n,u8,l,u4,v4,v7];rcases h.uCases with o|⟨o,v1,y4,y7,y8⟩;obtain j|j:=h.byR74 3;linarith only[d,ez,kwz,m,j];linarith only[ζ,s,t,v6,v3,h.bi,h.so,h.cz,u9,m,n,u8,v0,l,o,j];rcases h.cash67 with j|⟨j,u4⟩;exact j0 Y0 0 l j;linarith only[ζ,s,t,v6,h.bi,h.cz,u9,uk,ez,kwz,m,n,u8,v0,o,y4,u4]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv v0
    rcases h.neg hz with l|⟨l,u5⟩;linarith only[ζ,s,t,v3,h.bi,h.cz,u9,u7,m,n,u8,v0,y3,y0,ve,l];linarith only[ζ,s,t,v3,h.bi,h.cz,u9,u7,kz,m,n,u8,v0,y0,ve,u5]
  ·linarith only[ζ,s,t,x,v3,h.bi,u9,ut,uv,uk,ez,kz,kwz,m,n,u8]
  ·linarith only[ζ,s,t,x,v3,h.bi,h.cz,u9,ut,uv,uk,ez,kz,kwz,m,n]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.pay.pos
  have x:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;linarith only[ζ,h.q.hL,s,h.q.hi,h.q.hv.2,h.bi,h.cz,t,h.pay.floor,ut,uv,av,uk,cm,hg,ie,j,m];linarith only[ζ,h.q.hL,s,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,t,x,av,cm,hg,ie,l,j,m];rcases hf with m|m;linarith only[ζ,h.q.hL,s,h.q.hv.2,h.bi,h.so,h.cz,t,um,ut,uv,cm,hg,ie,l,n,m];linarith only[ζ,h.q.hL,s,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,t,x,av,cm,hg,ie,j,n,m];linarith only[ζ,s,h.q.hi,h.bi,h.cz,t,ut,uv,cm,hg,ie,ef,gr,her,l,j,n];linarith only[ζ,h.q.hL,s,h.q.hv.2,h.bi,h.cz,x,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,l,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have s:=h.q.hc
  have x:=h.pay.pole.1
  have d:=h.q.he.1
  have u0:=h.q.hv.1
  have u1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,s,d,u0,h.q.ha,h.bi,h.so,h.cz,l,x,av,hg,ie,hs,hL,hX,wax0,wax1,j];linarith only[ζ,s,u1,h.bi,h.so,h.cz,l,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,s,d,u0,h.q.ha,h.bi,h.so,h.cz,l,x,av,hg,ie,hs,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,u1,h.bi,h.so,h.cz,l,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];rcases nu with j|j;linarith only[ζ,s,d,u0,h.q.ha,h.bi,h.so,h.cz,l,x,av,hg,ie,hs,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,u1,h.bi,h.so,h.cz,l,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,h.q.hi,h.bi,h.so,h.cz,l,x,uk,ur,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,d,u0,h.q.hr,h.q.ha,h.bi,h.so,h.cz,l,x,av,cm,ie,hs,lmu,xmu,g0x0,y,j];rcases h.bucket hg with m|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩;exact j0 Y0 2 g0x0 m;linarith only[ζ,h.bi,h.so,h.cz,l,ut,uv,ur,ue,ie,hk,rv,lmu,xmu,g0x0,y,j,n];rcases uca nuq with o|⟨o,u2⟩;linarith only[ζ,u1,h.bi,h.so,h.cz,l,um,ut,uv,ie,hk,lmu,xmu,y,j,m,n,o];linarith only[ζ,h.q.hi,h.bi,h.so,h.cz,l,x,uk,ur,ie,hk,rv,xmu,y,m,n,o,u2];linarith only[ζ,h.bi,h.so,h.cz,l,ut,uv,ur,ue,cm,ie,hk,rv,lmu,xmu,y,j,n]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have n:=h.q.hc
  have s:=h.q.hX
  have t:=h.q.hv.1
  have o:=h.q.hL
  have u1:=h.q.ha
  have u2:=h.pay.pos
  have u3:=h.pay.pole.1
  have u4:=h.q.he.1
  have u6:=high.w2
  have u7:=h.q.hv.2
  have u9:=h.q.he.2
  have v3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y2 0 t u7 u1 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y2 1 t u7 u1 h.b0 h.so hg hw j wax0
   ·linarith only[ζ,n,s,t,u1,h.so,h.cz,u2,u3,av,hg,ie,la,hw,j,wax0,wax1,wax2]
   ·linarith only[ζ,n,o,s,u4,t,u1,h.bi,h.so,h.cz,u2,u3,av,hg,ie,j,wax0,wax1]
   ·linarith only[ζ,n,u4,t,u1,h.bi,h.so,h.cz,u2,u3,av,hg,ie,j,wax0,wax1,wax2,wax3]
   ·obtain m|m:=step53 r 22;obtain l|l:=h.byR74 10;linarith only[u9,t,u7,u1,h.b0,h.so,hg,j,wax0,l];linarith only[t,u1,h.b0,h.so,hg,ie,j,wax0,m,l];rcases h.vCases with l|⟨l,u5,v4,v1,v5,v2⟩;rcases h.uCases with x|⟨x,v6,v7,v9,y0⟩;obtain v0|v0:=h.byR74 11;linarith only[ζ,n,o,h.q.hi,h.bi,h.cz,u2,u3,la,j,g0x0,wax0,wax1,wax2,m,l,x,v0];linarith only[ζ,n,o,u4,h.q.hi,h.bi,h.so,h.cz,u2,u3,g0x0,wax0,wax1,wax2,l,x,v0];linarith only[ζ,n,o,u4,h.bi,h.so,h.cz,u2,um,hg,ie,j,wax0,wax1,wax2,l,v6,v7];obtain x|x:=h.byR74 11;linarith only[u9,hg,j,wax0,u5,v1,x];linarith only[ζ,n,o,h.q.hi,h.bi,h.cz,u3,v3,ie,j,g0x0,wax0,wax1,wax2,l,u5,v2,x]
   ·rcases h.ubv high with ⟨m,d⟩|⟨m,d,u8,u0⟩|⟨m,d,u8,u0⟩|⟨m,d,u8,u0,v8⟩|⟨m,d,u8,u0,v8⟩;rcases h.cash67 with l|⟨l,u5⟩;exact j0 Y0 0 m l;linarith only[ζ,n,s,u4,h.q.hi,h.bi,h.cz,v3,av,ie,lm,j,u6,g0x0,wax0,wax1,wax2,u5];obtain l|l:=step53 p 53;linarith only[ζ,n,s,t,u7,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,m,d,u8,u0,l];obtain x|x:=step53 e 0;linarith only[ζ,n,s,t,u1,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,m,u0,x];linarith only[ζ,n,s,u7,u1,h.bi,h.cz,ut,lm,j,u6,g0x0,wax0,wax1,wax2,m,l,x];rcases h.vCases with l|⟨l,u5,v4,v1,v5,v2⟩;linarith only[ζ,n,s,u9,h.bi,h.cz,ut,lm,j,high.w5,g0x0,wax0,wax1,wax2,m,d,u0,l];linarith only[u9,h.q.hi,u6,u8,l,u5];linarith only[ζ,n,s,u9,t,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,m,d,u0];linarith only[ζ,n,s,u9,t,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,m,d,u0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[ζ,n,o,s,t,u7,h.bi,h.cz,v3,ut,av,ie,lm,j,u6,g0x0,wax0,wax1]
    ·linarith only[ζ,n,o,s,t,u7,h.bi,h.cz,v3,ut,av,ie,lm,j,u6,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,o,s,u4,h.bi,h.so,h.cz,u2,u3,un,av,ie,lm,j,u6,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,o,s,u4,h.bi,h.so,h.cz,u2,u3,un,av,ie,lm,j,u6,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,o,s,u4,h.bi,h.so,h.cz,u2,u3,un,av,ie,lm,j,u6,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofA3263x288


section ProofsLocalPay71PriceProofA3263x273
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgW:Rules53 .a 32 ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hi
  have t:=h.q.hL
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,m,o⟩|⟨j,l,m,o,u1⟩|⟨j,l⟩|⟨j,l,m⟩|⟨j,l⟩|⟨j,l,m⟩|⟨j,l,m⟩|⟨j,l⟩
  ·linarith only[ζ,n,s,h.q.hr,h.bi,h.so,h.cz,un,ut,ue,yn,ezr,kwz,l,o]
  ·linarith only[ζ,n,s,h.q.hr,h.bi,h.so,un,ut,ue,yn,ezr,kwz,l,o,u1]
  ·linarith only[ζ,n,t,h.q.he.1,s,d,h.q.hr,h.bi,h.cz,ut,yn,ezr,erz,j,l]
  ·linarith only[ζ,n,t,h.q.he.1,s,d,h.q.hr,h.bi,ut,yn,ezr,erz,j,l,m]
  ·linarith only[ζ,n,t,h.q.he.1,s,d,h.q.hr,h.bi,h.cz,ut,yn,ezr,erz,j,l]
  ·rcases h.vCases with y|⟨y,u4,u5,u2,u6,u0⟩
   ·obtain x|x:=h.byR74 3;linarith only[d,ez,kwz,j,x];linarith only[ζ,n,t,s,h.bi,h.so,h.cz,un,ut,uk,yn,j,m,y,x]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
    rcases h.neg hz with x|⟨x,u3⟩;linarith only[ζ,n,t,s,h.bi,h.cz,h.pay.pole.1,yn,j,m,y,u2,u0,ve,x];linarith only[ζ,n,t,s,h.bi,h.cz,h.pay.pole.1,yn,kz,j,m,y,u0,ve,u3]
  ·linarith only[ζ,n,t,s,h.bi,ut,av,uk,yn,ay,ez,kz,kwz,j,l,m]
  ·linarith only[ζ,n,t,s,h.bi,h.cz,ut,av,uk,yn,ay,ez,kz,kwz,j,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have t:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;linarith only[ζ,h.q.hL,t,s,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,uk,yn,cm,hg,j,m];linarith only[ζ,h.q.hL,t,s,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,cm,hg,l,j,m];rcases hf with m|m;linarith only[ζ,h.q.hL,t,s,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,yn,cm,hg,l,n,m];linarith only[ζ,h.q.hL,t,s,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,cm,hg,j,n,m];linarith only[ζ,s,h.bi,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,her,l,j,n];linarith only[ζ,h.q.hL,t,s,h.bi,h.cz,un,ut,uv,yn,cm,gr,her,hw,l,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.q.he.2
  have x:=h.q.hc
  have u0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[ζ,x,m,l,u0,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,hk,hL,wax0,wax1,j];linarith only[ζ,x,m,l,h.bi,h.so,h.cz,un,ut,uv,yn,hg,hk,hL,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[ζ,x,m,l,u0,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,hk,wax0,wax1,wax3,j];linarith only[ζ,x,m,l,h.bi,h.so,h.cz,un,ut,uv,yn,hg,hk,wax0,wax1,wax3,j]
   ·rcases nu with j|j;linarith only[ζ,x,m,l,u0,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,hk,wax0,wax1,wax3,j];linarith only[ζ,x,m,l,h.bi,h.so,h.cz,un,ut,uv,yn,hg,hk,wax0,wax1,wax3,j]
   ·rcases h.vCases with j|⟨j,u4,u5,u6,u7,u2⟩
    ·linarith only[ζ,x,l,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,yn,hk,g0x0,wax0,wax2,j]
    ·have vr:=hv j
     linarith only[ζ,x,m,l,h.bi,h.so,h.cz,h.pay.pole.1,yn,hk,g0x0,wax0,wax2,j,u2,vr]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j
   ·linarith only[ζ,m,l,u0,h.q.ha,h.b0,h.so,h.cz,re,ut,av,yn,cm,hk,lmu,g0x0,y,j]
   ·rcases h.bucket hg with n|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
    ·exact j0 Y6 0 g0x0 n
    ·linarith only[ζ,m,l,h.bi,h.so,h.cz,ut,av,ue,yn,ay,hk,rv,lmu,g0x0,y,j,s]
    ·rcases uca nuq with o|⟨o,u1⟩
     ·linarith only[ζ,m,l,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,yn,hk,lmu,y,j,n,s,o]
     ·rcases h.vCases with d|⟨d,u8,u9,v0,v1,u3⟩
      ·linarith only[ζ,l,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,yn,hk,y,n,s,o,u1,d]
      ·have vr:=hv d
       linarith only[ζ,m,l,h.bi,h.so,h.cz,h.pay.pole.1,yn,hk,y,n,s,o,u1,d,u3,vr]
    ·linarith only[ζ,m,l,h.bi,h.so,h.cz,ut,av,ue,yn,ay,cm,hk,rv,lmu,y,j,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.he.2
  have m:=h.q.hc
  have x:=h.q.hi
  have d:=h.q.hL
  have u0:=h.q.hv.1
  have u2:=high.w2
  have u3:=h.q.ha
  have u9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y2 0 u0 h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y2 1 u0 h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·linarith only[ζ,m,l,u0,h.b0,h.so,h.cz,ut,av,yn,hg,la,hw,j,wax0,wax1,wax2]
   ·linarith only[ζ,m,d,l,x,u0,h.b0,h.so,h.cz,ut,av,ay,hg,la,j,wax0,wax1]
   ·linarith only[ζ,m,l,x,u0,h.b0,h.so,h.cz,ut,av,ay,hg,la,j,wax0,wax1,wax3]
   ·rcases h.uCases with s|⟨s,u4,u8,v0,v1⟩;obtain t|t:=step53 r 22;linarith only[ζ,m,d,l,u0,u3,h.b0,h.cz,u9,yn,hg,la,j,wax0,wax2,s,t];rcases h.vCases with n|⟨n,v2,v5,v6,v7,v8⟩;linarith only[ζ,m,d,l,x,h.bi,h.so,h.cz,u9,yn,g0x0,wax0,wax2,s,t,n];linarith only[ζ,m,d,l,x,h.b0,h.so,h.cz,u9,yn,hg,j,wax0,wax2,s,n,v2];linarith only[ζ,m,d,l,x,u0,h.b0,h.so,h.cz,um,ay,hg,j,wax0,wax2,u4,u8]
   ·rcases h.vCases with s|⟨s,u4,u8,v0,v1,v3⟩;rcases h.ubv high with ⟨t,o⟩|⟨t,o,u5,u6⟩|⟨t,o,u5,u6⟩|⟨t,o,u5,u6,v4⟩|⟨t,o,u5,u6,v4⟩;obtain n|n:=h.byT74 0;linarith only[ζ,m,l,x,h.bi,h.cz,av,ay,lm,high.w5,g0x0,wax0,wax1,wax2,s,t,n];rcases h.cash67 with u1|⟨u1,v9⟩;exact j0 Y6 1 t u1;obtain u7|u7:=step53 r 21;linarith only[ζ,m,l,u0,u3,h.bi,h.cz,av,yn,hg,lm,u2,wax0,wax1,wax2,n,u7];linarith only[ζ,m,l,x,h.bi,h.cz,av,yn,lm,j,g0x0,wax0,wax1,wax2,s,n,u7];obtain n|n:=h.byR74 10;linarith only[ζ,m,l,u3,h.bi,h.cz,ut,yn,hg,lm,j,wax0,wax1,wax2,s,t,n];linarith only[ζ,m,x,h.bi,h.cz,ut,yn,ay,j,g0x0,wax0,wax1,wax2,s,t,o,n];obtain n|n:=step53 r 21;linarith only[l,u3,hg,lm,s,o,n];obtain u1|u1:=h.byR74 10;exact FQ.f2 Y7 0 l n u1;linarith only[ζ,m,x,h.bi,h.cz,ut,ay,lm,j,g0x0,wax0,wax1,wax2,s,t,o,u1];linarith only[ζ,m,h.q.he.1,h.bi,h.cz,ut,ay,ie,lm,j,g0x0,wax0,wax1,wax2,s,t,o];linarith only[ζ,m,h.q.he.1,h.bi,h.cz,ut,ay,ie,lm,j,g0x0,wax0,wax1,wax2,s,t,o];linarith only[ζ,m,l,x,h.bi,h.cz,u9,yn,j,u2,g0x0,wax0,wax1,wax2,s,u4,v3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[ζ,m,d,l,x,h.bi,h.cz,ut,uv,av,ay,lm,j,u2,g0x0,wax0,wax1]
    ·linarith only[ζ,m,d,l,x,h.bi,h.cz,ut,uv,av,ay,lm,j,u2,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,d,l,x,h.b0,h.so,h.cz,ut,av,yn,lm,la,j,u2,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,d,l,x,h.b0,h.so,h.cz,ut,av,yn,lm,la,j,u2,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,d,l,x,h.b0,h.so,h.cz,ut,av,yn,lm,la,j,u2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofA3263x273
