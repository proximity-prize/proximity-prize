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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → g1
open ProximityPrize.SubmissionBinaryLower.LPR



section ProofsLocalPay72PriceProofF12863x411tr11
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
theorem uCg1 {P:ℤ} (hp0:2048≤P):Rules53 .f P ⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hc
  have m:=h.q.hL
  have n:=h.q.he.1
  have t:=hz.hw
  have x:=h.pay.pole.1
  have o:=h.limit
  have d:=h.q.hr
  have u0:=h.q.hv.2
  have u4:=h.q.hv.1
  have u8:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using ubV hb0 (by omega) (-1)
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[ζ,l,u8,h.q.hK,h.b0,h.cz,h.pay.pos,x,h.oddLimit,un,ue,yn,ezr,t0,l0,y0]
  ·rcases h.noGPay with u7|⟨u7,v0⟩|u7
   ·linarith only[n,u4,u0,h.b0,h.so,hmin,az,t,t0,u7]
   ·rcases h.cash67 with y|⟨y,u1⟩;exact g0 Y8 0 u7 y;linarith only[ζ,l,m,h.b0,h.cz,h.pay.floor,re,un,ur,hmin,ezr,erz,az,t,t0,y0,u1]
   ·rcases h.ucJ with ⟨y,u1⟩|⟨y,u1⟩|⟨y,u1,u5,u2⟩|⟨y,u1,u5,u2⟩|⟨y,u1,u5,u2⟩|⟨y,u1,u5,u2⟩|⟨y,u1,u5,u2⟩
    ·rcases h.cash67 with s|⟨s,u6⟩;exact g0 Y8 0 y s;linarith only[ζ,l,m,u4,h.b0,h.cz,un,hmin,ez,ezr,erz,az,t,t0,y0,u7,u6]
    ·linarith only[ζ,l,m,u4,d,h.b0,h.cz,o,x,ut,hmin,ez,ezr,t0,y0,u7,u1]
    ·rcases h.ucM with s|s|s|s|⟨s,u6⟩|s|s|s;exact g0 Y8 1 y s;exact p0 Y1 0 u1 s;linarith only[ζ,l,m,n,u8,u4,h.b0,h.cz,re,ut,hmin,erz,t0,y0,y,u2,s];linarith only[ζ,l,m,n,u4,u0,d,h.b0,h.cz,o,ut,hmin,erz,t0,y0,y,s];linarith only[ζ,l,m,n,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,s,u6];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,ut,hmin,ezr,erz,t0,y0,y,u5,s];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,ut,hmin,ezr,erz,t0,y0,y,s];linarith only[ζ,l,m,n,d,h.b0,h.cz,o,x,un,hmin,ez,ezr,t,t0,y0,s]
    ·rcases h.zero67 with s|s|s|⟨s,u6⟩|s|s|s;exact g0 Y8 1 y s;exact p0 Y1 0 u1 s;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;linarith only[ζ,l,m,n,u8,h.b0,h.cz,re,ut,hmin,erz,t,t0,y0,y,s,j];linarith only[ζ,l,m,n,u0,h.b0,h.cz,o,ut,hmin,ezr,erz,t,t0,y0,y,j];linarith only[ζ,l,m,n,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j,u3];linarith only[ζ,l,m,n,h.b0,h.cz,x,un,hmin,ezr,erz,t,t0,y0,u5,u2,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,d,h.b0,h.cz,o,x,un,hmin,ez,ezr,t,t0,y0,j];rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;linarith only[ζ,l,m,n,h.b0,h.cz,x,re,un,ue,hmin,ezr,t,t0,y0,u6,j];linarith only[ζ,l,m,n,u0,h.b0,h.cz,o,ut,hmin,ezr,erz,t,t0,y0,y,j];linarith only[ζ,l,m,n,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j,u3];linarith only[ζ,l,m,n,h.b0,h.cz,x,un,hmin,ezr,erz,t,t0,y0,u5,u2,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u8,d,h.b0,h.cz,x,un,hmin,ezr,t,t0,y0,u2,s];rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;linarith only[ζ,l,m,n,h.b0,h.cz,re,ut,ue,hmin,ezr,erz,t0,y0,y,s,j];linarith only[ζ,l,m,n,u0,h.b0,h.cz,o,ut,hmin,ezr,erz,t,t0,y0,y,j];linarith only[ζ,l,m,n,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j,u3];linarith only[ζ,l,m,n,h.b0,h.cz,x,un,hmin,ezr,erz,t,t0,y0,u5,u2,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,s]
    ·linarith only[ζ,l,m,u4,d,h.b0,h.cz,ut,hmin,ez,ezr,erz,t0,y0,y,u5,u2]
    ·rcases h.zero67 with s|s|s|⟨s,u6⟩|s|s|s;exact g0 Y8 1 y s;exact p0 Y1 0 u1 s;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;linarith only[ζ,l,m,n,h.b0,h.cz,re,ut,ue,hmin,erz,t,t0,y0,y,s,j];linarith only[ζ,l,m,n,u4,h.b0,h.cz,o,ut,hmin,ez,ezr,erz,t0,y0,y,j];linarith only[ζ,l,m,n,u4,h.b0,h.cz,o,x,un,hmin,ezr,erz,t0,y0,j,u3];linarith only[ζ,l,m,n,u4,h.b0,h.cz,x,un,hmin,ez,ezr,t,t0,y0,u2,j];linarith only[ζ,l,m,n,u4,h.b0,h.cz,o,x,un,hmin,ez,ezr,erz,t0,y0,j];linarith only[ζ,l,m,n,u4,h.b0,h.cz,o,x,un,hmin,ez,ezr,t,t0,y0,j];rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;linarith only[ζ,l,m,n,h.b0,h.cz,re,ut,ue,hmin,ezr,erz,t0,y0,y,u6,j];linarith only[ζ,l,m,n,u4,h.b0,h.cz,o,ut,hmin,ez,ezr,erz,t0,y0,y,j];linarith only[ζ,l,m,n,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j,u3];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,x,un,hmin,ezr,t,t0,y0,u2,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,x,un,hmin,ezr,t,t0,y0,u2,s];rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;linarith only[ζ,l,m,n,h.b0,h.cz,x,re,un,ue,hmin,ezr,t,t0,y0,s,j];linarith only[ζ,l,m,n,u4,h.b0,h.cz,o,ut,hmin,ez,ezr,erz,t0,y0,y,j];linarith only[ζ,l,m,n,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j,u3];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,x,un,hmin,ezr,t,t0,y0,u2,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,s]
    ·rcases h.zero67 with s|s|s|⟨s,u6⟩|s|s|s;exact g0 Y8 1 y s;exact p0 Y1 0 u1 s;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;linarith only[ζ,l,m,n,u8,h.b0,h.cz,x,un,hmin,ezr,erz,t,t0,y0,s,j];linarith only[ζ,l,m,n,u0,h.b0,h.cz,o,ut,hmin,ezr,erz,t,t0,y0,y,j];linarith only[ζ,l,m,n,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j,u3];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,x,un,hmin,ezr,t,t0,y0,u2,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;linarith only[ζ,l,m,n,h.b0,h.cz,x,re,un,ue,hmin,ezr,t,t0,y0,u6,j];linarith only[ζ,l,m,n,h.b0,h.cz,o,ut,hmin,ez,ezr,erz,t,t0,y0,y,j];linarith only[ζ,l,m,n,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j,u3];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,x,un,hmin,ezr,t,t0,y0,u2,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,x,un,hmin,ezr,t,t0,y0,u2,s];rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;linarith only[ζ,l,m,n,h.b0,h.cz,re,ut,ue,hmin,ezr,erz,t0,y0,y,s,j];linarith only[ζ,l,m,n,u0,h.b0,h.cz,o,ut,hmin,ezr,erz,t,t0,y0,y,j];linarith only[ζ,l,m,n,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j,u3];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,x,un,hmin,ezr,t,t0,y0,u2,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,j];linarith only[ζ,l,m,n,u0,d,h.b0,h.cz,o,x,un,hmin,ezr,t,t0,y0,s]
  ·have tf:4*(k-r+w)≤ -H:=by clear ζ;omega
   linarith only[ζ,l,m,h.q.he.2,u8,h.b0,h.cz,h.pay.pos,ut,uv,uk,hmin,ez,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have s:=h.pay.pos
  have t:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have y:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,m⟩|⟨l,m⟩;rcases hf with x|x;rcases more (by clear ζ;omega) with j|j;linarith only[ζ,h.q.hc,h.q.hL,n,h.q.hi,h.q.ha,h.b0,h.so,h.cz,s,t,un,av,hmin,hg,l,m,j];linarith only[ζ,h.q.hc,h.q.hL,n,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,s,t,uv,hmin,hg,l,m,j];rcases more (by clear ζ;omega) with j|j;linarith only[ζ,h.q.hc,h.q.hL,n,h.q.hi,h.q.ha,h.b0,h.so,h.cz,s,t,un,av,hmin,hg,l,m,j];linarith only[ζ,h.q.hc,h.q.hL,n,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,s,t,uv,hmin,hg,l,m,j];linarith only[ζ,h.q.hL,n,h.q.hi,h.b0,h.so,h.cz,s,t,uv,cm,hmin,ie,gr,her,l,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have m:=h.q.he.2
  have n:=h.q.hi
  have x:=h.pay.pole.1
  have o:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[ζ,o,m,n,h.q.ha,h.b0,h.so,h.cz,l,x,un,av,hmin,hg,hs,lmu,wax0,wax1,j];linarith only[ζ,o,m,n,h.b0,h.cz,l,x,un,uv,hmin,hg,hk,hs,lmu,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[ζ,o,m,n,h.q.ha,h.b0,h.so,h.cz,l,x,un,av,hmin,hg,hs,wax0,wax1,wax3,j];linarith only[ζ,o,m,n,h.b0,h.cz,l,x,un,uv,hmin,hg,hk,hs,wax0,wax1,wax3,j]
   ·rcases nu with j|j;linarith only[ζ,o,m,n,h.q.ha,h.b0,h.so,h.cz,l,x,un,av,hmin,hg,hs,lmu,wax0,wax3,j];linarith only[ζ,o,m,n,h.b0,h.cz,l,x,un,uv,hmin,hg,hk,hs,lmu,wax0,wax3,j]
   ·rcases h.vCases with j|⟨j,u6,u7,u8,u9,u4⟩
    ·linarith only[ζ,o,n,h.b0,h.so,h.cz,l,x,h.oddLimit,ur,ue,yn,hmin,hk,g0x0,wax0,wax2,j]
    ·have vr:=hv j
     obtain s|s:=h.byR74 0;linarith only[m,vr,s];linarith only[ζ,o,n,h.b0,h.so,h.cz,l,x,hmin,ie,hk,g0x0,wax0,wax2,j,u4,s]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j
   ·linarith only[ζ,m,n,h.b0,h.so,h.cz,l,un,ut,av,ue,cm,hmin,hs,rv,lmu,g0x0,y,j]
   ·rcases uca nuq with s|⟨s,u1⟩
    ·linarith only[ζ,m,n,h.b0,h.cz,l,x,un,uv,cm,hmin,hk,hs,lmu,g0x0,y,j,s]
    ·rcases h.bucket hg with u0|⟨u0,d⟩|⟨u0,d⟩|⟨u0,d⟩
     ·linarith only[hmin,g0x0,u0]
     ·rcases h.vCases with u2|⟨u2,v0,v1,v2,v3,u5⟩
      ·linarith only[ζ,n,h.q.hK,h.b0,h.cz,l,x,ur,ue,hmin,hk,g0x0,y,j,s,u1,d,u2]
      ·have vr:=hv u2
       obtain u3|u3:=h.byR74 0;linarith only[m,vr,u3];linarith only[ζ,n,h.b0,h.so,h.cz,l,x,hmin,ie,hk,g0x0,y,s,u1,d,u2,u5,u3]
     ·linarith only[ζ,m,h.b0,h.so,h.cz,l,h.pay.floor,ut,uv,av,ue,hmin,hk,rv,y,s,u1,u0,d]
     ·linarith only[ζ,m,h.b0,h.so,h.cz,l,h.pay.floor,ut,uv,av,ue,cm,hmin,hk,rv,y,s,u1,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hc
  have m:=h.q.he.2
  have n:=h.q.hv.2
  have s:=h.q.hv.1
  have x:=h.q.ha
  have u0:=h.pay.floor
  have u3:=high.w2
  have u6:=h.pay.pole.1
  have u7:=h.pay.pos
  have u8:=h.q.hL
  have u9:=h.q.hi
  have y1:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=y1;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=y1;have:=j;omega
  have htri:2∣3*r-2*G-e:=by have:=y1;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=y1;omega
  have hrp:2∣r-G-e:=by have:=y1;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[s,n,x,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[s,n,x,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[ζ,l,m,s,h.b0,h.cz,u7,u6,un,av,hmin,hg,la,hw,j,wax0,wax1,wax2]
   ·obtain o|o:=ubV hgre (by decide) (-718);obtain u1|u1:=ubS y1 (by decide) 922;linarith only[ζ,l,u8,u9,h.b0,h.so,h.cz,u7,u6,un,uv,hg,ie,j,wax0,wax1,o,u1];obtain d|d:=ubV h4 (by decide) 384;linarith only[ζ,l,u8,u9,h.b0,h.so,h.cz,u7,u6,un,uv,ie,g0x0,wax0,wax1,u1,d];obtain t|t:=ubV hgap (by decide) 102;linarith only[ζ,l,u8,u9,n,h.b0,h.so,h.cz,u7,u6,uv,hg,ie,j,wax0,wax1,d,t];linarith only[ζ,l,u8,m,u9,h.b0,h.cz,u7,u6,un,uv,av,hg,la,j,wax0,wax1,t];linarith only[ζ,l,u8,m,u9,h.b0,h.cz,u7,u6,un,av,hmin,hg,la,j,wax0,wax1,o]
   ·linarith only[ζ,l,m,u9,h.b0,h.cz,u7,u6,un,uv,av,hmin,hg,la,j,wax0,wax1,wax3]
   ·linarith only[ζ,l,u8,m,u9,h.b0,h.so,h.cz,u7,u6,un,av,hmin,hg,la,j,wax0,wax2]
   ·rcases h.ubv high with ⟨o,v0⟩|⟨o,v0,v1,u5⟩|⟨o,v0,v1,u5⟩|⟨o,v0,v1,u5,k4⟩|⟨o,v0,v1,u5,k4⟩
    ·rcases h.cash67 with u1|⟨u1,u2⟩
     ·exact g0 Y8 0 o u1
     ·obtain d|d:=h.byT74 686
      ·rcases h.vCases with t|⟨t,k0,k5,k6,k1,k2⟩;obtain u4|u4:=step53 i 0;linarith only[ζ,l,m,x,h.b0,h.cz,u0,av,hmin,lm,j,g0x0,wax0,wax1,wax2,u2,t,u4];linarith only[ζ,l,m,x,h.b0,h.cz,av,hmin,lm,j,g0x0,wax0,wax1,wax2,u2,d,t,u4];exact g0 Y8 0 o k1
      ·obtain t|t:=ubV h4 (by decide) 768
       ·linarith only[ζ,l,m,s,n,h.b0,h.cz,u0,av,lm,j,u3,g0x0,wax0,wax1,wax2,d,t]
       ·obtain u4|u4:=ubV hgap (by decide) 342;linarith only[ζ,l,m,n,h.b0,h.cz,u0,av,lm,j,u3,g0x0,wax0,wax1,wax2,d,t,u4];obtain y8|y8:=ubV hwke (by decide) 2224;linarith only[m,s,n,x,lm,j,g0x0,wax0,u4,y8];obtain y9|y9:=ubV hkpe (by decide) 428;linarith only[s,x,ie,lm,j,g0x0,wax0,u4,y8,y9];obtain w0|w0:=ubV hgap (by decide) 343;rcases h.vCases with v4|⟨v4,l6,l7,l8,k7,l9⟩;linarith only[ζ,l,m,n,h.b0,h.cz,u0,av,lm,j,g0x0,wax0,wax1,wax2,u2,y9,w0,v4];linarith only[un,d,k7];obtain v4|v4:=ubV hkpe (by decide) 429;linarith only[s,n,x,ie,lm,j,g0x0,wax0,w0,v4];obtain y2|y2:=ubV hgap (by decide) 344;rcases h.vCases with v5|⟨v5,m0,m1,m2,k8,m3⟩;linarith only[ζ,l,m,n,h.b0,h.cz,u0,av,lm,j,g0x0,wax0,wax1,wax2,u2,v4,y2,v5];linarith only[un,d,k8];obtain v5|v5:=ubV hwke (by decide) 2237;linarith only[m,s,n,x,lm,j,g0x0,wax0,y2,v5];obtain y3|y3:=h.byH74 129;linarith only[j,g0x0,wax0,y2,v5,y3];obtain k3|k3:=ubV hkpe (by decide) 433;linarith only[h.q.he.1,s,x,ie,lm,j,g0x0,wax0,y3,k3];obtain w1|w1:=ubV hgap (by decide) 347;rcases h.vCases with v6|⟨v6,m4,m5,m6,k9,m7⟩;linarith only[ζ,l,m,n,h.b0,h.cz,u0,av,lm,j,g0x0,wax0,wax1,wax2,u2,y3,w1,v6];linarith only[un,d,k9];obtain v6|v6:=ubV hkpe (by decide) 434;linarith only[s,n,x,ie,lm,j,g0x0,wax0,w1,v6];obtain y4|y4:=ubV hrp (by decide) (-349);obtain v7|v7:=ubV hwke (by decide) 2263;linarith only[m,s,n,x,lm,g0x0,wax0,y4,v7];obtain w3|w3:=h.byH74 130;linarith only[g0x0,wax0,y4,v7,w3];obtain v2|v2:=h.byT74 702;rcases h.vCases with v3|⟨v3,m8,m9,n0,l0,n1⟩;linarith only[ζ,l,m,x,h.b0,h.cz,u0,av,lm,j,g0x0,wax0,wax1,wax2,u2,w3,v2,v3];linarith only[un,d,l0];obtain v3|v3:=ubV h4 (by decide) 786;linarith only[ζ,l,m,s,h.b0,h.cz,u0,av,ie,lm,j,u3,g0x0,wax0,wax1,wax2,v2,v3];obtain w4|w4:=ubV hkpe (by decide) 437;linarith only[h.q.he.1,s,x,ie,lm,j,g0x0,wax0,v3,w4];obtain w5|w5:=ubS y1 (by decide) 699;linarith only[m,hg,j,wax0,v3,w4,w5];obtain w6|w6:=ubV hwke (by decide) 2276;rcases h.vCases with v8|⟨v8,n2,n3,n4,l1,n5⟩;linarith only[ζ,l,m,n,h.b0,h.cz,u0,av,lm,j,g0x0,wax0,wax1,wax2,u2,w5,w6,v8];linarith only[un,v2,l1];obtain v8|v8:=ubV hkpe (by decide) 438;linarith only[ζ,l,s,h.b0,h.cz,u0,un,av,ie,j,u3,g0x0,wax0,wax1,wax2,v2,w6,v8];obtain w7|w7:=ubV hgap (by decide) 351;rcases h.vCases with v9|⟨v9,n6,n7,n8,l2,n9⟩;linarith only[ζ,l,m,n,h.b0,h.cz,u0,av,lm,j,g0x0,wax0,wax1,wax2,u2,v8,w7,v9];linarith only[un,v2,l2];obtain v9|v9:=ubV hkpe (by decide) 439;linarith only[s,n,x,ie,lm,j,g0x0,wax0,w7,v9];obtain y5|y5:=ubV hgap (by decide) 352;rcases h.vCases with y0|⟨y0,q0,q1,q2,l3,q3⟩;linarith only[ζ,l,m,n,h.b0,h.cz,u0,av,lm,j,g0x0,wax0,wax1,wax2,u2,v9,y5,y0];linarith only[un,v2,l3];obtain y0|y0:=ubV hwke (by decide) 2289;linarith only[m,s,n,x,lm,j,g0x0,wax0,y5,y0];obtain w8|w8:=h.byH74 132;linarith only[j,g0x0,wax0,y5,y0,w8];obtain w9|w9:=ubV hgap (by decide) 355;linarith only[ζ,l,m,n,h.b0,h.cz,u0,av,lm,j,u3,g0x0,wax0,wax1,wax2,u2,w8,w9];linarith only[ζ,l,m,s,h.b0,h.cz,u0,av,ie,lm,j,u3,g0x0,wax0,wax1,wax2,u2,w9];rcases h.vCases with v7|⟨v7,q4,q5,q6,l4,q7⟩;linarith only[ζ,l,m,n,h.b0,h.cz,u0,av,lm,j,g0x0,wax0,wax1,wax2,u2,v6,y4,v7];linarith only[un,d,l4]
    ·obtain u1|u1:=step53 p 6773;linarith only[ζ,l,s,n,h.b0,h.cz,ut,hmin,ie,j,g0x0,wax0,wax1,wax2,o,v1,u5,u1];obtain d|d:=h.byH74 128;rcases h.vCases with t|⟨t,k0,k5,k6,k1,k2⟩;obtain u4|u4:=step53 i 0;linarith only[ζ,l,x,h.b0,h.cz,ut,hmin,lm,j,g0x0,wax0,wax1,wax2,o,v1,u5,t,u4];linarith only[ζ,l,m,x,h.b0,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,o,u1,d,t,u4];linarith only[ζ,l,m,n,h.b0,h.cz,u6,hmin,j,u3,g0x0,wax0,wax1,wax2,u5,t,k0,k2];obtain t|t:=ubV hkpe (by decide) 430;linarith only[ζ,l,s,x,h.b0,h.cz,ut,j,u3,g0x0,wax0,wax1,wax2,o,v0,u5,d,t];linarith only[ζ,l,s,n,x,h.b0,h.cz,ut,j,u3,g0x0,wax0,wax1,wax2,o,v1,u5,t]
    ·rcases h.vCases with u1|⟨u1,u2,q8,q9,s0,s1⟩;linarith only[ζ,l,m,x,h.b0,h.cz,ut,hmin,lm,j,g0x0,wax0,wax1,wax2,o,v0,u5,u1];linarith only[m,u9,u3,v1,u1,u2]
    ·linarith only[ζ,l,s,n,h.b0,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,o,v0,u5]
    ·linarith only[ζ,l,s,n,h.b0,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,o,v0,u5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[ζ,l,u8,m,s,h.b0,h.cz,u0,ut,av,hmin,ie,lm,j,u3,g0x0,wax0,y7]
    ·linarith only[ζ,l,u8,m,s,h.b0,h.cz,u0,ut,av,hmin,ie,lm,j,u3,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u8,m,u9,h.b0,h.cz,u7,u6,un,av,hmin,lm,la,j,u3,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u8,m,u9,h.b0,h.cz,u7,u6,un,av,cm,hmin,lm,la,j,u3,g0x0,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u8,m,u9,h.b0,h.cz,u7,u6,un,av,hmin,lm,la,j,u3,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofF12863x411tr11

section ProofsLocalPay72PriceProofF12863x215tr0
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
theorem uCg0:Rules53 .f 128 ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have s:=h.q.hX
  have y:=h.q.hr
  have d:=h.limit
  have u1:=h.q.hv.1
  have u2:=h.q.hi
  have u5:=h.q.hv.2
  have u8:=h.q.he.1
  have u9:=h.pay.pos
  have v0:=h.q.he.2
  have v1:=h.pay.pole.1
  have v5:=hz.hw
  have y9:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[ζ,m,u2,h.q.hs,h.bi,h.cz,u9,v1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with j|⟨j,y4,y5⟩
   ·rcases h.ucJ with ⟨u0,u3⟩|⟨u0,u3⟩|⟨u0,u3,v3,u6⟩|⟨u0,u3,v3,u6⟩|⟨u0,u3,v3,u6⟩|⟨u0,u3,v3,u6⟩|⟨u0,u3,v3,u6⟩
    ·exact g0 Yd 0 j u0
    ·linarith only[ζ,m,n,s,u2,h.bi,h.cz,d,un,uv,rb,ez,ezr,t0,y0,j,u3]
    ·rcases h.ucM with l|l|l|l|⟨l,v8⟩|l|l|l;exact g0 Yd 0 j l;exact p0 Y1 0 u3 l;linarith only[ζ,m,n,s,u2,u1,h.bi,h.cz,v1,un,ezr,erz,v5,t0,y0,u6,l];linarith only[ζ,m,n,s,u8,u1,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,j,l];linarith only[ζ,m,n,s,u1,y,h.bi,h.cz,d,v1,ut,ezr,erz,t0,y0,l,v8];linarith only[ζ,m,n,s,u8,y,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,j,v3,l];linarith only[ζ,m,n,s,u1,h.bi,h.cz,d,v1,un,ez,ezr,erz,v5,t0,y0,l];linarith only[ζ,m,n,s,u1,y,h.bi,h.cz,d,ut,ez,ezr,erz,t0,y0,j,l]
    ·rcases h.zero66 with l|l|l|l;exact g0 Yd 0 j l;exact p0 Y1 0 u3 l;rcases h.zero67 with t|t|t|⟨t,v2⟩|t|t|t;exact g0 Yd 0 j t;exact p0 Y1 0 u3 t;rcases h.ucM with x|x|x|x|⟨x,u7⟩|x|x|x;exact g0 Yd 0 j x;exact p0 Y1 0 u3 x;linarith only[ζ,m,n,s,u8,u2,y,h.bi,h.cz,ut,erz,v5,t0,y0,j,t,x];linarith only[ζ,m,n,s,u8,u5,y,h.bi,h.cz,d,ut,erz,v5,t0,y0,j,x];linarith only[ζ,m,n,s,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,l,x,u7];linarith only[ζ,m,n,s,u8,y,h.bi,h.cz,ut,ezr,erz,t0,y0,j,v3,u6,x];linarith only[ζ,m,n,s,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,l,x];linarith only[ζ,m,n,s,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,l,x];rcases h.ucM with x|x|x|x|⟨x,u7⟩|x|x|x;exact g0 Yd 0 j x;exact p0 Y1 0 u3 x;linarith only[ζ,m,n,s,u2,y,h.bi,h.cz,ut,ezr,erz,t0,y0,j,l,v2,x];linarith only[ζ,m,n,s,u8,u5,y,h.bi,h.cz,d,ut,erz,v5,t0,y0,j,x];linarith only[ζ,m,n,s,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,l,u7];linarith only[ζ,m,n,s,u8,y,h.bi,h.cz,ut,ezr,erz,t0,y0,j,v3,u6,x];linarith only[ζ,m,n,s,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,l,x];linarith only[ζ,m,n,s,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,l,x];linarith only[ζ,m,n,s,y,h.bi,h.cz,ut,av,ezr,erz,t0,y0,j,u6,l,t];linarith only[ζ,m,n,s,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,l,t];linarith only[ζ,m,n,s,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,l,t];rcases h.zero67 with t|t|t|⟨t,v2⟩|t|t|t;exact g0 Yd 0 j t;exact p0 Y1 0 u3 t;linarith only[ζ,m,n,s,u2,u1,h.bi,h.cz,v1,un,ezr,erz,t0,y0,u6,l,t];linarith only[ζ,m,n,s,u2,u1,y,h.bi,h.cz,ut,ezr,erz,t0,y0,j,l,v2];linarith only[ζ,m,n,s,y,h.q.ha,h.bi,h.cz,re,ut,ezr,erz,t0,y0,j,u6,t];linarith only[ζ,m,n,s,u2,u1,y,h.bi,h.cz,ut,ezr,erz,t0,y0,j,l,t];linarith only[ζ,m,n,s,u2,u1,y,h.bi,h.cz,ut,ezr,erz,t0,y0,j,l,t]
    ·linarith only[ζ,m,n,s,u1,y,h.bi,h.cz,v1,un,ez,ezr,erz,t0,y0,v3,u6]
    ·rcases h.vCases with l|⟨l,v8,v9,y6,y7,y8⟩
     ·rcases h.noGPay with t|⟨t,v2⟩|t;linarith only[u8,u1,u5,h.b0,h.so,az,v5,t0,t];exact g0 Yd 0 j t;rcases h.zero67 with x|x|x|⟨x,u7⟩|x|x|x;exact g0 Yd 0 j x;exact p0 Y1 0 u3 x;rcases h.ucM with o|o|o|o|⟨o,y1⟩|o|o|o;exact g0 Yd 0 j o;exact p0 Y1 0 u3 o;linarith only[ζ,m,n,s,u8,u2,u1,y,h.bi,h.cz,ut,erz,t0,y0,j,x,o];linarith only[ζ,m,n,s,u8,u1,u5,y,h.bi,h.cz,d,ut,erz,t0,y0,j,o];linarith only[ζ,m,n,s,u8,u5,h.bi,h.cz,d,re,ut,erz,t0,y0,j,l,y1];linarith only[ζ,m,n,s,y,h.bi,h.cz,re,ut,ue,erz,t0,y0,j,u6,l,o];linarith only[ζ,m,n,s,u8,u5,h.bi,h.cz,d,re,ut,erz,t0,y0,j,l,o];linarith only[ζ,m,n,s,u5,y,h.bi,h.cz,d,re,ut,erz,t0,y0,j,l,o];rcases h.ucM with o|o|o|o|⟨o,y1⟩|o|o|o;exact g0 Yd 0 j o;exact p0 Y1 0 u3 o;linarith only[ζ,m,n,s,y,h.bi,h.cz,re,ut,ue,erz,t0,y0,j,l,u7,o];linarith only[ζ,m,n,s,u8,u1,u5,h.bi,h.cz,d,re,ut,erz,t0,y0,j,o];linarith only[ζ,m,n,s,y,h.bi,h.cz,d,re,ut,ez,erz,t0,y0,j,l,y1];linarith only[ζ,m,n,s,y,h.bi,h.cz,re,ut,ue,erz,t0,y0,j,u6,l,o];linarith only[ζ,m,n,s,y,h.bi,h.cz,d,re,ut,ez,erz,t0,y0,j,l,o];linarith only[ζ,m,n,s,y,h.bi,h.cz,d,re,ut,ez,erz,t0,y0,j,l,o];linarith only[ζ,m,n,s,y,h.bi,h.cz,re,ut,ue,erz,t0,y0,j,u6,l,x];linarith only[ζ,m,n,s,y,h.bi,h.cz,d,re,ut,ez,erz,t0,y0,j,l,x];linarith only[ζ,m,n,s,y,h.bi,h.cz,d,re,ut,ez,erz,t0,y0,j,l,x]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      linarith only[ζ,m,n,s,u2,h.bi,h.cz,v1,rb,t0,y0,u6,l,v8,y8,ve,vr]
    ·rcases h.zero67 with l|l|l|⟨l,v8⟩|l|l|l;exact g0 Yd 0 j l;exact p0 Y1 0 u3 l;rcases h.ucM with t|t|t|t|⟨t,v2⟩|t|t|t;exact g0 Yd 0 j t;exact p0 Y1 0 u3 t;linarith only[ζ,m,n,s,u8,u2,u1,y,h.bi,h.cz,ut,erz,t0,y0,j,l,t];linarith only[ζ,m,n,s,u8,h.bi,h.cz,d,v1,un,ez,ezr,erz,v5,t0,y0,t];linarith only[ζ,m,n,s,u1,y,h.bi,h.cz,d,v1,ut,ezr,erz,t0,y0,t,v2];linarith only[ζ,m,n,s,y,h.bi,h.cz,re,ut,ez,ezr,erz,t0,y0,j,u6,t];linarith only[ζ,m,n,s,u1,h.bi,h.cz,d,v1,un,ez,ezr,erz,v5,t0,y0,t];linarith only[ζ,m,n,s,u1,h.bi,h.cz,d,v1,un,ez,ezr,erz,v5,t0,y0,t];rcases h.ucM with t|t|t|t|⟨t,v2⟩|t|t|t;exact g0 Yd 0 j t;exact p0 Y1 0 u3 t;linarith only[ζ,m,n,s,u2,u1,y,h.bi,h.cz,ut,ezr,erz,t0,y0,j,v8,t];linarith only[ζ,m,n,s,u8,u5,y,h.bi,h.cz,d,ut,erz,v5,t0,y0,j,t];linarith only[ζ,m,n,s,u1,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,v2];linarith only[ζ,m,n,s,y,h.bi,h.cz,re,ut,ez,ezr,erz,t0,y0,j,u6,t];linarith only[ζ,m,n,s,u1,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,t];linarith only[ζ,m,n,s,u1,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,t];linarith only[ζ,m,n,s,y,h.bi,h.cz,re,ut,ez,ezr,erz,t0,y0,j,u6,l];linarith only[ζ,m,n,s,u1,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,l];linarith only[ζ,m,n,s,u1,u5,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,j,l]
   ·rcases h.cash67 with u0|⟨u0,u3⟩;exact g0 Yd 1 j u0;linarith only[ζ,m,n,s,u8,u2,u1,y,h.q.ha,h.bi,h.cz,y9,ur,erz,t0,y0,u3]
  ·have tf:4*(k-r+w)≤ -128:=by clear ζ;omega
   rcases h.vCases with j|⟨j,y4,y5,w0,w1,y3⟩
   ·rcases h.fix with u0|⟨u0,u3,v3⟩;obtain l|l:=h.byR74 15;linarith only[u1,ez,kwz,tf,l];obtain t|t:=ubV hb0 (by decide) (-2);linarith only[ζ,m,n,s,v0,h.q.hK,h.bi,h.cz,u9,ut,ez,kwz,y0,j,u0,t];rcases h.ucJ with ⟨x,u7⟩|⟨x,u7⟩|⟨x,u7,v4,v7⟩|⟨x,u7,v4,v7⟩|⟨x,u7,v4,v7⟩|⟨x,u7,v4,v7⟩|⟨x,u7,v4,v7⟩;exact g0 Yd 0 u0 x;obtain o|o:=ubS (ubj a) (by decide) 0;obtain u4|u4:=step53 w 0;linarith only[ζ,m,n,s,u2,h.q.hK,h.bi,h.cz,u9,ut,y0,j,u0,l,t,u4];linarith only[ζ,m,n,s,h.q.hK,h.so,h.cz,u9,ut,ay,ez,y0,j,u0,l,u7,o,u4];obtain u4|u4:=step53 w 0;linarith only[ζ,m,n,s,u2,h.bi,h.cz,u9,ut,kwz,y0,j,u0,l,t,u4];linarith only[ζ,m,n,s,v0,u1,h.b0,h.so,h.cz,u9,ut,ez,tf,y0,u0,u4];linarith only[ζ,m,n,s,v0,u2,h.b0,h.so,h.cz,y9,ut,tf,y0,j,u0,u7,v4];linarith only[ζ,m,n,s,v0,u2,h.b0,h.so,h.cz,ut,tf,y0,j,u0,u7,v4,v7];linarith only[ζ,m,n,s,v0,u2,h.b0,h.so,h.cz,y9,ut,tf,y0,j,u0,u7,v4];linarith only[ζ,m,n,s,v0,u2,h.b0,h.so,h.cz,ut,tf,y0,j,u0,u7,v4,v7];linarith only[ζ,m,n,s,v0,u2,h.b0,h.so,h.cz,ut,tf,y0,j,u0,u7,v4,v7];rcases h.uCases with l|⟨l,v8,v9,y6,y7⟩;obtain t|t:=h.byR74 15;linarith only[u1,ez,kwz,tf,t];obtain x|x:=h.byT74 0;linarith only[u0,l,x];obtain o|o:=ubV hb0 (by decide) (-2);linarith only[ζ,m,n,s,v0,h.b0,h.so,h.cz,u9,ez,kwz,y0,j,l,x,o];obtain u4|u4:=step53 w 0;linarith only[ζ,m,n,s,u2,h.q.hK,h.bi,h.cz,u9,y0,j,l,t,x,o,u4];linarith only[ζ,m,n,s,v0,u1,h.b0,h.so,h.cz,u9,ez,tf,y0,l,x,u4];rcases h.cash67 with t|⟨t,v2⟩;exact g0 Yd 1 u0 t;obtain x|x:=h.byR74 15;linarith only[u1,ez,kwz,tf,x];obtain o|o:=step53 T 15;obtain u4|u4:=h.byT74 3;obtain v6|v6:=ubV hb0 (by decide) (-2);linarith only[ζ,m,n,s,v0,u2,h.bi,h.cz,uk,kwz,y0,j,l,v9,v2,u4,v6];obtain y2|y2:=step53 T 10;linarith only[ζ,m,n,s,v0,u2,h.bi,h.cz,uk,y0,j,l,v9,v2,x,v6,y2];linarith only[ζ,m,n,s,v0,u2,h.bi,h.cz,u9,um,uk,y0,j,x,v6,y2];linarith only[l,o,u4];obtain u4|u4:=h.byT74 3;linarith only[um,o,u4];obtain v6|v6:=ubV hb0 (by decide) (-2);linarith only[ζ,m,n,s,v0,h.bi,h.cz,u9,um,uk,ez,kwz,y0,j,u4,v6];linarith only[ζ,m,n,s,v0,u2,h.bi,h.cz,u9,um,uk,y0,j,x,u4,v6]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
    rcases h.neg hz with u0|⟨u0,u3⟩;linarith only[ζ,m,n,s,u2,h.bi,h.cz,u9,v1,tf,y0,j,w0,y3,ve,u0];obtain l|l:=h.byR74 16;linarith only[tf,j,ve,u3,l];linarith only[ζ,m,n,s,u2,h.bi,h.cz,u9,v1,kz,y0,j,y3,ve,u3,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have t:=h.q.hX
  have x:=h.pay.pos
  have d:=h.q.he.1
  have u0:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases h.fix with n|⟨n,u1,u2⟩;rcases hf with o|o;rcases more (by clear ζ;omega) with l|l;linarith only[ζ,s,t,d,u0,h.b0,h.so,h.cz,x,h.pay.pole.1,un,av,cm,hg,ie,j,o,l];linarith only[ζ,s,t,u0,h.b0,h.so,h.cz,x,ut,uv,cm,hg,ie,m,j,n,l];rcases more (by clear ζ;omega) with l|l;linarith only[ζ,s,t,d,u0,h.q.ha,h.b0,h.so,h.cz,x,h.pay.pole.1,un,av,cm,hg,m,j,l];linarith only[ζ,s,t,u0,h.b0,h.so,h.cz,x,ut,uv,cm,hg,ie,m,j,n,l];rcases h.cash67 with o|⟨o,u3⟩;exact g0 Yd 1 n o;rcases hf with l|l;rcases more (by clear ζ;omega) with y|y;linarith only[ζ,s,t,d,u0,h.q.ha,h.b0,h.so,h.cz,x,av,cm,hg,j,n,u1,l,y];linarith only[ζ,s,t,d,h.b0,h.so,h.cz,x,um,cm,hg,ie,m,j,n,u1,y];rcases more (by clear ζ;omega) with y|y;linarith only[ζ,s,t,d,u0,h.q.ha,h.b0,h.so,h.cz,x,av,cm,hg,m,j,n,u1,y];linarith only[ζ,s,t,d,h.b0,h.so,h.cz,x,um,cm,hg,ie,m,j,n,u1,y];linarith only[ζ,s,t,d,u0,h.b0,h.so,h.cz,x,ut,uv,cm,hg,ie,gr,m,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.1
  have s:=h.q.hc
  have u0:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,s,n,l,h.q.ha,h.b0,h.so,h.cz,m,u0,un,av,hg,hk,hL,hX,wax0,wax1,j];linarith only[ζ,s,n,l,h.b0,h.so,h.cz,m,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,s,n,l,h.q.ha,h.b0,h.so,h.cz,m,u0,un,av,hg,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,n,l,h.b0,h.so,h.cz,m,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];rcases nu with j|j;linarith only[ζ,s,n,l,h.q.ha,h.b0,h.so,h.cz,m,u0,un,av,hg,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,n,l,h.b0,h.so,h.cz,m,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,n,l,h.so,h.cz,m,ut,uk,ur,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,n,l,h.q.ha,h.b0,h.so,h.cz,m,u0,av,ur,cm,ie,hs,lmu,xmu,g0x0,y,j];rcases uca nuq with x|⟨x,u1⟩;linarith only[ζ,l,h.b0,h.so,h.cz,m,um,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,j,x];rcases h.bucket hg with o|⟨o,d⟩|⟨o,d⟩|⟨o,d⟩;exact g0 Yd 2 g0x0 o;linarith only[ζ,n,l,h.so,h.cz,m,ut,uk,ur,ie,hk,rv,xmu,g0x0,y,x,u1,d];linarith only[ζ,n,l,h.so,h.cz,m,ut,uk,ur,ie,hk,rv,xmu,y,x,u1,o,d];linarith only[ζ,n,l,h.so,h.cz,m,ut,uk,ur,cm,ie,hk,rv,xmu,y,j,x,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have n:=h.q.hc
  have t:=h.q.hX
  have x:=h.q.hi
  have o:=h.q.he.1
  have d:=h.pay.pos
  have u0:=h.q.hL
  have u1:=h.pay.pole.1
  have u4:=h.q.hv.1
  have u8:=h.q.ha
  have u9:=high.w2
  have v2:=h.q.hv.2
  have v3:=h.q.he.2
  have y2:=h.pay.floor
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
   ·linarith only[u4,v2,u8,h.b0,h.so,hg,hw,l,wax0]
   ·linarith only[u4,v2,u8,h.b0,h.so,hg,hw,l,wax0]
   ·linarith only[ζ,n,t,u4,h.b0,h.so,h.cz,d,u1,un,av,hg,ie,hw,l,wax0,wax1,wax2]
   ·obtain s|s:=h.byR74 57;obtain j|j:=step53 k 69;linarith only[u4,v2,u8,h.b0,h.so,hg,l,wax0,j];obtain m|m:=step53 i 0;exact g1 Y2j 0 v3 u4 u8 h.b0 hg la l wax0 s m;linarith only[ζ,n,u0,t,v2,u8,h.bi,h.cz,d,ut,av,hg,ie,l,wax0,wax1,j,m];rcases h.uCases with j|⟨j,u6,v4,v7,v8⟩;rcases h.ueM high with ⟨m,u7⟩|m|⟨m,u7,v0,v5⟩|⟨m,u7,v0,v5⟩;obtain u2|u2:=h.byT74 0;linarith only[j,m,u2];linarith only[ζ,n,u0,t,o,x,h.b0,h.so,h.cz,d,ie,g0x0,wax0,wax1,s,j,u2];linarith only[ζ,n,u0,t,o,x,h.bi,h.cz,d,u1,ie,l,g0x0,wax0,wax1,s,j,m];linarith only[ζ,n,u0,t,o,x,h.b0,h.so,h.cz,d,u1,hg,ie,l,wax0,wax1,j,u7];exact g1 Y2j 1 v3 u4 v2 h.b0 h.so hg hw l wax0 v0;linarith only[ζ,n,u0,t,o,x,h.b0,h.so,h.cz,d,um,uv,hg,l,wax0,wax1,u6,v4]
   ·linarith only[ζ,n,o,x,h.b0,h.so,h.cz,d,u1,un,av,hg,la,l,wax0,wax1,wax2,wax3]
   ·obtain s|s:=step53 r 89;linarith only[ζ,n,u0,u4,u8,h.b0,h.so,h.cz,d,u1,av,hg,ie,l,wax0,wax1,wax2,s];rcases h.vCases with j|⟨j,u6,v4,v7,v8,v9⟩;rcases h.uCases with m|⟨m,u7,v0,v5,y0⟩;obtain u2|u2:=step53 a 0;linarith only[ζ,n,u0,o,x,h.bi,h.cz,d,u1,l,g0x0,wax0,wax1,wax2,s,j,m,u2];obtain v6|v6:=step53 k 83;linarith only[ζ,n,u0,u4,h.b0,h.so,h.cz,d,u1,ie,g0x0,wax0,wax1,wax2,s,m,v6];linarith only[ζ,n,u0,o,x,h.bi,h.cz,d,u1,hg,l,wax0,wax1,wax2,j,m,u2,v6];linarith only[ζ,n,u0,o,x,h.b0,h.so,h.cz,d,um,hg,l,wax0,wax1,wax2,j,u7,v0];linarith only[ζ,n,u0,x,h.b0,h.so,h.cz,d,u1,hg,ie,l,wax0,wax1,wax2,j,u6,v9]
   ·rcases h.ubv high with ⟨s,u3⟩|⟨s,u3,v1,u5⟩|⟨s,u3,v1,u5⟩|⟨s,u3,v1,u5,y1⟩|⟨s,u3,v1,u5,y1⟩;rcases h.cash67 with j|⟨j,u6⟩;exact g0 Yd 1 s j;linarith only[ζ,n,t,o,x,h.bi,h.cz,y2,av,ie,lm,l,u9,g0x0,wax0,wax1,wax2,u6];obtain j|j:=h.byR74 42;obtain m|m:=step53 p 373;exact g1 Y2j 2 v3 u4 v2 l g0x0 wax0 u3 u5 j m;linarith only[ζ,n,t,u4,u8,h.bi,h.cz,ut,hg,lm,u9,wax0,wax1,wax2,s,v1,j,m];rcases h.vCases with m|⟨m,u7,v0,v5,y0,y3⟩;obtain u2|u2:=step53 p 399;linarith only[ζ,n,t,h.bi,h.cz,ut,ie,l,g0x0,wax0,wax1,wax2,s,u3,u5,j,m,u2];linarith only[ζ,n,t,o,x,h.bi,h.cz,ut,l,g0x0,wax0,wax1,wax2,s,u3,j,m,u2];linarith only[ζ,n,t,x,h.bi,h.cz,u1,ie,l,g0x0,wax0,wax1,wax2,u5,j,m,u7,y3];rcases h.vCases with j|⟨j,u6,v4,v7,v8,v9⟩;obtain m|m:=h.byR74 42;linarith only[v3,u8,hg,lm,u3,j,m];linarith only[ζ,n,t,x,h.bi,h.cz,ut,lm,l,g0x0,wax0,wax1,wax2,s,u3,u5,j,m];linarith only[v3,x,u9,v1,j,u6];linarith only[ζ,n,t,o,u4,h.bi,h.cz,ut,ie,lm,l,g0x0,wax0,wax1,wax2,s,u3,u5];linarith only[ζ,n,t,o,u4,h.bi,h.cz,ut,ie,lm,l,g0x0,wax0,wax1,wax2,s,u3,u5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[ζ,n,u0,t,o,x,h.bi,h.cz,y2,ut,av,ie,lm,l,u9,g0x0,wax0,y7]
    ·linarith only[ζ,n,u0,t,o,x,h.bi,h.cz,y2,ut,av,ie,lm,l,u9,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u0,t,o,x,h.b0,h.so,h.cz,d,u1,av,lm,la,l,u9,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u0,t,o,x,h.b0,h.so,h.cz,d,u1,av,lm,la,l,u9,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u0,t,o,x,h.b0,h.so,h.cz,d,u1,av,lm,la,l,u9,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofF12863x215tr0
