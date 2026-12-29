import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section UnitStationaryA128Bound64
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDdq {P:ℤ} (hp0:128≤P):Rules53 .a P ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.ucJ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,un,ezr,z0x0,z0x1,z0x3,d0x0]
   ·obtain d1x0|d1x0:=step53 k (-1)
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,z0x3,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
  ·rcases h.ucJ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,un,hmin,ezr,z0x0,z0x1,z0x3,z0x4,d0x0]
   ·obtain d1x0|d1x0:=step53 k (-1)
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,hmin,ezr,z0x0,z0x1,z0x3,z0x4,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hr,h.bi,h.pay.pole.1,re,ut,hmin,erz,z0x0,z0x1,z0x3,z0x4,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,hmin,z0x0,z0x1,z0x3,z0x4,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hmin,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hmin,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hmin,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hmin,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hmin,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,hmin,ezr,erz,z0x0,z0x1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,un,ut,hmin,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·obtain d0x0|d0x0:=ubV hwke (by decide) (-1)
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,d0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.ucJ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,uk,hmin,z0x0,z0x2,d0x0,d2x0,d3x0]
      ·obtain d4x0|d4x0:=step53 k (-1)
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,hmin,z0x0,z0x2,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,z0x0,z0x2,d0x0,d2x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,ez,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,ez,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,ez,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,ez,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,ez,z0x0,z0x2,d2x0,d3x1,d3x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,z0x0,z0x2,d1x0,d2x0,d2x3,d2x5,ve]
    ·obtain d2x0|d2x0:=ubV hwke (by decide) 0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,z0x0,z0x2,d0x0,d1x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d2x0,d3x0,ve]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,z0x0,z0x2,d1x0,d2x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,un,ut,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,un,ut,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x1,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x0,z0x2,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,ie,z0x1,z0x2,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,ie,gr,her,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,lmu,wax0,wax1,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,lmu,wax0,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,lmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·obtain d1x0|d1x0:=step53 w 1
     ·obtain d2x0|d2x0:=step53 e 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hr,h.bi,h.cz,un,ut,uk,hmin,ie,hs,g0x0,wax0,wax2,d0x0,d2x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.cz,re,un,ut,hmin,hk,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,hk,g0x0,wax0,wax2,d1x0]
    ·have vr:=hv d0x0
     obtain d1x0|d1x0:=h.byR74 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hmin,ie,hk,g0x0,wax0,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,re,un,ut,av,cm,hmin,hk,lmu,g0x0,y,d0x0]
   ·rcases uca nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hmin,g0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,hmin,hk,rv,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·obtain d4x0|d4x0:=step53 w 1
       ·obtain d5x0|d5x0:=step53 e 0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hr,h.bi,h.cz,un,ut,uk,cm,hmin,ie,hs,y,d0x0,d1x0,d2x0,d3x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.cz,re,un,ut,cm,hmin,hk,y,d1x0,d1x1,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hmin,hk,y,d1x0,d1x1,d2x0,d4x0]
      ·have vr:=hv d3x0
       obtain d4x0|d4x0:=h.byR74 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,hmin,ie,hk,y,d1x0,d1x1,d2x0,d3x0,d3x5,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,cm,hmin,hk,rv,y,d1x0,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,av,hmin,hg,la,high.eq,wax0,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,un,ut,av,cm,hmin,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,av,yn,ya,hmin,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitStationaryA128Bound64


section UnitStationaryE64Bound64
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDdt:EvenRules53 64 ⟨32402856,16200099,-25212982,7176745,5430346,-1874773,-7284340,1178919,1961709,50,0,5000000000,370,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,un,ut,yn,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain d0x0|d0x0:=step53 k 2
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·obtain d2x0|d2x0:=step53 k 0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,re,un,ut,ue,yn,hg,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d1x0,d2x0]
   ·obtain d2x0|d2x0:=ubV hb0 (by decide) 0
    ·obtain d3x0|d3x0:=step53 w (-1)
     ·obtain d4x0|d4x0:=step53 k 1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x3,d1x5,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x5,d3x0,d4x0]
     ·obtain d4x0|d4x0:=h.byR74 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d1x3,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hg,ie,d0x0,d1x0,d1x5,d4x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·obtain d1x0|d1x0:=h.byR74 0
   ·obtain d2x0|d2x0:=ubV hb0 (by decide) 0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d1x0,d2x0]
   ·obtain d2x0|d2x0:=step53 k 3
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d0x0,d3x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d0x0,d3x0,d3x3,d3x5,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·obtain d3x0|d3x0:=h.byR74 1
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d3x0,d4x0]
     ·obtain d4x0|d4x0:=step53 k 4
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d2x0,d5x0]
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d2x0,d5x0,d5x3,d5x5,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d4x0,d5x0,d6x0]
      ·obtain d5x0|d5x0:=h.byR74 2
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d4x0,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d5x0,d6x0]
       ·obtain d6x0|d6x0:=step53 k 5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,yn,hg,ie,hw,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hg,hw,d6x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·obtain d1x0|d1x0:=ubV hb0 (by decide) 2
   ·obtain d2x0|d2x0:=h.byR74 25
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,yn,cm,hg,la,high.eq,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.ueM high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,av,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·obtain d5x0|d5x0:=step53 k 38
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,hg,d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d4x1,d5x0]
       ·obtain d6x0|d6x0:=step53 r 52
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d1x0,d2x0,d4x1,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,hg,d0x0,d1x0,d5x0,d6x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,hg,high.eq,d1x0,d4x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.so,un,ut,yn,ie,la,hw,high.eq,d1x0,d3x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.ubv high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,av,yn,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·obtain d4x0|d4x0:=h.byR74 21
      ·obtain d5x0|d5x0:=step53 k 53
       ·obtain d6x0|d6x0:=step53 r 42
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d3x1,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d5x0,d6x0]
       ·obtain d6x0|d6x0:=step53 r 42
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d3x1,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,ut,yn,hg,high.eq,d0x0,d3x2,d4x0,d5x0,d6x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0]
     ·obtain d4x0|d4x0:=step53 k 53
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0]
      ·obtain d5x0|d5x0:=h.byR74 21
       ·obtain d6x0|d6x0:=step53 p 189
        ·obtain d7x0|d7x0:=step53 a 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x1,d3x3,d4x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d0x0,d3x1,d5x0,d7x0]
        ·obtain d7x0|d7x0:=step53 w 85
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,yn,hg,high.eq,d0x0,d4x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x1,d5x0,d7x0]
       ·rcases h.ueM high.toHigh53 with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,d0x0,d2x0,d3x1,d3x2,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0,d6x2]
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 1
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 22
          ·obtain d9x0|d9x0:=step53 e 0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x1,d9x0]
           ·obtain d10x0|d10x0:=step53 p 156
            ·obtain d11x0|d11x0:=step53 a 4
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,d0x0,d2x0,d3x1,d4x0,d5x0,d6x3,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d8x0,d11x0]
            ·obtain d11x0|d11x0:=step53 w 87
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,hg,d0x0,d4x0,d5x0,d7x0,d9x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d0x0,d2x0,d3x1,d8x0,d11x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d3x1,d4x0,d8x0]
     ·obtain d4x0|d4x0:=ubS (ubj a) (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d3x1,d4x0]
      ·obtain d5x0|d5x0:=step53 p 386
       ·obtain d6x0|d6x0:=step53 k 53
        ·obtain d7x0|d7x0:=step53 e 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 21
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d7x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d3x3,d5x0,d6x0]
       ·obtain d6x0|d6x0:=step53 k 53
        ·obtain d7x0|d7x0:=step53 e 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 21
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d7x0,d8x0]
        ·obtain d7x0|d7x0:=step53 p 413
         ·obtain d8x0|d8x0:=step53 r 44
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ie,lm,high.eq,d2x0,d3x3,d6x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=h.byR74 22
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,high.w5,d2x0,d3x3,d6x0,d7x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=step53 w 88
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d2x0,d6x0,d9x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d6x0,d10x0]
         ·obtain d8x0|d8x0:=step53 r 44
          ·obtain d9x0|d9x0:=step53 w 86
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,d3x1,d4x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,d0x0,d2x0,d4x0,d6x0,d8x0,d9x0]
          ·obtain d9x0|d9x0:=h.byR74 22
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d6x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=step53 w 88
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d2x0,d6x0,d9x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d6x0,d10x0]
     ·obtain d4x0|d4x0:=ubS (ubj a) (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d3x1,d4x0]
      ·obtain d5x0|d5x0:=step53 p 386
       ·obtain d6x0|d6x0:=step53 k 53
        ·obtain d7x0|d7x0:=step53 e 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 21
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d7x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d3x3,d5x0,d6x0]
       ·obtain d6x0|d6x0:=step53 k 53
        ·obtain d7x0|d7x0:=step53 e 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 21
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d7x0,d8x0]
        ·obtain d7x0|d7x0:=step53 p 413
         ·obtain d8x0|d8x0:=step53 r 44
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ie,lm,high.eq,d2x0,d3x3,d6x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=h.byR74 22
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,high.w5,d2x0,d3x3,d6x0,d7x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=step53 w 88
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d2x0,d6x0,d9x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d6x0,d10x0]
         ·obtain d8x0|d8x0:=step53 r 44
          ·obtain d9x0|d9x0:=step53 w 86
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,d3x1,d4x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,d0x0,d2x0,d4x0,d6x0,d8x0,d9x0]
          ·obtain d9x0|d9x0:=h.byR74 22
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d6x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=step53 w 88
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d2x0,d6x0,d9x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d6x0,d10x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,yn,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,yn,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,ya,cm,lm,la,high.eq,d0x0,d2x1]
  ·obtain d1x0|d1x0:=ubV hb0 (by decide) 2
   ·obtain d2x0|d2x0:=step53 w 76
    ·obtain d3x0|d3x0:=ubV hb0 (by decide) 1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,hw,high.eq,d0x1,d0x3,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,cm,hg,high.eq,d0x0,d0x1,d0x5,d2x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d0x1,d0x3,d1x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.ubv high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x4,d3x0]
     ·obtain d4x0|d4x0:=h.byR74 21
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ie,high.eq,d0x0,d0x1,d0x5,d1x0,d2x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·obtain d3x0|d3x0:=h.byR74 64
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ie,high.eq,d0x0,d0x1,d0x5,d2x0,d2x1,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitStationaryE64Bound64


section UnitStableA3263
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDdz:Rules53 .a 32 ⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.ucJ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,re,ez,ezr,z0x0,z0x1,z0x3,d0x0]
   ·obtain d1x0|d1x0:=step53 k (-1)
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,z0x3,d1x0]
    ·obtain d2x0|d2x0:=step53 r 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,re,un,ezr,z0x0,z0x1,z0x3,d1x0,d2x0]
     ·obtain d3x0|d3x0:=ubS (ubj a) (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ay,ez,erz,z0x0,z0x1,z0x3,d0x1,d2x0,d3x0]
      ·obtain d4x0|d4x0:=step53 e 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x1,z0x3,d1x0,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,d2x0,d4x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,d0x1,d0x2]
  ·rcases h.ucJ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,re,ez,ezr,z0x0,z0x1,z0x3,z0x4,d0x0]
   ·obtain d1x0|d1x0:=step53 k (-1)
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,z0x3,z0x4,d1x0]
    ·obtain d2x0|d2x0:=step53 r 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,un,ezr,z0x0,z0x1,z0x3,z0x4,d1x0,d2x0]
     ·obtain d3x0|d3x0:=ubS (ubj a) (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ez,erz,z0x0,z0x1,z0x3,z0x4,d0x1,d2x0,d3x0]
      ·obtain d4x0|d4x0:=step53 e 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,z0x0,z0x1,z0x3,z0x4,d1x0,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,z0x4,d2x0,d4x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,ez,erz,z0x0,z0x1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,ez,erz,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,ez,erz,z0x0,z0x1]
  ·obtain d0x0|d0x0:=h.byR74 3
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·obtain d1x0|d1x0:=step53 k (-1)
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.so,h.cz,un,ut,ez,z0x0,z0x2,d0x0,d1x0]
    ·rcases h.ucJ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,uv,uk,ez,kz,z0x2,d0x0,d2x0]
     ·obtain d3x0|d3x0:=step53 a 1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·obtain d5x0|d5x0:=step53 r 8
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d0x0,d1x0,d4x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d2x1,d3x0,d4x0,d5x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,kz,z0x0,z0x2,d0x0,d4x0,d4x5,ve]
      ·obtain d4x0|d4x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x0,d4x0]
       ·obtain d5x0|d5x0:=step53 r 8
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d0x0,d1x0,d5x0,d6x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d6x1]
        ·obtain d6x0|d6x0:=step53 w 0
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d5x0,d6x0,d7x0]
          ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d7x0
           linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d7x1]
         ·obtain d7x0|d7x0:=step53 e 0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d1x0,d5x0,d7x0]
          ·obtain d8x0|d8x0:=step53 k 0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ez,d6x0,d7x0,d8x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d6x0,d7x0,d8x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d2x1,d2x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d2x1,d2x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d2x1,d2x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d2x1,d2x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d2x1,d2x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,cm,hg,z0x1,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hg,z0x0,z0x2,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,z0x1,z0x2,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.cz,un,ut,cm,ie,ef,gr,her,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,d0x0]
   ·obtain d0x0|d0x0:=step53 w 1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain d2x0|d2x0:=step53 k (-1)
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hs,re,ie,hk,d0x0,d2x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.cz,re,un,ut,hk,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
     ·have vr:=hv d1x0
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hk,g0x0,wax0,wax2,d1x0,d1x5,vr]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ie,hk,g0x0,wax0,wax2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,re,un,ut,cm,ie,hk,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,ie,hk,lmu,g0x0,y,d0x0,d1x1]
    ·rcases uca nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hk,lmu,y,d0x0,d1x0,d1x1,d2x0]
     ·obtain d3x0|d3x0:=step53 w 1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·obtain d5x0|d5x0:=step53 k (-1)
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hs,re,ie,hk,d3x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.cz,re,un,ut,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d5x0]
       ·have vr:=hv d4x0
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hk,y,d1x0,d1x1,d2x0,d2x1,d4x0,d4x5,vr]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ie,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,cm,ie,hk,lmu,y,d0x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax3]
   ·obtain d0x0|d0x0:=h.byR74 10
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·obtain d1x0|d1x0:=ubS (ubj a) (by decide) 0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·obtain d3x0|d3x0:=step53 k 20
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,g0x0,wax0,d0x0,d1x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,g0x0,wax0,wax2,d0x0,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hg,high.eq,wax0,wax2,d2x0,d2x1,d2x5]
     ·obtain d2x0|d2x0:=step53 k 20
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,ya,hg,high.eq,wax0,wax2,d1x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,un,ut,ya,high.eq,g0x0,wax0,wax2,d1x0,d2x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,d1x0,d3x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,ie,lm,la,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,ie,lm,la,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,ie,lm,la,high.eq,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitStableA3263

section UnitStableG12863
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDd5 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.oddLimit,re,un,ut,ue,yn,hmin,erz,z0x0,z0x1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hmin,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,uv,hmin,hg,z0x1,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,hmin,hg,z0x0,z0x1,d0x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain d2x0|d2x0:=step53 k 57
     ·obtain d3x0|d3x0:=step53 r 140
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,z0x0,d0x0,d3x0]
      ·obtain d4x0|d4x0:=h.byH74 8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,cm,z0x0,z0x1,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d2x0,d4x0]
     ·obtain d3x0|d3x0:=h.byH74 8
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,un,ut,cm,hg,z0x0,z0x1,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,cm,hmin,hg,z0x0,z0x1,d0x0,d1x0,d4x0,d4x1,d4x5]
      ·obtain d4x0|d4x0:=step53 r 158
       ·obtain d5x0|d5x0:=h.byR74 78
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d3x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,z0x0,d0x0,d3x0,d4x0,d5x0]
       ·obtain d5x0|d5x0:=h.byH74 9
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,z0x0,z0x1,d1x0,d4x0,d5x0,d6x0,d7x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,z0x0,z0x1,d0x0,d1x0,d3x0,d6x0,d7x0,d7x1,d7x5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,z0x0,z0x1,d0x0,d1x0,d3x0,d6x0,d6x1]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,z0x0,z0x1,d0x0,d1x0,d3x0,d6x0,d6x1]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,z0x0,z0x1,d0x0,d1x0,d3x0,d6x0,d6x1]
        ·obtain d6x0|d6x0:=h.byR74 87
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d5x0,d6x0]
         ·obtain d7x0|d7x0:=h.byH74 10
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,un,ut,av,cm,z0x0,z0x1,d0x0,d1x0,d6x0,d7x0]
          ·obtain d8x0|d8x0:=step53 r 193
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,un,ut,hg,z0x0,z0x1,d0x0,d1x0,d7x0,d8x0]
           ·obtain d9x0|d9x0:=h.byR74 96
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d8x0,d9x0]
            ·obtain d10x0|d10x0:=h.byH74 11
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,un,ut,av,cm,z0x0,z0x1,d0x0,d1x0,d9x0,d10x0]
             ·obtain d11x0|d11x0:=step53 k 86
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hg,z0x0,z0x1,d0x0,d1x0,d10x0,d11x0]
              ·obtain d12x0|d12x0:=h.byH74 12
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d1x0,d11x0,d12x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hg,z0x0,z0x1,d0x0,d1x0,d12x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,cm,hmin,z0x0,z0x1,d0x0,d1x0]
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hmin,z0x0,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,hmin,gr,her,z0x0,z0x2,d0x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,cm,hmin,gr,her,hw,z0x2,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,cm,hmin,gr,her,hw,z0x0,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hmin,hg,hk,hX,lmu,wax0,wax1,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,hmin,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hmin,hg,hk,lmu,wax0,wax2,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·obtain d1x0|d1x0:=step53 w 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,re,un,ut,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·obtain d2x0|d2x0:=step53 b 0
      ·obtain d3x0|d3x0:=step53 k 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,un,ut,hmin,hs,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,un,ut,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
      ·obtain d3x0|d3x0:=step53 w 1
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,re,un,ut,hmin,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hmin,hk,g0x0,wax0,wax1,wax2,d3x0]
    ·have vr:=hv d0x0
     obtain d1x0|d1x0:=h.byR74 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,cm,hmin,hk,hL,hX,lmu,g0x0,y,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,cm,hmin,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,un,ut,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·obtain d0x0|d0x0:=h.byR74 57
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,hmin,hg,la,high.eq,wax0,wax1,d0x0]
    ·obtain d1x0|d1x0:=h.byH74 8
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,un,ut,uv,g0x0,wax0,wax1,d0x0,d1x0]
     ·obtain d2x0|d2x0:=h.byR74 64
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,hg,la,high.eq,wax0,wax1,d1x0,d2x0]
      ·obtain d3x0|d3x0:=h.byH74 9
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,un,ut,uv,g0x0,wax0,wax1,d2x0,d3x0]
       ·obtain d4x0|d4x0:=step53 r 144
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,hg,la,high.eq,wax0,wax1,d3x0,d4x0]
        ·obtain d5x0|d5x0:=h.byH74 10
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,la,high.eq,g0x0,wax0,wax1,d4x0,d5x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,hg,la,high.eq,wax0,wax1,d5x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·obtain d0x0|d0x0:=h.byR74 44
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,hmin,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·obtain d1x0|d1x0:=h.byH74 8
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.bi,h.so,un,ut,uv,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·obtain d2x0|d2x0:=step53 r 101
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.bi,un,ut,hg,la,high.eq,wax0,wax1,wax2,d1x0,d2x0]
      ·obtain d3x0|d3x0:=h.byR74 50
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d2x0,d3x0]
       ·obtain d4x0|d4x0:=h.byH74 9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,g0x0,wax0,wax1,wax2,d3x0,d4x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,hg,la,high.eq,wax0,wax1,wax2,d4x0]
   ·rcases h.ubv high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain d2x0|d2x0:=step53 r 85
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hmin,hg,lm,d0x1,d1x0,d2x0]
      ·obtain d3x0|d3x0:=h.byR74 42
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d2x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,hmin,high.eq,high.w2,g0x0,wax0,y7,d0x2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,y7,d1x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,hmin,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.ubv high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,av,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0]
     ·obtain d3x0|d3x0:=h.byR74 84
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hmin,lm,g0x0,d3x0]
      ·obtain d4x0|d4x0:=h.byH74 8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.ha,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x2,d3x0,d4x0]
       ·obtain d5x0|d5x0:=h.byR74 95
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d4x0,d5x0]
        ·obtain d6x0|d6x0:=h.byH74 9
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x2,d5x0,d6x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,high.eq,high.w2,g0x0,g0x1,y,d0x0,d2x2,d6x0]
     ·obtain d3x0|d3x0:=step53 k 181
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hmin,lm,high.eq,g0x0,d0x0,d1x0,d2x1,d3x0]
      ·obtain d4x0|d4x0:=h.byH74 8
       ·obtain d5x0|d5x0:=step53 p 192
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d2x3,d3x0,d4x0,d5x0]
        ·obtain d6x0|d6x0:=step53 r 170
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hmin,lm,g0x0,d1x0,d2x1,d6x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d3x0,d4x0,d6x0]
       ·obtain d5x0|d5x0:=h.byR74 95
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,d2x1,d4x0,d5x0]
        ·obtain d6x0|d6x0:=h.byH74 9
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d5x0,d6x0]
         ·obtain d7x0|d7x0:=step53 w 426
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.ha,high.eq,g0x0,d1x0,d2x2,d6x0,d7x0]
          ·obtain d8x0|d8x0:=h.byH74 10
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d7x0,d8x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d8x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,cm,hmin,lm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,cm,hmin,lm,high.eq,high.w2,high.w5,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitStableG12863
