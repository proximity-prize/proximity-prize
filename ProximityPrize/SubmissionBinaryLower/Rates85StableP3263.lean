import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
section ProofsStableP3263
section UnitStableP3263
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem Kfm:Rules53 .p 32 ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩:=by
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
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,re,ezr,z0x0,z0x1,z0x2,z0x3,d0x0]
   ·obtain d1x0|d1x0:=step53 k (-1)
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain d3x0|d3x0:=step53 r 0
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,ut,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,z0x0,z0x1,z0x2,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
  ·rcases h.ucJ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,re,ezr,z0x0,z0x1,z0x2,z0x4,d0x0]
   ·obtain d1x0|d1x0:=step53 k (-1)
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain d3x0|d3x0:=step53 r 0
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,ut,z0x0,z0x1,z0x2,z0x4,d1x0,d2x0,d3x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,d1x0,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,z0x0,z0x1,z0x2,z0x4,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,erz,z0x0,z0x1]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,erz,z0x0,z0x2]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,erz,z0x0,z0x1]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ez,kz,kwz,z0x0,z0x2]
  ·obtain d0x0|d0x0:=h.byR74 7
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·obtain d1x0|d1x0:=ubV hb0 (by decide) (-3)
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ez,kwz,z0x1,d1x0]
    ·rcases h.ucJ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,uk,ez,z0x1,d0x0,d1x0,d2x0]
     ·obtain d3x0|d3x0:=step53 k (-1)
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.so,h.pay.pole.1,ut,ez,z0x1,d0x0,d1x0,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·obtain d5x0|d5x0:=step53 w 0
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,z0x1,d0x0,d3x0,d4x0,d5x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d3x0,d4x0,d5x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,kz,z0x0,z0x1,d0x0,d4x0,d4x5,ve]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a9,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,cm,hg,z0x1,d0x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,cm,hg,z0x1,z0x2,d0x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,cm,hg,z0x1,z0x2,d0x0]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,un,ut,cm,ef,gr,hw,z0x0,z0x1,z0x2,d0x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hX,h.q.hv.2,h.bi,h.so,h.pay.pole.1,cm,ie,gr,a9,z0x0,z0x1,z0x2,d0x0,d0x5]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,un,ut,uv,cm,ef,gr,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·obtain d0x0|d0x0:=step53 w 1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain d2x0|d2x0:=step53 k (-1)
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hs,re,ie,hk,d0x0,d2x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.bi,h.so,re,un,ut,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·have vr:=hv d1x0
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,hs,g0x0,wax0,wax1,wax2,d1x0,d1x5,vr]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ie,hk,g0x0,wax0,wax1,wax2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with d0x0|d0x0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,cm,hk,hL,hX,lmu,g0x0,y,d0x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,re,un,ut,cm,ie,hk,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,a7,a8,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hg,ie,la,high.eq,wax0,wax1]
   ·obtain d0x0|d0x0:=h.byR74 12
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ie,g0x0,wax0,wax1,wax2,wax3,d0x0]
   ·obtain d0x0|d0x0:=step53 r 22
    ·obtain d1x0|d1x0:=h.byR74 10
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·obtain d1x0|d1x0:=ubS (ubj a) (by decide) 0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,un,ut,ay,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,d2x0,d2x1,d2x5]
     ·obtain d2x0|d2x0:=step53 k 20
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,un,ut,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,un,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ya,d1x0,d3x1]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases a7 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ie,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases a8 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.ubv high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0]
    ·obtain d2x0|d2x0:=h.byR74 31
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.2,h.bi,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d3x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain d3x0|d3x0:=step53 b 0
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hi,h.pay.pole.1,ut,lm,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d2x0,d3x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.bi,d1x1,d2x0,d3x0]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,cm,ie,lm,la,high.eq,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitStableP3263
end ProofsStableP3263
