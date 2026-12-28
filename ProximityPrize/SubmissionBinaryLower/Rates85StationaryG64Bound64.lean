import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
section UnitStationaryE32Bound64
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem K1F:EvenRules53 32 ⟨194682818,92332689,-100466933,50738830,30443528,-48709034,-46679539,0,12177321,37558602,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,un,ut,erz,kz,d0x0]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,erz,d0x0]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,kz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain d0x0|d0x0:=step53 k 0
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,un,ut,ue,hg,hw,d0x0]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d0x0,d1x0]
   ·obtain d2x0|d2x0:=step53 k 2
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d1x0,d1x2,d1x3,d2x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,hw,d1x0,d2x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain d0x0|d0x0:=h.byR74 10
  ·obtain d1x0|d1x0:=ubV hb0 (by decide) 2
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,cm,hg,high.w2,d0x0,d1x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.ueM high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,lm,high.eq,d0x0,d1x0,d2x0]
    ·obtain d3x0|d3x0:=step53 k 21
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·obtain d5x0|d5x0:=h.byR74 12
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,hg,la,high.eq,d4x0,d5x0]
       ·obtain d6x0|d6x0:=step53 a 0
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 1
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.so,un,ut,hg,ie,la,hw,high.eq,d6x0,d7x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,av,high.eq,d1x0,d5x0,d6x0,d7x0]
        ·obtain d7x0|d7x0:=step53 k 19
         ·obtain d8x0|d8x0:=step53 w 38
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hg,la,high.eq,d6x0,d8x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.b0,h.so,ie,high.eq,d1x0,d2x0,d5x0,d7x0,d8x0]
         ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,high.eq,d1x0,d2x0,d4x0,d5x0,d7x0,d8x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,la,high.eq,d1x0,d2x0,d5x0,d8x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 2
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 2
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
    ·obtain d3x0|d3x0:=ubS (ubj a) (by decide) 0
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ay,d2x1,d3x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·obtain d5x0|d5x0:=step53 k 19
       ·obtain d6x0|d6x0:=step53 r 26
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d2x1,d4x0,d6x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hg,d5x0,d6x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·obtain d7x0|d7x0:=h.byR74 13
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d4x0,d5x0,d6x0,d7x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,hg,d4x0,d7x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[d2x1,d6x1]
      ·rcases h.ubv high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[d2x0,d5x0]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d4x0,d5x1]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d4x0,d5x1]
       ·obtain d6x0|d6x0:=step53 k 26
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,ie,high.eq,d1x0,d2x1,d2x2,d4x0,d6x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d5x1,d6x0]
       ·obtain d6x0|d6x0:=step53 k 26
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,ie,high.eq,d1x0,d2x1,d2x2,d4x0,d6x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d5x1,d6x0]
    ·rcases h.ubv high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[d2x0,d3x0]
     ·obtain d4x0|d4x0:=ubS (ubj a) (by decide) 0
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ay,d2x1,d4x0]
      ·obtain d5x0|d5x0:=step53 w 43
       ·obtain d6x0|d6x0:=step53 k 21
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x0,d2x2,d5x0,d6x0]
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·obtain d8x0|d8x0:=ubV hb0 (by decide) 2
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,d2x2,d5x0,d6x0,d8x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,d2x1,d5x0,d7x0,d8x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[d2x1,d7x1]
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 2
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,hg,high.eq,d2x2,d6x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,d1x0,d3x1,d3x2,d5x0,d6x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·obtain d5x0|d5x0:=step53 a 2
       ·obtain d6x0|d6x0:=ubS (ubj a) (by decide) 0
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ay,d2x1,d6x0]
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 2
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d2x2,d5x0,d7x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x1,d4x0,d5x0,d7x0]
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 2
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,hg,high.eq,d2x2,d6x0]
        ·obtain d7x0|d7x0:=step53 a 3
         ·obtain d8x0|d8x0:=step53 p 58
          ·obtain d9x0|d9x0:=step53 e 0
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hi,d3x1,d4x0,d9x0]
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d4x0,d6x0,d7x0,d9x0]
          ·obtain d9x0|d9x0:=step53 e 0
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hi,d3x1,d4x0,d9x0]
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d4x0,d6x0,d7x0,d9x0]
         ·obtain d8x0|d8x0:=ubS (ubj a) (by decide) 1
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ay,d7x0,d8x0]
          ·obtain d9x0|d9x0:=h.byR74 11
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,hg,lm,d3x1,d4x0,d7x0,d9x0]
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x1,d4x0,d6x0,d9x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[d2x1,d4x1]
     ·obtain d4x0|d4x0:=ubS (ubj a) (by decide) 0
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ay,d2x1,d4x0]
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 2
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,hg,ie,hw,high.eq,d3x1,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 1
         ·obtain d8x0|d8x0:=h.byR74 11
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,lm,high.eq,d1x0,d2x1,d5x0,d6x0,d8x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hi,ay,ie,high.eq,d1x0,d2x2,d7x0,d8x0]
         ·obtain d8x0|d8x0:=h.byR74 11
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d5x0,d6x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=step53 k 26
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d5x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=h.byR74 12
            ·obtain d11x0|d11x0:=step53 w 45
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,d5x0,d6x0,d8x0,d11x0]
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x2,d6x0,d9x0,d10x0,d11x0]
            ·obtain d11x0|d11x0:=step53 k 27
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d5x0,d6x0,d10x0,d11x0]
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d5x0,d6x0,d11x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[d2x1,d6x1]
     ·obtain d4x0|d4x0:=ubS (ubj a) (by decide) 0
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ay,d2x1,d4x0]
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 2
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,hg,ie,hw,high.eq,d3x1,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 1
         ·obtain d8x0|d8x0:=h.byR74 11
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,lm,high.eq,d1x0,d2x1,d5x0,d6x0,d8x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hi,ay,ie,high.eq,d1x0,d2x2,d7x0,d8x0]
         ·obtain d8x0|d8x0:=h.byR74 11
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d5x0,d6x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=step53 k 26
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d5x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=h.byR74 12
            ·obtain d11x0|d11x0:=step53 w 45
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,d5x0,d6x0,d8x0,d11x0]
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x2,d6x0,d9x0,d10x0,d11x0]
            ·obtain d11x0|d11x0:=step53 k 27
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d5x0,d6x0,d10x0,d11x0]
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d5x0,d6x0,d11x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[d2x1,d6x1]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.b0,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.b0,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitStationaryE32Bound64
section UnitStableG12863
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem K1G {P:ℤ} (hp0:128<=P):Rules53 .g P ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have a7:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.oddLimit,re,un,ut,ue,yn,a7,erz,z0x0,z0x1]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,un,ut,a7,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,un,ut,a7,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,a7,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have a7:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a8,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,uv,a7,hg,z0x1,d0x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,a7,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,a7,hg,z0x0,z0x1,d0x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain d2x0|d2x0:=step53 k 57
     ·obtain d3x0|d3x0:=step53 r 140
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,a7,hg,z0x0,d0x0,d3x0]
      ·obtain d4x0|d4x0:=h.byH74 8
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,cm,z0x0,z0x1,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d2x0,d4x0]
     ·obtain d3x0|d3x0:=h.byH74 8
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,un,ut,cm,hg,z0x0,z0x1,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,cm,a7,hg,z0x0,z0x1,d0x0,d1x0,d4x0,d4x1,d4x5]
      ·obtain d4x0|d4x0:=step53 r 158
       ·obtain d5x0|d5x0:=h.byR74 78
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d3x0,d5x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,z0x0,d0x0,d3x0,d4x0,d5x0]
       ·obtain d5x0|d5x0:=h.byH74 9
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,z0x0,z0x1,d1x0,d4x0,d5x0,d6x0,d7x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,z0x0,z0x1,d0x0,d1x0,d3x0,d6x0,d7x0,d7x1,d7x5]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,z0x0,z0x1,d0x0,d1x0,d3x0,d6x0,d6x1]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,z0x0,z0x1,d0x0,d1x0,d3x0,d6x0,d6x1]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,z0x0,z0x1,d0x0,d1x0,d3x0,d6x0,d6x1]
        ·obtain d6x0|d6x0:=h.byR74 87
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d5x0,d6x0]
         ·obtain d7x0|d7x0:=h.byH74 10
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,un,ut,av,cm,z0x0,z0x1,d0x0,d1x0,d6x0,d7x0]
          ·obtain d8x0|d8x0:=step53 r 193
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,un,ut,hg,z0x0,z0x1,d0x0,d1x0,d7x0,d8x0]
           ·obtain d9x0|d9x0:=h.byR74 96
            ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,d8x0,d9x0]
            ·obtain d10x0|d10x0:=h.byH74 11
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,un,ut,av,cm,z0x0,z0x1,d0x0,d1x0,d9x0,d10x0]
             ·obtain d11x0|d11x0:=step53 k 86
              ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hg,z0x0,z0x1,d0x0,d1x0,d10x0,d11x0]
              ·obtain d12x0|d12x0:=h.byH74 12
               ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d1x0,d11x0,d12x0]
               ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hg,z0x0,z0x1,d0x0,d1x0,d12x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,cm,a7,z0x0,z0x1,d0x0,d1x0]
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[a7,z0x0,d0x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,a7,gr,a8,z0x0,z0x2,d0x1]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,cm,a7,gr,a8,hw,z0x2,d0x0]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,cm,a7,gr,a8,hw,z0x0,z0x2]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,cm,a7,gr,a8,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have a7:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,a7,hg,hk,hX,lmu,wax0,wax1,d0x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,a7,hg,hk,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,a7,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,a7,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,a7,hg,hk,lmu,wax0,wax2,wax3,d0x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,a7,hg,hk,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·obtain d1x0|d1x0:=step53 w 0
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,re,un,ut,a7,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·obtain d2x0|d2x0:=step53 b 0
      ·obtain d3x0|d3x0:=step53 k 0
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,un,ut,a7,hs,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,un,ut,a7,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
      ·obtain d3x0|d3x0:=step53 w 1
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.bi,re,un,ut,a7,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,a7,hk,g0x0,wax0,wax1,wax2,d3x0]
    ·have vr:=hv d0x0
     obtain d1x0|d1x0:=h.byR74 0
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,vr,d1x0]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,a7,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with d0x0|d0x0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,cm,a7,hk,hL,hX,lmu,g0x0,y,d0x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,cm,a7,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have a7:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,ab,a9,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,a7,hg,hw,high.eq,wax0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,a7,hg,hw,high.eq,wax0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,un,ut,a7,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·obtain d0x0|d0x0:=h.byR74 57
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,a7,hg,la,high.eq,wax0,wax1,d0x0]
    ·obtain d1x0|d1x0:=h.byH74 8
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,un,ut,uv,g0x0,wax0,wax1,d0x0,d1x0]
     ·obtain d2x0|d2x0:=h.byR74 64
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,hg,la,high.eq,wax0,wax1,d1x0,d2x0]
      ·obtain d3x0|d3x0:=h.byH74 9
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,un,ut,uv,g0x0,wax0,wax1,d2x0,d3x0]
       ·obtain d4x0|d4x0:=step53 r 144
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,hg,la,high.eq,wax0,wax1,d3x0,d4x0]
        ·obtain d5x0|d5x0:=h.byH74 10
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,la,high.eq,g0x0,wax0,wax1,d4x0,d5x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,hg,la,high.eq,wax0,wax1,d5x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,a7,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·obtain d0x0|d0x0:=h.byR74 44
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,a7,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·obtain d1x0|d1x0:=h.byH74 8
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.bi,h.so,un,ut,uv,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·obtain d2x0|d2x0:=step53 r 101
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.bi,un,ut,hg,la,high.eq,wax0,wax1,wax2,d1x0,d2x0]
      ·obtain d3x0|d3x0:=h.byR74 50
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,d2x0,d3x0]
       ·obtain d4x0|d4x0:=h.byH74 9
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,g0x0,wax0,wax1,wax2,d3x0,d4x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,hg,la,high.eq,wax0,wax1,wax2,d4x0]
   ·rcases h.ubv high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,uv,av,a7,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,a7,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain d2x0|d2x0:=step53 r 85
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.ha,a7,hg,lm,d0x1,d1x0,d2x0]
      ·obtain d3x0|d3x0:=h.byR74 42
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,d2x0,d3x0]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x0]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,a7,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,a7,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,uv,av,a7,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,a7,high.eq,high.w2,g0x0,wax0,y7,d0x2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,a7,lm,high.eq,g0x0,wax0,y7,d1x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,a7,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,a7,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,a7,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ab g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,a7,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,a7,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.ubv high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,av,a7,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0]
     ·obtain d3x0|d3x0:=h.byR74 84
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,a7,lm,g0x0,d3x0]
      ·obtain d4x0|d4x0:=h.byH74 8
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.ha,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x2,d3x0,d4x0]
       ·obtain d5x0|d5x0:=h.byR74 95
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d4x0,d5x0]
        ·obtain d6x0|d6x0:=h.byH74 9
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x2,d5x0,d6x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,high.eq,high.w2,g0x0,g0x1,y,d0x0,d2x2,d6x0]
     ·obtain d3x0|d3x0:=step53 k 181
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,a7,lm,high.eq,g0x0,d0x0,d1x0,d2x1,d3x0]
      ·obtain d4x0|d4x0:=h.byH74 8
       ·obtain d5x0|d5x0:=step53 p 192
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d2x3,d3x0,d4x0,d5x0]
        ·obtain d6x0|d6x0:=step53 r 170
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.ha,a7,lm,g0x0,d1x0,d2x1,d6x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d3x0,d4x0,d6x0]
       ·obtain d5x0|d5x0:=h.byR74 95
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,d2x1,d4x0,d5x0]
        ·obtain d6x0|d6x0:=h.byH74 9
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d5x0,d6x0]
         ·obtain d7x0|d7x0:=step53 w 426
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hi,h.q.ha,high.eq,g0x0,d1x0,d2x2,d6x0,d7x0]
          ·obtain d8x0|d8x0:=h.byH74 10
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d7x0,d8x0]
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d8x0]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,a7,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,a7,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,a7,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases a9 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,cm,a7,la,high.eq,g0x0,y,d0x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,cm,a7,lm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,cm,a7,lm,high.eq,high.w2,high.w5,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,a7,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitStableG12863
