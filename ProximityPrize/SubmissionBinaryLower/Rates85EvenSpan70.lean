import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsEvenSpan70
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChS:EvenRules53 128 ⟨404315577830,315755069231,-303812053970,142075992713,106556994035,-35518996678,-142075986713,0,35518996678,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.b0,h.bi,h.so,un,ut,ezr,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain d0x0|d0x0:=step53 k 2
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,re,un,ut,hg,hw,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d1x2,d1x3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain d0x0|d0x0:=h.byR74 42
  ·obtain d1x0|d1x0:=ubV hb0 (by decide) 2
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,d0x0,d1x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.ueM high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·obtain d3x0|d3x0:=h.byT74 0
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,d2x0,d3x0,d4x0]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 1
       ·obtain d6x0|d6x0:=h.byR74 43
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,av,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0]
       ·obtain d6x0|d6x0:=h.byR74 43
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,ya,ie,lm,high.w5,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·obtain d7x0|d7x0:=step53 k 106
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.w5,d1x0,d2x0,d3x0,d4x0,d7x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,un,hg,la,high.eq,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d6x0]
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 1
         ·obtain d8x0|d8x0:=h.byR74 43
          ·obtain d9x0|d9x0:=step53 p 802
           ·obtain d10x0|d10x0:=step53 k 106
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d4x0,d7x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,lm,high.eq,high.w5,d1x0,d5x0,d6x1,d8x0,d9x0,d10x0]
           ·obtain d10x0|d10x0:=step53 k 106
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d4x0,d7x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,lm,high.eq,high.w5,d1x0,d3x0,d5x0,d8x0,d10x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,d1x0,d3x0,d4x0,d5x0,d7x0,d8x0]
         ·obtain d8x0|d8x0:=h.byR74 43
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,un,ya,lm,high.w5,d1x0,d3x0,d4x0,d5x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=step53 k 106
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=h.byR74 44
            ·obtain d11x0|d11x0:=step53 w 173
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,d3x0,d4x0,d5x0,d8x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,un,high.w5,d1x0,d3x0,d5x0,d9x0,d10x0,d11x0]
            ·obtain d11x0|d11x0:=step53 k 107
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ie,high.w5,d1x0,d3x0,d4x0,d5x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,d1x0,d3x0,d4x0,d5x0,d11x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d5x4]
    ·obtain d3x0|d3x0:=step53 k 85
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d3x0,d4x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
    ·obtain d3x0|d3x0:=ubS (ubj a) (by decide) 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d3x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x1,d4x0]
      ·rcases h.ubv high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d4x0,d5x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d4x0,d5x1]
       ·obtain d6x0|d6x0:=step53 k 106
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d1x0,d2x1,d2x2,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d5x1,d6x0]
       ·obtain d6x0|d6x0:=step53 k 106
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d1x0,d2x1,d2x2,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d5x1,d6x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.ubv high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d4x0]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·obtain d6x0|d6x0:=step53 w 171
        ·obtain d7x0|d7x0:=step53 k 85
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x0,d2x2,d6x0,d7x0]
         ·obtain d8x0|d8x0:=ubV hb0 (by decide) 2
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,d2x2,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,d2x1,d3x0,d6x0,d8x0]
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x2,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d3x0,d4x1,d4x2,d6x0,d7x0]
      ·obtain d5x0|d5x0:=step53 a 2
       ·obtain d6x0|d6x0:=ubS (ubj a) (by decide) 0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d6x0]
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d2x2,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d4x1,d5x0,d7x0]
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x2,d6x0]
        ·obtain d7x0|d7x0:=step53 a 3
         ·obtain d8x0|d8x0:=step53 p 378
          ·obtain d9x0|d9x0:=step53 e 0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x0,d4x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d6x0,d7x0,d9x0]
          ·obtain d9x0|d9x0:=step53 e 0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x0,d4x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d6x0,d7x0,d9x0]
         ·obtain d8x0|d8x0:=ubS (ubj a) (by decide) 1
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d7x0,d8x0]
          ·obtain d9x0|d9x0:=h.byR74 43
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d3x0,d4x1,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d4x1,d6x0,d9x0]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d6x0]
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 1
         ·obtain d8x0|d8x0:=h.byR74 43
          ·obtain d9x0|d9x0:=step53 k 106
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d6x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,d1x0,d2x1,d3x0,d4x1,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,d1x0,d2x2,d7x0,d8x0]
         ·obtain d8x0|d8x0:=h.byR74 43
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d1x0,d3x0,d6x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=step53 k 106
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d6x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=h.byR74 44
            ·obtain d11x0|d11x0:=step53 w 173
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,d3x0,d6x0,d8x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d4x2,d9x0,d10x0,d11x0]
            ·obtain d11x0|d11x0:=step53 k 107
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d3x0,d6x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d6x0,d11x0]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d6x0]
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 1
         ·obtain d8x0|d8x0:=h.byR74 43
          ·obtain d9x0|d9x0:=step53 k 106
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d6x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,d1x0,d2x1,d3x0,d4x1,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,d1x0,d2x2,d7x0,d8x0]
         ·obtain d8x0|d8x0:=h.byR74 43
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d1x0,d3x0,d6x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=step53 k 106
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d6x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=h.byR74 44
            ·obtain d11x0|d11x0:=step53 w 173
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,d3x0,d6x0,d8x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d4x2,d9x0,d10x0,d11x0]
            ·obtain d11x0|d11x0:=step53 k 107
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d3x0,d6x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d6x0,d11x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x1,d3x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,d1x1]
theorem uChT:EvenRules53 512 ⟨404487143022,315840841210,-377297391341,142348376383,106352149241,-109509867761,-142035131730,0,35369747836,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain d0x0|d0x0:=step53 k 2
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·obtain d2x0|d2x0:=step53 k 0
    ·obtain d3x0|d3x0:=step53 i 0
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) (-1)
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,un,ut,hg,d1x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,un,ut,ue,hg,d2x0,d3x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,re,un,ut,hg,hw,d1x0,d3x0]
    ·obtain d3x0|d3x0:=h.byR74 0
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,hg,d1x0,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hw,d0x0,d4x0]
     ·obtain d4x0|d4x0:=step53 k 1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,hw,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d1x0,d4x0]
   ·obtain d2x0|d2x0:=ubV hb0 (by decide) 0
    ·obtain d3x0|d3x0:=step53 w (-1)
     ·obtain d4x0|d4x0:=step53 k 1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d1x0,d1x2,d1x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d1x0,d1x2,d3x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,hg,d1x0,d2x0,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·obtain d1x0|d1x0:=h.byR74 0
   ·obtain d2x0|d2x0:=ubV hb0 (by decide) 0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,d1x0,d2x0]
   ·obtain d2x0|d2x0:=step53 k 3
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d0x0,d3x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d3x0,d3x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·obtain d3x0|d3x0:=h.byR74 1
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,d3x0,d4x0]
     ·obtain d4x0|d4x0:=step53 k 4
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d3x0,d4x0,d5x0,d5x3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,d4x0]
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
  ·obtain d1x0|d1x0:=h.byR74 170
   ·obtain d2x0|d2x0:=ubV hb0 (by decide) 2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·obtain d3x0|d3x0:=ubV hb0 (by decide) 2
     ·obtain d4x0|d4x0:=h.byR74 204
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,d3x0,d4x0]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,ay,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·obtain d6x0|d6x0:=step53 a 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,high.eq,d0x0,d2x0,d3x0,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,high.eq,d3x0,d6x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·obtain d3x0|d3x0:=step53 r 1024
     ·rcases h.ubv high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·obtain d5x0|d5x0:=h.byR74 511
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,un,ie,lm,la,high.w2,d2x0,d2x1,d3x0,d4x0,d5x0]
      ·obtain d5x0|d5x0:=step53 i 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.pay.pole.1,un,lm,la,high.w2,d2x0,d2x1,d3x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,h.so,h.pay.pole.1,un,la,high.eq,d0x0,d2x0,d2x1,d4x1,d5x0]
      ·obtain d5x0|d5x0:=h.byR74 511
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d2x0,d4x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x0,d4x1,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d4x1]
     ·rcases h.ueM high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·obtain d5x0|d5x0:=h.byT74 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,av,high.eq,high.w5,d0x0,d2x0,d2x1,d4x0,d5x0]
       ·obtain d6x0|d6x0:=ubS (ubj a) (by decide) 0
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,la,high.eq,d2x0,d2x1,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,un,ay,high.eq,d0x0,d2x0,d2x1,d3x0,d5x0,d6x0,d7x0]
        ·obtain d7x0|d7x0:=step53 k 1024
         ·obtain d8x0|d8x0:=step53 i 0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,un,ya,high.eq,d2x0,d2x1,d5x0,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,un,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d5x0,d8x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,un,high.w5,d0x0,d2x0,d2x1,d5x0,d7x0]
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 7
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,la,high.eq,d2x0,d2x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,d0x0,d2x0,d2x1,d4x1,d4x2]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d4x1,d5x0]
       ·obtain d6x0|d6x0:=step53 k 1024
        ·obtain d7x0|d7x0:=step53 i 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,high.eq,d2x0,d4x1,d4x2,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.pay.pole.1,un,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d7x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.w5,d0x0,d2x0,d2x1,d6x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,lm,la,high.eq,d0x0,d2x1]
  ·obtain d1x0|d1x0:=ubV hb0 (by decide) 2
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsEvenSpan70
