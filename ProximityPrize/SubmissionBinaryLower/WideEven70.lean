import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem payE256unit364:EvenRules53 256 ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,uv,uk,ez,ezr,d0x0,d1x0,d2x0]
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pos,un,ez,d0x0,d2x0,d3x0]
     ·rcases step53 r (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,re,un,ezr,d0x0,d2x0,d3x0,d4x0]
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,un,d0x0,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d6x4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ez,erz,d0x0,d2x0,d4x0,d5x0]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,un,ezr,d0x0,d2x0]
    ·rcases step53 r (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,ezr,d0x0,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d3x0,d4x0]
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,d0x0,d2x0,d3x0,d5x0,d6x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,d4x0,d6x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d3x0,d5x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d1x1,d1x3,d2x0]
   ·rcases step53 a (2) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x2,d1x3,d2x0]
    ·rcases step53 k (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x3,d3x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ez,erz,az,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.q.hK,h.bi,h.pay.pos,h.pay.pole.1,uk,ez,kz,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,ut,uk,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0,d2x0]
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.bi,h.so,h.pay.pos,un,cm,hg,ie,la,high.eq,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (85) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,lm,high.eq,d3x0,d4x0,d5x1,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,d3x0,d4x0,d5x1,d6x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (85) with d8x0|d8x0
          ·rcases step53 k (212) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d3x0,d4x0,d9x0]
           ·rcases splitGap53 h.modT (by decide) (89) with d10x0|d10x0
            ·rcases h.vCases with d11x0|⟨d11x0,d11x1,d11x2,d11x3,d11x4,d11x5⟩
             ·rcases step53 p (276) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,un,lm,high.eq,d4x0,d5x1,d8x0,d9x0,d10x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,ie,lm,high.eq,d4x0,d5x1,d7x0,d9x0,d11x0,d12x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,d7x0,d11x4]
            ·rcases step53 w (342) with d11x0|d11x0
             ·rcases step53 r (170) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,high.eq,d4x0,d8x0,d9x0,d10x0,d11x0,d12x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.eq,d4x0,d8x0,d11x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,d3x0,d4x0,d6x0,d7x0,d8x0]
        ·rcases splitGap53 h.q.hp (by decide) (85) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d6x0,d7x0]
         ·rcases splitGap53 h.modT (by decide) (88) with d8x0|d8x0
          ·rcases step53 p (269) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,d3x0,d4x0,d5x1,d7x0,d8x0,d9x0]
           ·rcases step53 T (351) with d10x0|d10x0
            ·rcases splitGap53 h.modT (by decide) (87) with d11x0|d11x0
             ·rcases step53 p (279) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,d3x0,d4x0,d5x1,d7x0,d11x0,d12x0]
              ·rcases step53 r (172) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,d6x0,d7x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d3x0,d4x0,d5x1,d11x0,d12x0,d13x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,d10x0,d11x0]
            ·rcases h.vCases with d11x0|⟨d11x0,d11x1,d11x2,d11x3,d11x4,d11x5⟩
             ·rcases step53 k (212) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d7x0,d12x0]
              ·rcases step53 p (273) with d13x0|d13x0
               ·rcases step53 e (0) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,d3x0,d4x0,d12x0,d13x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,high.eq,high.w5,d3x0,d4x0,d5x1,d8x0,d11x0,d12x0,d14x0]
               ·rcases step53 a (4) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,lm,high.eq,d1x0,d4x0,d7x0,d10x0,d12x0,d14x0]
                ·rcases step53 e (0) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,d1x0,d3x0,d4x0,d10x0,d14x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,high.eq,high.w5,d4x0,d5x1,d7x0,d8x0,d11x0,d12x0,d13x0,d15x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d10x0,d11x4]
          ·rcases step53 p (266) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,high.w5,d3x0,d4x0,d7x0,d9x0]
           ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
            ·rcases step53 k (212) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d7x0,d11x0]
             ·rcases step53 p (268) with d12x0|d12x0
              ·rcases step53 w (344) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,d4x0,d7x0,d11x0,d12x0,d13x0]
               ·rcases splitGap53 h.q.hp (by decide) (86) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,d4x0,d13x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d3x0,d4x0,d8x0,d14x0]
              ·rcases step53 w (344) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d4x0,d7x0,d8x0,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ie,high.w5,d3x0,d4x0,d8x0,d10x0,d11x0,d12x0,d13x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,d8x0,d10x4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ie,lm,la,high.eq,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ie,lm,la,high.eq,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,cm,ie,lm,la,high.eq,d2x0,d4x1]
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d2x0]
    ·rcases step53 T (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d1x2,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,cm,hg,ie,high.eq,d1x0,d1x2,d2x1,d3x0,d5x0]
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,uv,ie,lm,high.eq,high.w5,d1x0,d2x1,d3x0,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,ie,lm,high.eq,d1x0,d1x2,d2x1,d3x0,d6x0,d6x1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,ie,lm,high.eq,d1x0,d1x2,d2x1,d3x0,d6x0,d6x1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,cm,ie,lm,high.eq,d1x0,d1x2,d2x1,d3x0,d6x1]
     ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d1x2,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,cm,hg,ie,high.eq,d1x2,d3x0,d5x0]
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
         ·rcases step53 p (270) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,d1x0,d2x1,d4x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases step53 k (212) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d5x0,d6x0,d9x0]
           ·rcases step53 p (274) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,d5x0,d6x0,d9x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,high.eq,high.w5,d1x0,d2x1,d5x0,d6x0,d7x0,d9x0,d10x0,d11x0]
            ·rcases step53 T (353) with d11x0|d11x0
             ·rcases step53 a (4) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,d1x0,d2x1,d4x0,d6x0,d9x0,d12x0]
              ·rcases step53 p (275) with d13x0|d13x0
               ·rcases splitGap53 h.modT (by decide) (87) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,d1x0,d2x1,d5x0,d6x0,d9x0,d13x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d11x0,d14x0]
               ·rcases splitGap53 h.modT (by decide) (87) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,d1x0,d2x1,d5x0,d6x0,d12x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d11x0,d14x0]
             ·rcases step53 a (4) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,um,ie,high.eq,high.w5,d4x0,d6x0,d9x0,d11x0,d12x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,um,ie,high.eq,high.w5,d5x0,d6x0,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,high.eq,high.w5,d1x0,d2x1,d4x0,d6x0,d7x0,d9x0,d10x0,d13x0]
         ·rcases step53 p (266) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,high.w5,d4x0,d5x0,d6x0,d8x0]
          ·rcases step53 k (212) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d5x0,d6x0,d9x0]
           ·rcases step53 p (268) with d10x0|d10x0
            ·rcases step53 w (344) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,d4x0,d6x0,d9x0,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (86) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,d6x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,ie,high.eq,high.w5,d1x0,d5x0,d6x0,d7x0,d12x0]
            ·rcases step53 w (344) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,d1x0,d4x0,d6x0,d7x0,d9x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,ie,high.w5,d1x0,d5x0,d6x0,d7x0,d9x0,d10x0,d11x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,ie,lm,high.eq,d1x2,d3x0,d6x0,d6x1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,ie,lm,high.eq,d1x2,d3x0,d6x0,d6x1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,cm,ie,lm,high.eq,d1x2,d3x0,d6x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,la,high.eq,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,high.eq,high.w2,d0x1,d0x2,d0x3,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,la,high.eq,high.w2,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,la,high.eq,high.w2,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,ie,la,high.eq,high.w2,d0x1,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases step53 w (341) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x2,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pole.1,ut,cm,hg,high.eq,d0x3,d1x0,d2x0,d3x0,d4x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x1,d1x0,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,hg,high.eq,d0x1,d0x2,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,high.eq,d0x1,d1x0,d2x0,d3x0,d4x0,d5x1,d5x2,d5x3,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d5x1,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (85) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d0x1,d1x0,d5x1,d7x0]
         ·rcases step53 k (171) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d0x2,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,high.w5,d0x1,d4x0,d7x0,d8x0,d9x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,ay,d0x2,d3x0,d8x0,d9x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d0x1,d1x0,d2x0,d4x0,d5x3,d7x0,d9x0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,hg,high.eq,d0x1,d0x2,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (104) with d11x0|d11x0
             ·rcases step53 k (220) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,high.eq,high.w5,d0x1,d1x0,d2x0,d4x0,d5x3,d10x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,high.eq,high.w5,d0x1,d1x0,d2x0,d4x0,d5x3,d11x0,d12x0]
             ·rcases step53 i (0) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,high.eq,high.w5,d0x1,d1x0,d2x0,d4x0,d10x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d0x1,d1x0,d12x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,lm,la,high.eq,d0x1,d1x0,d2x0,d4x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,d0x1,d1x0,d2x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,cm,hg,ie,high.eq,d0x1,d0x3,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,high.w5,d0x3,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d1x0,d3x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d1x0,d3x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,d1x0,d3x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,cm,hg,ie,high.eq,d0x1,d0x3,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,high.w5,d0x3,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d1x0,d3x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d1x0,d3x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,d1x0,d3x1]
theorem payE512unit406:EvenRules53 512 ⟨190863703859,2000,-259999999000,62054614701,119945395299,-182000000000,-111081689440,0,40163378880,260000002000,8150626783,5001218331,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,uv,uk,ez,ezr,d0x0,d1x0,d2x0]
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,un,ezr,d0x0,d2x0,d3x0]
     ·rcases step53 r (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,re,un,ezr,d0x0,d2x0,d3x0,d4x0]
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,un,d0x0,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d6x4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ez,erz,d0x0,d2x0,d4x0,d5x0]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d2x0]
    ·rcases step53 r (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,ezr,d0x0,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d3x0,d4x0]
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,d0x0,d2x0,d3x0,d5x0,d6x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,d4x0,d6x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d3x0,d5x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d1x1,d1x3,d2x0]
   ·rcases step53 a (2) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x2,d1x3,d2x0]
    ·rcases step53 k (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,d0x0,d1x1,d1x3,d3x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ez,erz,az,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,uk,hg,ie,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,hg,ie,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0,d2x0]
    ·rcases step53 r (341) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d3x0,d4x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,cm,hg,ie,high.eq,high.w2,d3x0,d4x0,d5x1]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d3x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (204) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.pay.pos,un,hg,la,high.eq,d2x0,d6x0,d7x0]
         ·rcases step53 a (0) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pos,un,av,ie,la,high.eq,d2x0,d4x0,d7x0,d8x0]
          ·rcases step53 k (307) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,hg,ie,d2x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,un,hg,ie,high.eq,d2x0,d6x0,d7x0,d8x0,d9x0]
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,d4x0,d5x0,d6x0,d7x1,d8x0]
          ·rcases splitGap53 h.modT (by decide) (173) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ya,ie,high.eq,high.w5,d4x0,d6x0,d7x1,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,ya,ie,high.eq,high.w5,d4x0,d6x0,d8x0,d9x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ie,lm,la,high.eq,d2x0,d4x0,d4x1]
      ·rcases splitGap53 h.q.hp (by decide) (511) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,un,ie,lm,high.eq,high.w2,d2x0,d4x0,d4x1,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,un,cm,ie,lm,la,high.eq,d2x0,d4x1]
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d2x0]
    ·rcases step53 r (342) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d1x2,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d6x0|d6x0
        ·rcases step53 T (2) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d1x2,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,uv,ay,high.eq,d0x1,d1x0,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d1x2,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.floor,uv,ay,ie,high.eq,d1x0,d2x1,d3x0,d4x0,d5x0,d8x0]
        ·rcases step53 k (341) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,hg,ie,high.eq,d1x0,d1x2,d2x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d6x0,d7x0,d8x0]
         ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x1,d4x0,d5x0,d7x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x1,d4x0,d5x0,d6x0,d8x0,d9x0]
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,uv,ay,ie,high.eq,d1x0,d2x1,d4x0,d5x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,uv,ay,ie,high.eq,d1x0,d2x1,d4x0,d5x0,d6x0,d9x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (171) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d7x0,d8x0]
          ·rcases step53 k (342) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ya,hg,ie,high.eq,d0x0,d5x0,d7x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d8x0,d9x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (172) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,d1x2,d7x0,d9x0,d10x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x1,d4x0,d6x0,d8x0,d11x0,d12x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,d7x0,d10x0,d11x0]
            ·rcases step53 k (343) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d0x1,d1x0,d4x0,d6x0,d9x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d10x0,d11x0,d13x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,um,ie,high.eq,d0x1,d4x0,d6x0,d7x0,d9x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d10x0,d11x0,d13x0]
             ·rcases step53 r (347) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (173) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d14x0|d14x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,d1x2,d11x0,d12x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.bi,ie,high.eq,high.w5,d0x1,d2x1,d4x0,d6x0,d10x0,d15x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,d7x0,d13x0,d14x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,d12x0,d13x0]
              ·rcases step53 w (688) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d14x0|d14x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d0x1,d1x0,d4x0,d6x0,d11x0,d14x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d0x1,d1x0,d4x0,d6x0,d12x0,d14x0,d15x0]
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.eq,d0x1,d1x0,d4x0,d6x0,d11x0,d13x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ya,hg,d0x1,d1x0,d6x0,d12x0,d13x0,d14x0,d15x0]
               ·rcases step53 k (344) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,d7x0,d13x0,d14x0]
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d15x0|d15x0
                 ·rcases step53 r (349) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (174) with d17x0|d17x0
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.w5,d4x0,d7x0,d13x0,d17x0]
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,d16x0,d17x0]
                  ·rcases splitMultiple53 hb0 (by decide) (2) with d17x0|d17x0
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d4x0,d13x0,d14x0,d15x0,d17x0]
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x1,d4x0,d6x0,d15x0,d16x0,d17x0]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,high.eq,d1x0,d2x1,d4x0,d6x0,d14x0,d16x0]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.bi,ya,ie,high.eq,high.w5,d0x1,d2x1,d4x0,d6x0,d15x0,d16x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,ya,hg,ie,high.eq,d1x0,d2x1,d5x0,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,ie,high.eq,high.w5,d1x0,d2x1,d3x0,d4x0,d6x0,d7x0,d8x0]
        ·rcases step53 k (341) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ya,hg,ie,high.eq,d1x0,d5x0,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d7x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (171) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,d1x2,d7x0,d8x0,d9x0]
           ·rcases splitGap53 h.modT (by decide) (173) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,ya,ie,high.w5,d1x0,d2x1,d3x0,d4x0,d5x0,d8x0,d9x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.floor,ya,ie,high.w5,d1x0,d3x0,d4x0,d5x0,d9x0,d10x0]
          ·rcases step53 k (342) with d9x0|d9x0
           ·rcases step53 w (685) with d10x0|d10x0
            ·rcases step53 r (344) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,d1x2,d7x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d9x0,d10x0,d12x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (172) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,d1x2,d7x0,d13x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d9x0,d10x0,d11x0,d14x0]
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,uv,ay,ie,high.eq,d1x0,d2x1,d4x0,d7x0,d12x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d9x0,d10x0,d11x0,d14x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.floor,uv,ie,high.eq,d1x0,d2x1,d4x0,d7x0,d13x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d9x0,d10x0,d11x0,d14x0]
               ·rcases step53 b (0) with d14x0|d14x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.so,h.pay.floor,uv,high.eq,d1x0,d2x1,d4x0,d7x0,d10x0,d13x0,d14x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d9x0,d10x0,d11x0,d15x0]
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.floor,uv,ie,high.eq,d1x0,d2x1,d4x0,d7x0,d10x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d9x0,d10x0,d11x0,d15x0]
            ·rcases step53 T (7) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,ie,high.eq,d1x0,d2x1,d4x0,d7x0,d10x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d8x0,d9x0,d12x0]
             ·rcases splitGap53 h.modT (by decide) (1) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[um,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.floor,ie,high.eq,d1x0,d2x1,d4x0,d9x0,d10x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d8x0,d9x0,d13x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.floor,uv,ie,high.eq,d1x0,d2x1,d4x0,d9x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,ie,high.eq,high.w5,d1x0,d2x1,d4x0,d8x0,d10x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ie,lm,high.eq,d1x0,d1x2,d2x1,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ie,lm,high.eq,d1x0,d1x2,d2x1,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,cm,ie,lm,high.eq,d1x0,d1x2,d2x1,d4x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (204) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,la,high.eq,d1x0,d2x0]
    ·rcases step53 a (0) with d3x0|d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pos,h.pay.pole.1,un,av,ie,la,high.eq,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,ut,ie,la,hw,high.eq,d1x0,d3x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
     ·rcases step53 k (307) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,d1x0,d2x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,high.eq,d1x0,d2x0,d3x0,d4x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,ya,high.eq,high.w2,d0x1,d0x3,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,ut,ie,la,high.eq,high.w2,d0x1,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (511) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,high.eq,high.w2,d0x1,d2x0,d2x1,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,cm,ie,la,high.eq,high.w2,d0x1,d0x2,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,d0x1,d0x2,d1x0,d3x0,d4x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x2,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,hg,high.eq,d0x1,d0x2,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.pay.pole.1,h.pay.floor,ut,high.eq,high.w5,d0x1,d0x3,d1x0,d2x0,d4x0,d6x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,lm,la,high.eq,d0x1,d1x0,d2x0,d4x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,d0x1,d1x0,d2x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
  ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d0x1,d1x0,d2x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,hg,ie,high.eq,d0x1,d0x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ie,high.eq,high.w5,d0x3,d1x0,d2x0,d4x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,lm,high.eq,d0x1,d2x0,d2x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d3x0]
     ·rcases step53 k (1023) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,d0x1,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,lm,high.eq,d0x1,d0x2,d2x0,d2x1,d4x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,ie,lm,high.eq,d0x1,d2x1]
  ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d0x1,d1x0,d2x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,hg,ie,high.eq,d0x1,d0x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,high.eq,high.w5,d0x3,d1x0,d2x0,d4x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,lm,high.eq,d0x1,d2x0,d2x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d3x0]
     ·rcases step53 k (1023) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,d0x1,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,lm,high.eq,d0x1,d0x2,d2x0,d2x1,d4x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,ie,lm,high.eq,d0x1,d2x1]
theorem payE1024unit433:EvenRules53 1024 ⟨260000002000,260000002000,-91291241363,-36552151587,82197782768,-45645621181,-36552157587,0,27458693992,260000002000,12889681123,5630828976,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,ezr,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.floor,um,rb,ezr,erz,az,hz.hw,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,ut,uv,ez,kz,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (4) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (0) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ue,hg,ie,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hw,d0x0,d1x0]
  ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
   ·rcases step53 r (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases step53 w (0) with d4x0|d4x0
      ·rcases step53 p (2) with d5x0|d5x0
       ·rcases step53 r (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,re,ut,rb,ie,d0x0,d1x0,d4x0,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.pay.pos,h.pay.floor,ut,av,hg,d0x0,d1x0,d3x0,d4x0,d6x0]
       ·rcases step53 r (0) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,re,ut,rb,hg,ie,d0x0,d1x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,re,ut,rb,hg,ie,d1x0,d4x0,d6x0,d7x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.pay.floor,ut,av,hg,d0x0,d1x0,d3x0,d4x0,d5x0,d6x0]
      ·rcases step53 r (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,re,ie,hw,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.pay.pos,h.pay.floor,ut,av,hg,hw,d0x0,d1x0,d3x0,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,d2x0,d3x0]
    ·rcases step53 k (5) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.floor,ut,hg,ie,d0x0,d1x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hw,d3x0,d4x0]
     ·rcases step53 r (3) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases step53 w (2) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.pay.floor,ut,hg,ie,d1x0,d3x0,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,ut,rb,hg,ie,d1x0,d2x0,d6x0,d7x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.floor,ut,hg,ie,hw,d1x0,d5x0,d6x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,d4x0,d5x0]
      ·rcases step53 k (6) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.floor,ut,hg,ie,d1x0,d3x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hw,d5x0,d6x0]
       ·rcases step53 r (5) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.floor,ut,hg,ie,hw,d1x0,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,d6x0,d7x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,h.pay.floor,ut,hg,ie,hw,d1x0,d6x0]
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,h.pay.floor,av,hg,hw,d0x0,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,uv,av,cm,hg,high.eq,d0x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,um,uv,lm,high.eq,high.w5,d0x1,d1x1,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,uv,av,lm,high.eq,d0x0,d0x1,d2x0,d4x0,d4x1]
      ·rcases step53 r (2049) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,av,ie,lm,d0x0,d2x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,uv,high.eq,high.w5,d0x0,d0x1,d2x0,d4x0,d4x1,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,uv,av,cm,lm,high.eq,d0x0,d0x1,d2x0,d4x1]
    ·rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
     ·rcases step53 k (683) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d3x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.w5,d3x0,d4x0,d5x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hg,high.eq,d3x0,d4x0,d5x0]
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases splitGap53 h.modT (by decide) (343) with d7x0|d7x0
         ·rcases step53 w (1365) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,un,av,hg,high.eq,d1x1,d3x0,d5x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,av,ie,lm,high.eq,d1x1,d3x0,d5x0,d6x0,d7x0,d8x0]
         ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
          ·rcases step53 p (1307) with d9x0|d9x0
           ·rcases step53 w (1365) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.floor,hg,ie,high.eq,d5x0,d9x0,d10x0]
            ·rcases splitGap53 h.modT (by decide) (344) with d11x0|d11x0
             ·rcases step53 p (1306) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,un,ie,lm,high.eq,d1x1,d3x0,d5x0,d6x0,d10x0,d11x0,d12x0]
              ·rcases h.vCases with d13x0|⟨d13x0,d13x1,d13x2,d13x3,d13x4,d13x5⟩
               ·rcases step53 a (0) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d6x0,d10x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,lm,high.eq,d1x1,d3x0,d5x0,d6x0,d8x0,d11x0,d12x0,d13x0,d14x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,d7x0,d13x4]
             ·rcases step53 p (1294) with d12x0|d12x0
              ·rcases step53 a (0) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d6x0,d10x0,d13x0]
               ·rcases step53 p (1293) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,lm,high.eq,d3x0,d5x0,d6x0,d14x0]
                ·rcases step53 k (852) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d5x0,d6x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,lm,high.eq,d3x0,d6x0,d12x0,d15x0]
              ·rcases step53 k (852) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d5x0,d6x0,d13x0]
               ·rcases step53 a (0) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d6x0,d10x0,d14x0]
                ·rcases step53 p (1300) with d15x0|d15x0
                 ·rcases step53 T (1380) with d16x0|d16x0
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,un,lm,high.eq,d1x1,d3x0,d6x0,d13x0,d15x0,d16x0]
                  ·rcases splitGap53 h.modT (by decide) (345) with d17x0|d17x0
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d8x0,d16x0,d17x0]
                   ·rcases step53 r (682) with d18x0|d18x0
                    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d14x0,d18x0]
                    ·rcases step53 w (1366) with d19x0|d19x0
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.floor,hg,d3x0,d8x0,d13x0,d14x0,d17x0,d18x0,d19x0]
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.eq,d3x0,d6x0,d19x0]
                 ·rcases h.vCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4,d16x5⟩
                  ·rcases step53 i (0) with d17x0|d17x0
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,high.eq,high.w5,d3x0,d6x0,d9x0,d13x0,d14x0,d17x0]
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,ie,lm,high.eq,d1x1,d6x0,d8x0,d13x0,d14x0,d15x0,d17x0]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,d11x0,d16x4]
           ·rcases step53 w (1365) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.ha,h.pay.floor,un,av,hg,ie,high.eq,d1x1,d3x0,d5x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,ie,lm,high.eq,high.w2,d1x1,d3x0,d6x0,d7x0,d8x0,d9x0,d10x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x0,d8x2]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d3x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d3x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d3x0,d6x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (409) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,hg,ie,la,high.eq,d2x0,d5x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,hg,ie,d2x0,d5x0,d6x0,d7x0]
        ·rcases step53 p (1328) with d7x0|d7x0
         ·rcases step53 T (1364) with d8x0|d8x0
          ·rcases step53 k (853) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,un,ie,lm,high.eq,high.w5,d1x1,d4x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,d1x1,d4x0,d5x0,d7x0,d8x0,d9x0]
          ·rcases step53 k (853) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d3x0,d4x0,d6x0,d9x0,d10x0]
            ·rcases splitGap53 h.modT (by decide) (342) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,ya,ie,high.eq,high.w5,d1x1,d4x0,d5x0,d6x0,d9x0,d10x0,d11x0]
             ·rcases step53 r (684) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,d3x0,d10x0,d12x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.w5,d4x0,d6x0,d9x0,d12x0,d13x0]
               ·rcases splitGap53 h.modT (by decide) (344) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.pay.floor,high.eq,high.w5,d1x1,d4x0,d5x0,d6x0,d12x0,d13x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.floor,high.eq,high.w5,d4x0,d5x0,d6x0,d12x0,d13x0,d14x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,ay,ie,high.eq,d1x1,d3x0,d4x0,d5x0,d7x0,d9x0,d10x0]
            ·rcases step53 r (684) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,d3x0,d10x0,d11x0]
             ·rcases splitGap53 h.modT (by decide) (342) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,d1x1,d4x0,d5x0,d7x0,d9x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,d4x0,d5x0,d7x0,d9x0,d11x0,d12x0]
         ·rcases step53 k (853) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,ie,high.eq,high.w5,d1x1,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases step53 T (1369) with d9x0|d9x0
           ·rcases step53 p (1333) with d10x0|d10x0
            ·rcases step53 r (684) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.pay.floor,un,lm,high.eq,d1x1,d4x0,d8x0,d9x0,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (342) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,un,high.eq,high.w5,d1x1,d4x0,d8x0,d9x0,d10x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,d1x1,d4x0,d5x0,d8x0,d12x0]
            ·rcases splitGap53 h.modT (by decide) (342) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,ay,ie,lm,high.eq,d1x1,d4x0,d5x0,d8x0,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (342) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,ya,high.eq,high.w2,high.w5,d1x1,d4x0,d5x0,d8x0,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,ie,high.eq,high.w5,d1x1,d4x0,d5x0,d8x0,d10x0,d13x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,d9x0,d11x0]
           ·rcases splitGap53 h.modT (by decide) (342) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d5x0,d9x0,d10x0]
            ·rcases step53 w (1366) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,ie,high.eq,d3x0,d4x0,d5x0,d8x0,d10x0,d11x0]
             ·rcases step53 r (684) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x0,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (342) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.floor,high.eq,high.w2,high.w5,d1x1,d4x0,d5x0,d7x0,d8x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,d4x0,d5x0,d8x0,d10x0,d13x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,uv,hg,high.eq,d2x0,d5x0,d5x2,d6x0]
        ·rcases step53 k (853) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d3x0,d4x0,d6x0,d7x0,d8x0]
          ·rcases step53 r (684) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,d3x0,d8x0,d9x0]
           ·rcases step53 e (0) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.w5,d4x0,d6x0,d7x0,d9x0,d10x0]
            ·rcases splitGap53 h.modT (by decide) (344) with d11x0|d11x0
             ·rcases step53 p (1298) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,uv,high.eq,high.w5,d1x1,d4x0,d5x0,d6x0,d9x0,d10x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.floor,uv,high.eq,high.w5,d1x1,d4x0,d5x0,d6x0,d9x0,d10x0,d12x0]
             ·rcases step53 p (1290) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,high.w5,d3x0,d4x0,d6x0,d12x0]
              ·rcases step53 a (5) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,um,ie,high.eq,d4x0,d6x0,d9x0,d10x0,d11x0,d13x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d13x0,d14x0]
                ·rcases step53 r (685) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d13x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.floor,uv,high.eq,high.w5,d4x0,d5x0,d6x0,d10x0,d11x0,d12x0,d15x0]
         ·rcases splitGap53 h.modT (by decide) (342) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (342) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,uv,lm,high.eq,d1x1,d4x0,d5x0,d5x2,d7x0,d8x0,d9x0]
           ·rcases step53 w (1368) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,uv,high.eq,d1x1,d4x0,d5x0,d7x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 h.modT (by decide) (341) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.pay.floor,uv,high.eq,high.w5,d1x1,d4x0,d5x0,d7x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,um,ie,high.eq,high.w5,d4x0,d7x0,d10x0,d11x0]
          ·rcases step53 p (1333) with d9x0|d9x0
           ·rcases step53 r (684) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,lm,d3x0,d5x2,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (342) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,um,ie,high.eq,high.w5,d1x1,d4x0,d7x0,d10x0,d11x0]
             ·rcases step53 w (1368) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,um,ie,high.eq,d4x0,d7x0,d8x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,um,ie,high.eq,high.w5,d4x0,d7x0,d8x0,d12x0]
           ·rcases step53 r (684) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,lm,d3x0,d5x2,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (342) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.floor,uv,high.eq,high.w5,d4x0,d5x0,d7x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.pay.floor,uv,high.eq,high.w5,d4x0,d5x0,d8x0,d9x0,d11x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,av,ie,lm,high.eq,high.w2,d1x1,d2x0,d4x0,d4x1]
      ·rcases step53 k (2049) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (8) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,av,ie,high.eq,high.w2,d2x0,d4x0,d4x1,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.w5,d4x0,d5x0,d6x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,av,ie,lm,high.eq,high.w2,d1x1,d4x0,d4x1,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,av,cm,ie,lm,high.eq,high.w2,d1x1,d2x0,d4x1]
  ·rcases splitGap53 h.q.hp (by decide) (341) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,ut,cm,high.eq,high.w2,d0x0,d0x3,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (409) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,ut,hg,ie,la,high.eq,d0x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pos,ut,ie,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,ut,ie,high.eq,d0x0,d0x3,d1x0,d2x0,d3x0,d4x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d4x0]
      ·rcases step53 k (684) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,hg,ie,high.eq,d0x0,d3x1,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d0x1,d1x0,d2x0,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (342) with d6x0|d6x0
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·rcases step53 p (9) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,d3x1,d5x0,d6x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,d0x1,d2x0,d3x3,d6x0,d8x0,d9x0]
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,d3x1,d5x0,d6x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,ut,ie,high.eq,d0x0,d0x1,d2x0,d3x1,d3x3,d6x0,d7x0,d9x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x1,d7x1]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,ut,ie,high.eq,d0x0,d2x0,d3x1,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,ut,ie,high.eq,d0x0,d0x1,d2x0,d3x3,d6x0,d7x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.floor,ut,hg,high.eq,d0x0,d3x2,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,ut,high.eq,d0x0,d0x1,d0x2,d1x0,d2x0,d3x3,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x1,d4x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.pay.pos,ut,high.eq,high.w2,d0x0,d0x1,d0x3,d2x0,d2x1]
    ·rcases step53 k (2049) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (8) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,ut,ie,high.eq,high.w2,d0x0,d2x0,d2x1,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,high.eq,high.w5,d0x1,d2x0,d3x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ie,high.eq,d0x0,d0x1,d0x3,d2x0,d2x1,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.pay.pos,ut,cm,high.eq,high.w2,d0x0,d0x1,d0x3,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.floor,ut,cm,hg,high.eq,d0x0,d0x1,d0x2,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,ut,lm,high.eq,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,ut,high.eq,d0x0,d0x1,d1x0,d2x0,d3x0,d4x1,d4x2,d4x3]
      ·rcases step53 i (0) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (139) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (418) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,ut,high.eq,high.w5,d0x0,d0x1,d1x0,d2x0,d3x0,d4x3,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,ut,ay,high.eq,d0x0,d0x1,d1x0,d2x0,d3x0,d4x3,d6x0,d7x0]
        ·rcases step53 p (1361) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,high.eq,high.w5,d0x1,d1x0,d2x0,d3x0,d4x3,d5x0,d7x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x1,d1x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (418) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,d5x0,d6x0,d9x0]
           ·rcases step53 p (1363) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,high.eq,high.w5,d2x0,d3x0,d5x0,d8x0,d9x0,d10x0]
            ·rcases step53 w (1490) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.floor,ut,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0,d8x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (419) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d3x0,d5x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.floor,ut,high.eq,high.w5,d0x0,d1x0,d3x0,d8x0,d10x0,d12x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d0x1,d1x0,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.pay.pos,ut,lm,high.eq,d0x0,d0x1,d0x3,d1x0,d3x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.pay.pos,ut,lm,high.eq,d0x0,d0x1,d0x3,d1x0,d3x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.pay.pos,ut,cm,lm,high.eq,d0x0,d0x1,d0x3,d1x0,d3x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases step53 k (683) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,lm,high.w5,d2x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 p (2) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d0x3,d2x0,d3x0,d4x0,d5x0]
       ·rcases step53 p (1) with d6x0|d6x0
        ·rcases step53 w (1368) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,ie,d0x3,d2x0,d5x0,d6x0,d7x0]
         ·rcases step53 a (7) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,high.w5,d0x3,d2x0,d3x0,d6x0,d7x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d8x0,d9x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d0x3,d6x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.eq,high.w5,d0x3,d0x4,d3x0,d6x0,d10x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d0x3,d4x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.eq,high.w5,d0x3,d0x4,d3x0,d4x0,d7x0]
      ·rcases step53 r (685) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (342) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,d0x1,d2x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,ut,ie,lm,high.eq,d0x0,d0x3,d3x0,d6x0,d7x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d0x1,d3x0,d5x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,ut,hg,ie,high.eq,d0x0,d0x1,d0x3,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,ut,ie,high.eq,high.w5,d0x0,d0x3,d3x0,d5x0,d7x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,ie,lm,high.eq,d0x0,d0x3,d1x0,d3x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,ie,lm,high.eq,d0x0,d0x3,d1x0,d3x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,cm,ie,lm,high.eq,d0x0,d0x3,d1x0,d3x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases step53 k (683) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,lm,high.w5,d2x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 p (2) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d0x3,d2x0,d3x0,d4x0,d5x0]
       ·rcases step53 p (1) with d6x0|d6x0
        ·rcases step53 w (1368) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,ie,d0x3,d2x0,d5x0,d6x0,d7x0]
         ·rcases step53 a (7) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,high.w5,d0x3,d2x0,d3x0,d6x0,d7x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d8x0,d9x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d0x3,d6x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.eq,high.w5,d0x3,d0x4,d3x0,d6x0,d10x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d0x3,d4x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.eq,high.w5,d0x3,d0x4,d3x0,d4x0,d7x0]
      ·rcases step53 r (685) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (342) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,d0x1,d2x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,ut,ie,lm,high.eq,d0x0,d0x3,d3x0,d6x0,d7x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d0x1,d3x0,d5x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,ut,hg,ie,high.eq,d0x0,d0x1,d0x3,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,ut,ie,high.eq,high.w5,d0x0,d0x3,d3x0,d5x0,d7x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,ie,lm,high.eq,d0x0,d0x3,d1x0,d3x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,ie,lm,high.eq,d0x0,d0x3,d1x0,d3x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,cm,ie,lm,high.eq,d0x0,d0x3,d1x0,d3x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
