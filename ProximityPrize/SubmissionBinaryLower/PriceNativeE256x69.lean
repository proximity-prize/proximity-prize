import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE256new69:EvenRules53 256 ⟨14254922,11127084,-10703293,5034487,3735666,-1243889,-5002021,0,1243889,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.b0,h.bi,h.so,un,ut,ezr,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,re,un,ut,uv,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,cm,hg,la,high.eq,d0x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d3x4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w2,d0x0,d1x0,d2x1,d2x2]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,d1x1]

theorem fixed69x2500:EvenRules53 256 ⟨1600002000,2000,-1599999000,491971068,800220847,1600000000,-779460432,17373419,266738949,1600002000,29564160,7651637,6000,0,0,0,0⟩:=by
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
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,av,ay,ezr,d0x0,d1x0,d2x0]
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,un,yn,d0x0,d2x0,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hs,h.bi,h.pay.pos,un,yn,ezr,d0x0,d2x0,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
       linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d4x4]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,yn,d0x0,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,erz,d0x0,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,d0x0,d1x1,d3x0,d3x1,d3x5,vr]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,d0x0,d1x1,d1x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,d0x0,d1x1,d1x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,d0x0,d1x1,d1x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,d0x0,d1x1,d1x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,d0x0,d1x1,d1x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ay,erz,az,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (85) with d0x0|d0x0
  ·rcases step53 r (170) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d6x0]
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d6x0,d7x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d0x0,d4x2]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d5x0]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,un,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d7x1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d6x3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d4x0,d5x0,d6x1,d6x3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d0x0,d1x0,d2x0,d3x0,d6x1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d0x0,d1x0,d2x0,d3x0,d6x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d4x0,d4x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,high.eq,d0x0,d3x1,d3x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d0x0,d3x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d2x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,hg,ie,high.eq,d2x0]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 k (213) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases splitGap53 h.modT (by decide) (86) with d7x0|d7x0
         ·rcases step53 p (314) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,un,ay,lm,high.eq,d1x0,d4x1,d5x0,d6x0,d7x0,d8x0]
          ·rcases step53 T (343) with d9x0|d9x0
           ·rcases step53 p (318) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,un,ay,lm,high.eq,d1x0,d4x1,d5x0,d6x0,d9x0,d10x0]
            ·rcases splitGap53 h.modT (by decide) (85) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,lm,high.eq,d1x0,d4x1,d5x0,d6x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,d9x0,d11x0]
           ·rcases step53 w (342) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,d0x0,d1x0,d4x1,d6x0,d7x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d5x0,d10x0]
         ·rcases step53 p (309) with d8x0|d8x0
          ·rcases step53 r (172) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,ie,lm,high.eq,d0x0,d1x0,d6x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,d1x0,d2x0,d4x1,d5x0,d8x0,d9x0]
          ·rcases step53 w (342) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,d0x0,d1x0,d6x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d5x0,d9x0]
       ·rcases splitGap53 h.q.hp (by decide) (86) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (86) with d7x0|d7x0
         ·rcases step53 r (172) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,d0x0,d5x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,un,high.eq,high.w2,high.w5,d1x0,d2x0,d4x1,d5x0,d6x0,d7x0,d8x0]
         ·rcases step53 r (172) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,d0x0,d5x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,ay,high.eq,high.w5,d1x0,d2x0,d4x1,d6x0,d8x0]
        ·rcases step53 p (303) with d7x0|d7x0
         ·rcases step53 a (6) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,d1x0,d2x0,d4x1,d6x0,d7x0,d8x0]
          ·rcases step53 T (339) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,d1x0,d2x0,d4x1,d7x0,d8x0,d9x0]
           ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
            ·rcases step53 k (213) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d1x0,d4x1,d7x0,d9x0,d11x0]
            ·rcases step53 k (213) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ay,ie,high.eq,high.w5,d1x0,d2x0,d4x1,d7x0,d10x0,d11x0]
         ·rcases step53 k (213) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d8x0]
          ·rcases splitGap53 h.modT (by decide) (85) with d9x0|d9x0
           ·rcases step53 w (344) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,d1x0,d4x1,d6x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (87) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d4x1,d8x0,d9x0,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,d1x0,d2x0,d4x1,d9x0,d11x0,d12x0]
              ·rcases step53 T (339) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,d1x0,d2x0,d4x1,d8x0,d12x0,d13x0]
               ·rcases h.uCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4⟩
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,d1x0,d8x0,d11x0,d12x0,d13x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,uv,ie,high.eq,high.w5,d1x0,d4x1,d7x0,d8x0,d11x0,d12x0,d14x0]
           ·rcases step53 w (344) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,d1x0,d6x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (87) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d4x1,d7x0,d8x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d7x0,d8x0,d9x0,d11x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,d0x0,d1x0,d3x1,d3x2,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d5x2,d5x3]
       ·rcases splitGap53 h.q.hp (by decide) (104) with d6x0|d6x0
        ·rcases step53 k (220) with d7x0|d7x0
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 a (61) with d9x0|d9x0
           ·rcases step53 r (204) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (101) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with d13x0|d13x0
               ·rcases step53 k (219) with d14x0|d14x0
                ·rcases splitGap53 h.q.hp (by decide) (99) with d15x0|d15x0
                 ·rcases step53 a (50) with d16x0|d16x0
                  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with d17x0|d17x0
                   ·rcases splitGap53 h.q.hp (by decide) (98) with d18x0|d18x0
                    ·rcases step53 k (218) with d19x0|d19x0
                     ·rcases step53 a (43) with d20x0|d20x0
                      ·rcases step53 r (194) with d21x0|d21x0
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (20) with d22x0|d22x0
                        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d3x1,d4x0,d5x3,d8x0,d22x0]
                        ·rcases step53 p (521) with d23x0|d23x0
                         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,high.eq,high.w5,d1x0,d2x0,d3x1,d4x0,d5x3,d8x0,d21x0,d22x0,d23x0]
                         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,high.w5,d1x0,d2x0,d3x1,d4x0,d5x3,d8x0,d22x0,d23x0]
                       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d1x0,d2x0,d19x0,d20x0,d21x0]
                      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d3x1,d4x0,d5x3,d8x0,d19x0,d20x0]
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x1,d4x0,d5x3,d8x0,d18x0,d19x0]
                    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,d1x0,d2x0,d3x1,d4x0,d14x0,d17x0,d18x0]
                   ·rcases step53 r (198) with d18x0|d18x0
                    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,d3x1,d4x0,d17x0,d18x0]
                    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d1x0,d2x0,d14x0,d16x0,d18x0]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d3x1,d4x0,d5x3,d8x0,d15x0,d16x0]
                 ·rcases step53 p (418) with d16x0|d16x0
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d3x1,d4x0,d5x3,d8x0,d14x0,d16x0]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d3x1,d4x0,d8x0,d14x0,d15x0,d16x0]
                ·rcases step53 e (0) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x1,d4x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d4x0,d5x3,d8x0,d13x0,d14x0,d15x0]
               ·rcases step53 k (219) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,high.eq,high.w5,d1x0,d2x0,d3x1,d4x0,d13x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ya,hg,high.eq,high.w5,d3x1,d4x0,d5x3,d8x0,d12x0,d13x0,d14x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,d1x0,d2x0,d3x1,d4x0,d7x0,d11x0,d12x0]
             ·rcases step53 p (391) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (101) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,d3x1,d4x0,d11x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x1,d4x0,d10x0,d13x0]
              ·rcases splitGap53 h.q.hp (by decide) (101) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,d3x1,d4x0,d11x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x1,d4x0,d10x0,d13x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d1x0,d2x0,d7x0,d9x0,d10x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (30) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d9x0,d10x0]
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x1,d4x0,d11x0]
             ·rcases step53 i (0) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,high.w5,d1x0,d2x0,d7x0,d9x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d3x1,d4x0,d12x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,d3x1,d4x0,d8x0]
         ·rcases step53 a (68) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (33) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (103) with d10x0|d10x0
            ·rcases step53 r (206) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (31) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (102) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x1,d4x0,d5x3,d7x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x1,d4x0,d11x0,d13x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,hg,high.eq,high.w5,d3x1,d4x0,d5x3,d7x0,d11x0,d12x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (32) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,d1x0,d3x1,d4x0,d5x3,d7x0,d10x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,d3x1,d4x0,d10x0,d12x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x0,d3x1,d4x0,d5x3,d9x0,d10x0]
           ·rcases step53 r (208) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,d3x1,d4x0,d9x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,high.eq,d1x0,d2x0,d3x1,d4x0,d5x3,d6x0,d8x0,d9x0,d10x0]
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·rcases step53 p (324) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,high.w5,d1x0,d4x0,d5x3,d6x0,d7x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ay,hg,high.eq,high.w5,d4x0,d6x0,d7x0,d8x0,d9x0,d10x0,d11x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d3x1,d4x0,d10x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,d3x1,d4x0,d9x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (35) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x0,d3x1,d4x0,d5x3,d6x0,d7x0]
         ·rcases step53 p (314) with d8x0|d8x0
          ·rcases step53 w (373) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,d2x0,d3x1,d4x0,d5x3,d6x0,d8x0,d9x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (105) with d11x0|d11x0
             ·rcases step53 i (0) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d1x0,d9x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d3x1,d4x0,d12x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (37) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.pay.floor,ay,high.eq,d1x0,d2x0,d3x1,d4x0,d8x0,d11x0,d12x0]
              ·rcases step53 k (221) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d1x0,d2x0,d3x1,d4x0,d11x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ya,high.eq,high.w5,d1x0,d3x1,d4x0,d8x0,d10x0,d12x0,d13x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,d3x1,d4x0,d10x0]
          ·rcases step53 w (373) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ya,hg,high.eq,d2x0,d3x1,d4x0,d5x3,d7x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (105) with d10x0|d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,high.w5,d1x0,d2x0,d3x1,d4x0,d7x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,d3x1,d4x0,d11x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (37) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,d1x0,d2x0,d3x1,d4x0,d10x0,d11x0]
             ·rcases step53 k (221) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d1x0,d2x0,d3x1,d4x0,d10x0,d12x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x1,d4x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,high.w5,d1x0,d3x1,d4x0,d8x0,d10x0,d11x0,d12x0,d13x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,high.w2,d0x0,d1x0,d3x2,d4x0,d4x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,ie,lm,high.eq,high.w2,d1x1]

theorem fixed69x2531:EvenRules53 256 ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ez,erz,az,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ya,cm,hg,high.eq,d0x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 k (213) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x1,d4x0,d5x0]
       ·rcases splitGap53 h.modT (by decide) (86) with d6x0|d6x0
        ·rcases step53 p (314) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,un,ay,lm,high.eq,d1x0,d3x1,d4x0,d5x0,d6x0,d7x0]
         ·rcases step53 T (343) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,lm,high.eq,d1x0,d3x1,d4x0,d5x0,d8x0]
          ·rcases step53 r (172) with d9x0|d9x0
           ·rcases step53 w (342) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,lm,high.eq,d1x0,d3x1,d5x0,d6x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ie,lm,high.eq,d1x0,d3x1,d5x0,d6x0,d9x0,d10x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d4x0,d6x0,d9x0]
        ·rcases step53 p (309) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,d1x0,d4x0,d5x0,d6x0,d7x0]
         ·rcases step53 r (172) with d8x0|d8x0
          ·rcases step53 w (342) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ie,lm,high.eq,d1x0,d5x0,d6x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ie,lm,high.eq,d1x0,d3x1,d5x0,d7x0,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d4x0,d8x0]
      ·rcases splitGap53 h.q.hp (by decide) (86) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ya,hg,ie,high.eq,high.w5,d0x0,d3x1,d4x0,d5x0]
       ·rcases step53 p (303) with d6x0|d6x0
        ·rcases step53 a (6) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d3x1,d5x0,d6x0,d7x0]
         ·rcases step53 T (339) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,d0x0,d1x0,d3x1,d6x0,d7x0,d8x0]
          ·rcases step53 k (213) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d0x0,d1x0,d6x0,d8x0,d9x0]
        ·rcases step53 k (213) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d7x0]
         ·rcases splitGap53 h.modT (by decide) (85) with d8x0|d8x0
          ·rcases step53 p (304) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.pay.floor,un,ay,high.eq,high.w5,d1x0,d3x1,d7x0,d8x0,d9x0,d10x0]
            ·rcases step53 T (339) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,un,ie,high.eq,high.w5,d0x0,d1x0,d3x1,d7x0,d9x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ya,ie,high.eq,high.w5,d1x0,d6x0,d7x0,d10x0,d11x0]
           ·rcases step53 r (175) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (87) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,d1x0,d3x1,d7x0,d8x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,d10x0,d11x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,d1x0,d3x1,d7x0,d9x0,d10x0]
          ·rcases step53 w (344) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ie,high.eq,d1x0,d5x0,d7x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d1x0,d7x0,d8x0,d9x0]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,un,hg,ie,high.eq,high.w2,d0x0,d2x3,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,d0x0,d1x0,d2x1,d2x3,d3x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,d0x0,d1x0,d2x1,d2x3,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x1,d3x0,d4x1,d4x2,d4x3]
      ·rcases splitGap53 h.q.hp (by decide) (104) with d5x0|d5x0
       ·rcases step53 a (68) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (33) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (103) with d8x0|d8x0
          ·rcases step53 k (220) with d9x0|d9x0
           ·rcases step53 a (61) with d10x0|d10x0
            ·rcases step53 r (204) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (101) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with d14x0|d14x0
                ·rcases step53 k (219) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (99) with d16x0|d16x0
                  ·rcases step53 a (50) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with d18x0|d18x0
                    ·rcases splitGap53 h.q.hp (by decide) (98) with d19x0|d19x0
                     ·rcases step53 k (218) with d20x0|d20x0
                      ·rcases step53 a (43) with d21x0|d21x0
                       ·rcases step53 r (194) with d22x0|d22x0
                        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d22x0]
                        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d0x0,d1x0,d20x0,d21x0,d22x0]
                       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d20x0,d21x0]
                      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d19x0,d20x0]
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d15x0,d18x0,d19x0]
                    ·rcases step53 r (198) with d19x0|d19x0
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d18x0,d19x0]
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d0x0,d1x0,d15x0,d17x0,d19x0]
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d16x0,d17x0]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d15x0,d16x0]
                 ·rcases step53 e (0) with d16x0|d16x0
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d2x1,d3x0,d16x0]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d3x0,d4x3,d14x0,d15x0,d16x0]
                ·rcases step53 k (219) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d14x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,hg,high.eq,high.w5,d2x1,d3x0,d4x3,d13x0,d14x0,d15x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d9x0,d12x0,d13x0]
              ·rcases step53 p (391) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (101) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d12x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d2x1,d3x0,d11x0,d14x0]
               ·rcases splitGap53 h.q.hp (by decide) (101) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d12x0,d14x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d2x1,d3x0,d11x0,d14x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d0x0,d1x0,d9x0,d10x0,d11x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (30) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d10x0,d11x0]
             ·rcases step53 e (0) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d2x1,d3x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d9x0,d12x0]
           ·rcases step53 r (206) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d9x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w5,d1x0,d3x0,d4x3,d8x0,d9x0,d10x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x3,d7x0,d8x0]
         ·rcases step53 r (208) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d4x3,d5x0,d6x0,d8x0]
        ·rcases step53 k (220) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d6x0,d7x0]
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,un,hg,high.eq,high.w5,d3x0,d4x3,d5x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d2x1,d3x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,d2x1,d3x0,d8x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (35) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x3,d5x0,d6x0]
        ·rcases step53 p (314) with d7x0|d7x0
         ·rcases step53 w (373) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,d0x0,d2x1,d3x0,d4x3,d5x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (105) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (37) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.pay.floor,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d7x0,d9x0,d10x0]
            ·rcases step53 k (221) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d0x0,d1x0,d2x1,d3x0,d9x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d7x0,d11x0]
         ·rcases step53 w (373) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x1,d3x0,d4x3,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (105) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x1,d3x0,d7x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (37) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d9x0,d10x0]
            ·rcases step53 k (221) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d0x0,d1x0,d2x1,d3x0,d9x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,d1x0,d2x1,d3x0,d10x0,d11x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,lm,high.eq,high.w2,d1x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
