import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70E32u553cv:EvenRules53 32 ⟨150000450,11728999,29228822,18326214,10995958,-17592923,-16859933,0,4398293,35185996,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,re,un,ez,d0x0,d1x0]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,un,ez,d0x0,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·rcases step53 r (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,re,un,d0x0,d2x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d3x0,d4x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.oddLimit,un,d0x0,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,erz,d0x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,d0x0,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,d0x0,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,d0x0,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,d0x0,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,d0x0,d2x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,erz,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,ez,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,h.so,re,un,ut,hg,ie,hw]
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
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.so,un,ut,cm,hg,ie,la,hw,high.eq,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,high.eq,d1x0,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (12) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.so,un,ut,cm,hg,ie,d0x0,d1x0,d2x0]
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,un,cm,hg,ie,d0x0,d1x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.so,un,ut,ie,la,hw,high.eq,d0x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d4x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (13) with d5x0|d5x0
       ·rcases step53 w (39) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,high.eq,d3x1,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,d0x0,d2x0,d6x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,d0x0,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d3x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,un,ut,ie,lm,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x1,d2x2,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x1,d2x2,d3x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d4x0]
      ·rcases step53 k (26) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x1,d2x2,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d4x0,d5x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d4x0]
      ·rcases step53 k (26) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x1,d2x2,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d4x0,d5x0]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x1,d3x1,d3x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,d0x0,d1x0,d3x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,d0x0,d1x0,d2x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d1x0,d3x1,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d5x0]
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (12) with d7x0|d7x0
         ·rcases step53 w (45) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,hg,d5x0,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d6x0,d7x0,d8x0]
         ·rcases step53 k (27) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d8x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,d0x0,d1x0,d2x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d1x0,d3x1,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d5x0]
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (12) with d7x0|d7x0
         ·rcases step53 w (45) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,hg,d5x0,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d6x0,d7x0,d8x0]
         ·rcases step53 k (27) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d8x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,un,ut,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,un,ut,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,un,ut,cm,ie,lm,high.eq,high.w2,d1x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
