import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem freshE128_0_64 {P:ℤ} (hp0:128≤P):EvenRules53 P ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ezr,hz.hw,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ay,hmin,ez,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (0) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,hg,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,re,un,yn,hmin,hg,d1x0,d2x0,d3x0]
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uk,yn,hmin,hg,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hmin,hg,d2x0,d2x2,d3x0,d4x0]
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hmin,hg,ie,d0x0,d1x0,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.b0,h.so,d1x0,d2x0,d3x0]
     ·rcases step53 k (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,un,yn,hmin,hg,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ut,yn,hmin,hg,d0x0,d3x0,d4x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,hg,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,hg,d0x0,d1x0,d3x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,hg,ie,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,hg,la,high.eq,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 r (86) with d5x0|d5x0
       ·rcases splitMultiple53 hgap (by decide) (21) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,hmin,hg,ie,lm,d0x0,d1x0,d3x1,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0,d6x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.floor,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d6x0]
      ·rcases step53 T (39) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,un,ya,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,ya,lm,high.w5,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d6x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,hmin,high.eq,high.w2,d1x0,d2x0,d3x1,d3x2,d3x3]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,yn,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,hmin,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2,d4x3]
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases splitMultiple53 htri (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.2,hmin,lm,high.w5,d0x0,d1x0,d2x0,d4x3,d6x0,d7x0,d8x0]
          ·rcases splitMultiple53 hgap (by decide) (20) with d9x0|d9x0
           ·rcases step53 p (348) with d10x0|d10x0
            ·rcases step53 k (107) with d11x0|d11x0
             ·linarith only[hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x3,d6x0,d10x0,d11x0]
             ·rcases splitMultiple53 hkpe (by decide) (30) with d12x0|d12x0
              ·rcases splitMultiple53 h.hd (by decide) (8) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d4x3,d5x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.he.1,d1x0,d9x0,d12x0,d13x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d6x0,d12x0,d13x0]
               ·rcases splitMultiple53 hgap (by decide) (17) with d14x0|d14x0
                ·rcases step53 p (270) with d15x0|d15x0
                 ·rcases step53 a (17) with d16x0|d16x0
                  ·linarith only[hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d6x0,d14x0,d15x0,d16x0]
                  ·rcases splitMultiple53 htri (by decide) (14) with d17x0|d17x0
                   ·linarith only[h.q.he.2,high.eq,high.w5,d6x0,d16x0,d17x0]
                   ·rcases splitMultiple53 hgap (by decide) (16) with d18x0|d18x0
                    ·rcases step53 p (244) with d19x0|d19x0
                     ·rcases splitMultiple53 htri (by decide) (17) with d20x0|d20x0
                      ·linarith only[h.q.he.2,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d6x0,d19x0,d20x0]
                      ·rcases splitMultiple53 hgap (by decide) (15) with d21x0|d21x0
                       ·rcases step53 p (218) with d22x0|d22x0
                        ·rcases step53 k (109) with d23x0|d23x0
                         ·linarith only[hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x3,d6x0,d22x0,d23x0]
                         ·rcases splitMultiple53 hkpe (by decide) (35) with d24x0|d24x0
                          ·rcases splitMultiple53 h.hd (by decide) (8) with d25x0|d25x0
                           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d4x3,d5x0,d23x0,d24x0,d25x0]
                           ·linarith only[h.q.he.1,d1x0,d21x0,d24x0,d25x0]
                          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (15) with d25x0|d25x0
                           ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d6x0,d24x0,d25x0]
                           ·rcases splitMultiple53 hgap (by decide) (12) with d26x0|d26x0
                            ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,h.pay.floor,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0,d26x0]
                            ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d6x0,d25x0,d26x0]
                        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d21x0,d22x0]
                       ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d6x0,d20x0,d21x0]
                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d18x0,d19x0]
                    ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d6x0,d17x0,d18x0]
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d14x0,d15x0]
                ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d6x0,d13x0,d14x0]
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d6x0,d8x0,d9x0]
         ·rcases splitMultiple53 h.hd (by decide) (8) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d6x0,d8x0]
        ·linarith only[h.q.he.2,d0x0,d3x1,d6x0]
       ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d5x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hmin,la,high.eq,d2x0,d3x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,av,ay,cm,hmin,lm,high.eq,d0x0,d2x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,un,ay,cm,hmin,lm,high.eq,d0x0,d2x0,d3x0,d5x0]
      ·rcases splitMultiple53 htri (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hgap (by decide) (64) with d6x0|d6x0
        ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hmin,lm,d0x0,d2x0,d3x0,d5x0,d6x0]
        ·rcases splitMultiple53 h.hd (by decide) (8) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,d2x0,d6x0,d7x0]
         ·rcases splitMultiple53 hgap (by decide) (72) with d8x0|d8x0
          ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,d0x0,d2x0,d3x0,d5x0,d7x0,d8x0]
          ·rcases splitMultiple53 h.hd (by decide) (9) with d9x0|d9x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,d2x0,d8x0,d9x0]
           ·rcases splitMultiple53 hgap (by decide) (80) with d10x0|d10x0
            ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,d0x0,d2x0,d3x0,d5x0,d9x0,d10x0]
            ·rcases splitMultiple53 h.hd (by decide) (10) with d11x0|d11x0
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,d2x0,d10x0,d11x0]
             ·rcases splitMultiple53 hgap (by decide) (88) with d12x0|d12x0
              ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,d0x0,d2x0,d3x0,d5x0,d11x0,d12x0]
              ·rcases splitMultiple53 h.hd (by decide) (11) with d13x0|d13x0
               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,d2x0,d12x0,d13x0]
               ·linarith only[h.q.he.2,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,la,high.eq,d0x0,d2x0,d5x0,d13x0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,cm,hmin,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,hmin,high.eq,d0x0,d2x0,d3x0,d4x1,d4x2]
      ·rcases splitMultiple53 hb0 (by omega) (8) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith only[ay,d4x1,d6x0]
        ·rcases splitMultiple53 htri (by decide) (1) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·linarith only[h.q.he.2,lm,d4x1,d7x0,d8x0]
          ·linarith only[h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,cm,hmin,lm,high.eq,d0x0,d2x0,d4x1,d5x0,d6x0,d8x0]
         ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hmin,d2x0,d5x0,d6x0,d7x0]
       ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,cm,hmin,lm,high.eq,high.w5,d0x0,d2x0,d4x3,d5x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[d0x4,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,hmin,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0,d3x3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,hmin,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x1]
theorem freshE128_1_64 {P:ℤ} (hp0:128≤P):EvenRules53 P ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,yn,erz,kz,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ay,hmin,ez,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (2) with d0x0|d0x0
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,hg,high.eq,d0x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hkpe (by decide) (27) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x1,d3x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.floor,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x0,d5x0,d6x0]
        ·rcases step53 r (97) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x1,d3x0,d6x0,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (9) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x1,d3x0,d4x0,d8x0]
      ·rcases splitMultiple53 hgap (by decide) (20) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,hmin,ie,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d5x0]
       ·rcases splitMultiple53 hkpe (by decide) (28) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x1,d4x0,d5x0,d6x0]
        ·rcases splitMultiple53 h.hd (by decide) (8) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,lm,high.w5,d1x0,d2x1,d3x0,d4x0,d5x0,d6x0,d7x0]
         ·rcases step53 T (43) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x0,d7x0,d8x0]
          ·rcases splitMultiple53 h.hd (by decide) (9) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ya,ie,lm,high.w5,d0x0,d1x0,d3x0,d4x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x0,d9x0]
     ·linarith only[d2x0,d3x4]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitMultiple53 hrp (by decide) (-22) with d4x0|d4x0
      ·rcases splitMultiple53 hkpe (by decide) (27) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d1x0,d2x1,d2x3,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,yn,high.eq,d1x0,d2x1,d2x2,d2x3,d3x0,d4x0,d5x0,d6x0]
        ·rcases step53 p (454) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d0x0,d1x0,d2x1,d2x3,d3x0,d6x0,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (9) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d1x0,d2x1,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d1x0,d2x1,d2x3,d3x0,d8x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,hmin,high.eq,d0x0,d1x0,d2x1,d2x3,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,hmin,ie,high.eq,high.w2,d0x0,d1x0,d2x3,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,hmin,lm,high.eq,d0x0,d1x0,d2x1,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,hmin,high.eq,d0x0,d1x0,d2x1,d3x0,d4x1,d4x2,d4x3]
      ·rcases splitMultiple53 htri (by decide) (29) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·linarith only[h.q.hi,d2x1,d3x0,d6x0]
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d3x0,d4x3,d6x0,d7x0,d8x0]
          ·linarith only[h.q.he.2,d2x1,d3x0,d8x0]
         ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d7x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
        ·rcases splitMultiple53 hrp (by decide) (-12) with d7x0|d7x0
         ·linarith only[h.q.he.2,d1x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d7x0]
        ·rcases splitMultiple53 hkpe (by decide) (41) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith only[h.q.hi,d2x1,d3x0,d8x0]
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d3x0,d4x3,d6x0,d7x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.he.2,d2x1,d3x0,d10x0]
           ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d9x0]
         ·rcases splitMultiple53 htri (by decide) (33) with d8x0|d8x0
          ·rcases splitMultiple53 h.hd (by decide) (9) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d7x0,d8x0,d9x0]
           ·rcases step53 e (0) with d10x0|d10x0
            ·linarith only[h.q.hi,d2x1,d3x0,d10x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d11x0]
          ·rcases splitMultiple53 hrp (by decide) (-14) with d9x0|d9x0
           ·rcases splitMultiple53 hgre (by decide) (-35) with d10x0|d10x0
            ·rcases splitMultiple53 h.hd (by decide) (9) with d11x0|d11x0
             ·linarith only[high.eq,d1x0,d9x0,d10x0,d11x0]
             ·rcases step53 e (0) with d12x0|d12x0
              ·linarith only[h.q.hi,d2x1,d3x0,d12x0]
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ay,high.eq,high.w5,d0x0,d1x0,d3x0,d4x3,d11x0,d12x0,d13x0,d14x0]
                ·linarith only[h.q.he.2,d2x1,d3x0,d14x0]
               ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d13x0]
            ·rcases splitMultiple53 h.hd (by decide) (9) with d11x0|d11x0
             ·linarith only[h.q.he.2,d1x0,d8x0,d9x0,d11x0]
             ·rcases step53 e (0) with d12x0|d12x0
              ·linarith only[h.q.hi,d2x1,d3x0,d12x0]
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·linarith only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d3x0,d4x3,d10x0,d11x0,d12x0,d13x0,d14x0]
                ·linarith only[h.q.he.2,d2x1,d3x0,d14x0]
               ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d13x0]
           ·rcases splitMultiple53 hgre (by decide) (-34) with d10x0|d10x0
            ·rcases splitMultiple53 h.hd (by decide) (9) with d11x0|d11x0
             ·rcases step53 e (0) with d12x0|d12x0
              ·linarith only[h.q.hi,d2x1,d3x0,d12x0]
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d10x0,d11x0,d12x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d9x0,d11x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d7x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d11x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hmin,lm,high.eq,high.w2,d1x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hmin,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
