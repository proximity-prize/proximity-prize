import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planE256spread0x66 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,un,yn,ay,ez,erz,az,d0x0,d1x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hs,h.b0,h.bi,h.so,h.pay.pole.1,un,yn,ezr,d0x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d2x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pole.1,un,av,yn,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d5x0]
       ·linarith only[d0x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,erz,d0x0,d3x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pole.1,un,av,yn,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d5x0]
       ·linarith only[d0x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,erz,d0x0,d3x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pole.1,un,av,yn,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d5x0]
       ·linarith only[d0x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,erz,d0x0,d3x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pole.1,un,av,yn,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d5x0]
       ·linarith only[d0x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,erz,d0x0,d3x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pole.1,un,av,yn,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d5x0]
       ·linarith only[d0x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,erz,d0x0,d3x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ay,hmin,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hmin,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (-1) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by omega) (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,uv,yn,hmin,hg,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,uv,ue,yn,hmin,hg,ie,d1x0,d2x0]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,re,un,ut,yn,hmin,hg,d0x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,yn,hmin,hg,d0x0,d1x0,d2x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,yn,hmin,hg,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·rcases splitMultiple53 htri (by decide) (51) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,un,ut,yn,hmin,hg,la,high.eq,d1x0,d2x0,d3x0]
     ·rcases splitMultiple53 hkpe (by decide) (38) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hmin,hg,ie,high.eq,d2x0,d3x0,d4x0]
      ·rcases splitMultiple53 h.hd (by decide) (16) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.bi,h.so,un,ut,yn,cm,hg,high.eq,d0x0,d1x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0,d5x0]
    ·rcases splitMultiple53 hkpe (by decide) (39) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.so,un,ut,yn,hg,la,d0x0,d1x0,d2x0,d3x0]
     ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,ay,cm,hg,high.eq,d0x0,d1x0,d3x0,d4x0]
      ·rcases splitMultiple53 hgap (by decide) (27) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,un,ut,yn,hg,high.eq,d0x0,d1x0,d4x0,d5x0]
       ·rcases splitMultiple53 hkpe (by decide) (42) with d6x0|d6x0
        ·rcases splitMultiple53 h.hd (by decide) (17) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,un,ut,yn,cm,hg,high.eq,d1x0,d5x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,d5x0,d6x0,d7x0]
        ·rcases splitMultiple53 h.hd (by decide) (17) with d7x0|d7x0
         ·linarith only[h.q.he.2,d1x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,yn,hg,la,high.eq,d1x0,d7x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,hmin,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 htri (by decide) (2) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases step53 w (342) with d7x0|d7x0
         ·linarith only[h.q.he.1,h.q.hv.1,hmin,hg,ie,lm,d3x1,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases splitMultiple53 hkpe (by decide) (57) with d9x0|d9x0
           ·linarith only[h.q.he.1,h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d8x0,d9x0]
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d2x0,d5x0,d6x0,d9x0,d10x0]
            ·rcases splitMultiple53 hrp (by decide) (-48) with d11x0|d11x0
             ·rcases splitMultiple53 hkpe (by decide) (61) with d12x0|d12x0
              ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d6x0,d11x0,d12x0]
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d3x1,d6x0,d11x0,d13x0]
               ·rcases step53 p (1988) with d14x0|d14x0
                ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x3,d5x0,d6x0,d13x0,d14x0]
                ·rcases step53 k (253) with d15x0|d15x0
                 ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d13x0,d15x0]
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d5x0,d6x0,d15x0,d16x0]
                  ·rcases splitMultiple53 hrp (by decide) (-53) with d17x0|d17x0
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d3x1,d6x0,d17x0,d18x0]
                    ·rcases splitMultiple53 hrp (by decide) (-56) with d19x0|d19x0
                     ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                      ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d6x0,d19x0,d20x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d3x1,d6x0,d19x0,d21x0]
                       ·rcases step53 k (293) with d22x0|d22x0
                        ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d21x0,d22x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d5x0,d6x0,d22x0,d23x0]
                         ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                          ·linarith only[h.q.he.1,h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d23x0,d24x0]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d2x0,d5x0,d6x0,d24x0,d25x0]
                           ·rcases splitMultiple53 hrp (by decide) (-64) with d26x0|d26x0
                            ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                             ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d6x0,d26x0,d27x0]
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                              ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d3x1,d6x0,d26x0,d28x0]
                              ·rcases step53 p (2628) with d29x0|d29x0
                               ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x3,d5x0,d6x0,d28x0,d29x0]
                               ·rcases step53 k (333) with d30x0|d30x0
                                ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d28x0,d30x0]
                                ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d5x0,d6x0,d30x0,d31x0]
                                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0,d31x0]
                            ·linarith only[h.q.he.1,hg,d5x0,d25x0,d26x0]
                     ·linarith only[h.q.he.1,hg,d5x0,d18x0,d19x0]
                   ·linarith only[h.q.he.1,hg,d5x0,d16x0,d17x0]
             ·linarith only[h.q.he.1,hg,d5x0,d10x0,d11x0]
        ·rcases splitMultiple53 hkpe (by decide) (54) with d7x0|d7x0
         ·linarith only[h.q.hv.1,hmin,ie,lm,high.eq,d1x0,d2x0,d3x1,d6x0,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d3x2,d4x0,d7x0,d8x0]
          ·rcases step53 w (364) with d9x0|d9x0
           ·rcases splitMultiple53 hgap (by decide) (45) with d10x0|d10x0
            ·linarith only[ay,hg,high.eq,d3x1,d4x0,d6x0,d8x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d3x1,d9x0,d10x0]
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ay,ie,high.eq,high.w5,d2x0,d4x0,d9x0,d10x0]
            ·rcases splitMultiple53 htri (by decide) (1) with d11x0|d11x0
             ·rcases step53 k (239) with d12x0|d12x0
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d10x0,d12x0]
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d3x2,d6x0,d11x0,d12x0,d13x0]
               ·rcases splitMultiple53 hrp (by decide) (-51) with d14x0|d14x0
                ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x1,d14x0,d15x0]
                 ·rcases splitMultiple53 hgap (by decide) (53) with d16x0|d16x0
                  ·linarith only[hg,high.eq,d6x0,d11x0,d15x0,d16x0]
                  ·rcases splitMultiple53 hkpe (by decide) (68) with d17x0|d17x0
                   ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d3x1,d16x0,d17x0]
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x1,d16x0,d18x0]
                    ·rcases step53 p (2187) with d19x0|d19x0
                     ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d3x3,d11x0,d18x0,d19x0]
                     ·rcases step53 k (279) with d20x0|d20x0
                      ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d18x0,d20x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d3x2,d6x0,d11x0,d20x0,d21x0]
                       ·rcases splitMultiple53 hkpe (by decide) (74) with d22x0|d22x0
                        ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d6x0,d21x0,d22x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d11x0,d22x0,d23x0]
                         ·rcases splitMultiple53 hgap (by decide) (61) with d24x0|d24x0
                          ·linarith only[hg,high.eq,d6x0,d11x0,d23x0,d24x0]
                          ·rcases splitMultiple53 hkpe (by decide) (78) with d25x0|d25x0
                           ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d3x1,d24x0,d25x0]
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x1,d24x0,d26x0]
                            ·rcases step53 p (2507) with d27x0|d27x0
                             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d3x3,d11x0,d26x0,d27x0]
                             ·rcases step53 w (513) with d28x0|d28x0
                              ·linarith only[h.q.hv.1,hg,ie,lm,d3x1,d6x0,d26x0,d28x0]
                              ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                               ·linarith only[h.q.hv.1,h.q.hv.2,lm,high.eq,d2x0,d11x0,d28x0,d29x0]
                               ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d6x0,d11x0,d29x0]
                ·linarith only[hg,d6x0,d11x0,d13x0,d14x0]
             ·linarith only[ay,high.eq,d3x1,d4x0,d6x0,d11x0]
       ·linarith only[h.q.he.1,ay,high.eq,d3x1,d4x0,d5x0]
      ·rcases splitMultiple53 hgap (by decide) (41) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,hmin,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ya,ie,lm,high.w5,d2x0,d4x0,d5x0,d6x0,d7x0]
         ·rcases splitMultiple53 hgap (by decide) (42) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.w5,d2x0,d4x0,d6x0,d8x0]
        ·rcases splitMultiple53 hrp (by decide) (-45) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d7x0,d8x0]
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d2x0,d4x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d9x0]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d7x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 htri (by decide) (2) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases step53 w (342) with d7x0|d7x0
         ·linarith only[h.q.he.1,h.q.hv.1,hmin,hg,ie,lm,d3x1,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases splitMultiple53 hkpe (by decide) (57) with d9x0|d9x0
           ·linarith only[h.q.he.1,h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d8x0,d9x0]
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d2x0,d5x0,d6x0,d9x0,d10x0]
            ·rcases splitMultiple53 hrp (by decide) (-48) with d11x0|d11x0
             ·rcases splitMultiple53 hkpe (by decide) (61) with d12x0|d12x0
              ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d6x0,d11x0,d12x0]
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d3x1,d6x0,d11x0,d13x0]
               ·rcases step53 p (1988) with d14x0|d14x0
                ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x3,d5x0,d6x0,d13x0,d14x0]
                ·rcases step53 k (253) with d15x0|d15x0
                 ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d13x0,d15x0]
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d5x0,d6x0,d15x0,d16x0]
                  ·rcases splitMultiple53 hrp (by decide) (-53) with d17x0|d17x0
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d3x1,d6x0,d17x0,d18x0]
                    ·rcases splitMultiple53 hrp (by decide) (-56) with d19x0|d19x0
                     ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                      ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d6x0,d19x0,d20x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d3x1,d6x0,d19x0,d21x0]
                       ·rcases step53 k (293) with d22x0|d22x0
                        ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d21x0,d22x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d5x0,d6x0,d22x0,d23x0]
                         ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                          ·linarith only[h.q.he.1,h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d23x0,d24x0]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d2x0,d5x0,d6x0,d24x0,d25x0]
                           ·rcases splitMultiple53 hrp (by decide) (-64) with d26x0|d26x0
                            ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                             ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d6x0,d26x0,d27x0]
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                              ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d3x1,d6x0,d26x0,d28x0]
                              ·rcases step53 p (2628) with d29x0|d29x0
                               ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x3,d5x0,d6x0,d28x0,d29x0]
                               ·rcases step53 k (333) with d30x0|d30x0
                                ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d28x0,d30x0]
                                ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d5x0,d6x0,d30x0,d31x0]
                                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0,d31x0]
                            ·linarith only[h.q.he.1,hg,d5x0,d25x0,d26x0]
                     ·linarith only[h.q.he.1,hg,d5x0,d18x0,d19x0]
                   ·linarith only[h.q.he.1,hg,d5x0,d16x0,d17x0]
             ·linarith only[h.q.he.1,hg,d5x0,d10x0,d11x0]
        ·rcases splitMultiple53 hkpe (by decide) (54) with d7x0|d7x0
         ·linarith only[h.q.hv.1,hmin,ie,lm,high.eq,d1x0,d2x0,d3x1,d6x0,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d3x2,d4x0,d7x0,d8x0]
          ·rcases step53 w (364) with d9x0|d9x0
           ·rcases splitMultiple53 hgap (by decide) (45) with d10x0|d10x0
            ·linarith only[ay,hg,high.eq,d3x1,d4x0,d6x0,d8x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d3x1,d9x0,d10x0]
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ay,ie,high.eq,high.w5,d2x0,d4x0,d9x0,d10x0]
            ·rcases splitMultiple53 htri (by decide) (1) with d11x0|d11x0
             ·rcases step53 k (239) with d12x0|d12x0
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d10x0,d12x0]
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d3x2,d6x0,d11x0,d12x0,d13x0]
               ·rcases splitMultiple53 hrp (by decide) (-51) with d14x0|d14x0
                ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x1,d14x0,d15x0]
                 ·rcases splitMultiple53 hgap (by decide) (53) with d16x0|d16x0
                  ·linarith only[hg,high.eq,d6x0,d11x0,d15x0,d16x0]
                  ·rcases splitMultiple53 hkpe (by decide) (68) with d17x0|d17x0
                   ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d3x1,d16x0,d17x0]
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x1,d16x0,d18x0]
                    ·rcases step53 p (2187) with d19x0|d19x0
                     ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d3x3,d11x0,d18x0,d19x0]
                     ·rcases step53 k (279) with d20x0|d20x0
                      ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d18x0,d20x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d3x2,d6x0,d11x0,d20x0,d21x0]
                       ·rcases splitMultiple53 hkpe (by decide) (74) with d22x0|d22x0
                        ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d3x1,d6x0,d21x0,d22x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d11x0,d22x0,d23x0]
                         ·rcases splitMultiple53 hgap (by decide) (61) with d24x0|d24x0
                          ·linarith only[hg,high.eq,d6x0,d11x0,d23x0,d24x0]
                          ·rcases splitMultiple53 hkpe (by decide) (78) with d25x0|d25x0
                           ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d3x1,d24x0,d25x0]
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x1,d24x0,d26x0]
                            ·rcases step53 p (2507) with d27x0|d27x0
                             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d2x0,d3x3,d11x0,d26x0,d27x0]
                             ·rcases step53 w (513) with d28x0|d28x0
                              ·linarith only[h.q.hv.1,hg,ie,lm,d3x1,d6x0,d26x0,d28x0]
                              ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                               ·linarith only[h.q.hv.1,h.q.hv.2,lm,high.eq,d2x0,d11x0,d28x0,d29x0]
                               ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d6x0,d11x0,d29x0]
                ·linarith only[hg,d6x0,d11x0,d13x0,d14x0]
             ·linarith only[ay,high.eq,d3x1,d4x0,d6x0,d11x0]
       ·linarith only[h.q.he.1,ay,high.eq,d3x1,d4x0,d5x0]
      ·rcases splitMultiple53 hgap (by decide) (41) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,hmin,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ya,ie,lm,high.w5,d2x0,d4x0,d5x0,d6x0,d7x0]
         ·rcases splitMultiple53 hgap (by decide) (42) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.w5,d2x0,d4x0,d6x0,d8x0]
        ·rcases splitMultiple53 hrp (by decide) (-45) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d7x0,d8x0]
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d2x0,d4x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d9x0]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d7x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,yn,hmin,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,un,yn,cm,hmin,lm,la,high.eq,d0x0,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,yn,cm,hmin,high.eq,high.w2,d2x0,d3x1,d4x0]
      ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,yn,cm,hmin,la,high.eq,d0x0,d2x0,d3x2,d4x0]
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,cm,hmin,high.eq,d2x0,d3x2,d4x0]
      ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pole.1,un,ay,cm,hmin,lm,high.eq,d0x0,d2x0,d3x1,d4x0]
     ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ay,cm,hmin,ie,lm,high.eq,d0x0,d2x0,d3x1]
     ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ay,cm,hmin,ie,lm,high.eq,d0x0,d2x0,d3x1]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,yn,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hgap (by decide) (25) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,hmin,hg,ie,high.eq,d0x0,d0x1,d2x0]
    ·rcases splitMultiple53 hkpe (by decide) (40) with d3x0|d3x0
     ·linarith only[h.q.he.2,hg,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0]
     ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
      ·linarith only[h.q.he.2,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,hg,high.eq,d0x0,d0x1,d1x0,d4x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,hmin,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,ay,hmin,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,ay,cm,hmin,high.eq,high.w2,d0x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x1]
theorem planE256spread1x66 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hs,h.b0,h.bi,h.so,h.pay.pole.1,un,yn,erz,kz,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ay,hmin,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,yn,hmin,kz,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (0) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,un,ut,yn,hmin,hg,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,re,un,ut,yn,hmin,hg,d1x0,d2x0,d3x0]
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,uk,yn,hmin,hg,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hmin,hg,d2x0,d2x2,d3x0,d4x0]
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,hmin,hg,ie,d0x0,d1x0,d2x0,d4x0]
   ·rcases step53 i (0) with d2x0|d2x0
    ·rcases step53 k (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.b0,h.so,d1x0,d2x0,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hmin,hg,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pole.1,un,yn,hmin,hg,d0x0,d1x0,d2x0,d4x0]
    ·rcases step53 k (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.so,un,ut,uk,yn,hmin,hg,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,re,ie,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,yn,hmin,hg,d0x0,d2x0,d3x0]
  ·linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,un,ut,uv,yn,hmin,hg,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·rcases splitMultiple53 hkpe (by decide) (38) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,hmin,hg,ie,high.eq,d2x0]
    ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,yn,cm,hg,la,high.eq,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,hg,la,high.eq,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,un,ay,hmin,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,hmin,lm,high.eq,high.w2,d1x0,d2x0,d3x1,d3x2]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hmin,lm,high.eq,d0x0,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,hmin,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases splitMultiple53 hgap (by decide) (42) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases splitMultiple53 hkpe (by decide) (55) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·linarith only[h.q.he.2,lm,high.w5,d0x0,d2x0,d3x1,d4x1,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d8x0]
       ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d5x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d5x0]
      ·rcases splitMultiple53 hgap (by decide) (42) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0]
       ·rcases splitMultiple53 hkpe (by decide) (55) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,ie,lm,high.w5,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.w5,d2x0,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d7x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d5x0]
      ·rcases splitMultiple53 hgap (by decide) (42) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0]
       ·rcases splitMultiple53 hkpe (by decide) (55) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,ie,lm,high.w5,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.w5,d2x0,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d7x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,yn,hmin,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,cm,hmin,la,high.eq,d2x0,d3x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ay,cm,hmin,lm,high.eq,d0x0,d2x0,d3x0,d4x0]
      ·rcases splitMultiple53 htri (by decide) (0) with d5x0|d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[h.q.he.2,h.so,un,yn,cm,hmin,lm,la,high.eq,d0x0,d2x0,d3x0,d5x0,d6x0]
        ·linarith only[h.pay.pole.1,un,yn,cm,hmin,lm,la,high.eq,high.w2,d0x0,d2x0,d3x0,d6x1,d6x2]
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (128) with d8x0|d8x0
          ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,hmin,lm,la,d2x0,d3x0,d6x1,d8x0]
          ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
           ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d2x0,d2x1,d5x0,d7x0,d8x0,d9x0]
           ·rcases splitMultiple53 hkpe (by decide) (136) with d10x0|d10x0
            ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d6x1,d9x0,d10x0]
            ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
             ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d2x0,d2x1,d5x0,d7x0,d10x0,d11x0]
             ·rcases splitMultiple53 hkpe (by decide) (144) with d12x0|d12x0
              ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d6x1,d11x0,d12x0]
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d2x0,d2x1,d5x0,d7x0,d12x0,d13x0]
               ·rcases splitMultiple53 hkpe (by decide) (152) with d14x0|d14x0
                ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d6x1,d13x0,d14x0]
                ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                 ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d2x0,d2x1,d5x0,d7x0,d14x0,d15x0]
                 ·rcases splitMultiple53 hkpe (by decide) (160) with d16x0|d16x0
                  ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d6x1,d15x0,d16x0]
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d17x0|d17x0
                   ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d2x0,d2x1,d5x0,d7x0,d16x0,d17x0]
                   ·linarith only[h.q.he.2,h.b0,h.pay.pole.1,un,yn,cm,lm,la,high.eq,d0x0,d2x0,d5x0,d7x0,d17x0]
         ·linarith only[h.q.he.2,d0x0,d6x1,d7x0]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d6x1]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d6x1]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,un,ut,yn,cm,hmin,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
      ·linarith only[h.bi,h.so,h.pay.pole.1,un,ay,cm,hmin,ie,high.eq,d0x0,d2x0,d3x0,d4x1,d4x2]
      ·rcases splitMultiple53 hb0 (by omega) (8) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith only[ay,d4x1,d6x0]
        ·rcases splitMultiple53 htri (by decide) (1) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·linarith only[h.q.he.2,lm,d4x1,d7x0,d8x0]
          ·linarith only[h.q.he.2,h.so,h.pay.pole.1,un,cm,hmin,lm,high.eq,d0x0,d2x0,d3x0,d4x1,d6x0,d8x0]
         ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,cm,hmin,d2x0,d5x0,d6x0,d7x0]
       ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,cm,hmin,lm,high.eq,high.w5,d0x0,d2x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,yn,hmin,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hmin,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ay,hmin,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ay,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,yn,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
