import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stE256range0x64 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩:=by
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
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,yn,ez,ezr,d0x0,d1x0]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,ut,yn,ez,d0x0,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.so,h.pay.pole.1,ut,yn,erz,d2x0,d3x0,d5x0]
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,ay,d0x0,d1x1,d2x0,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ay,ez,erz,d0x0,d1x1,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,d0x0,d1x1,d3x0,d3x1,d3x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ay,ez,d0x0,d1x1,d1x2]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,ay,hmin,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,yn,hmin,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (1) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,yn,hmin,hg,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.so,un,ut,uk,yn,hmin,hg,ie,d0x0,d2x0,d4x0]
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hi,h.so,re,un,ut,yn,hmin,hg,d0x0,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.bi,re,un,ut,yn,hmin,hg,d1x0,d2x0,d3x0,d4x0,d5x0]
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,uk,yn,hmin,hg,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hmin,hg,d2x0,d2x2,d2x5,d3x0,d4x0]
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,ie,d0x0,d2x0,d2x5,d4x0]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,yn,hmin,hg,ie,d0x0,d2x0]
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
  ·rcases h.mains60 high.toHigh53 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases splitMultiple53 hb0 (by omega) (2) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,yn,hmin,hg,ie,la,high.eq,d1x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,yn,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hv.2,h.bi,h.so,yn,hmin,ie,lm,la,high.eq,d0x0,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hv.2,h.bi,h.so,yn,cm,hmin,ie,lm,la,high.eq,d0x0,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hv.2,h.bi,h.so,yn,cm,hmin,ie,lm,la,high.eq,d0x0,d1x0,d2x0,d4x1]
    ·rcases splitMultiple53 hb0 (by omega) (2) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,um,ay,hmin,hg,high.eq,d1x0,d2x2,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,um,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x2,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,hmin,lm,high.eq,d0x0,d1x0,d2x2,d4x0,d4x1]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,cm,hmin,lm,high.eq,d0x0,d1x0,d2x2,d4x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,cm,hmin,lm,high.eq,d0x0,d1x0,d2x2,d4x1]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,hmin,hg,ie,la,high.eq,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hgap (by decide) (43) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,hmin,high.eq,d0x0,d1x1,d1x2,d2x0,d3x0,d4x0]
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.ha,high.eq,d1x1,d2x0,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.ha,high.eq,d1x1,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,high.eq,high.w2,d0x0,d1x1,d2x0,d3x0,d6x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,hmin,la,high.eq,d0x0,d1x1,d3x0,d3x1]
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,cm,hmin,ie,la,high.eq,d3x0,d4x0]
      ·rcases splitMultiple53 hgap (by decide) (128) with d5x0|d5x0
       ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·linarith only[high.eq,d3x0,d5x0,d6x0,d7x0]
         ·rcases splitMultiple53 hgap (by decide) (136) with d8x0|d8x0
          ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d7x0,d8x0]
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·linarith only[high.eq,d3x0,d6x0,d8x0,d9x0]
           ·rcases splitMultiple53 hgap (by decide) (144) with d10x0|d10x0
            ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d9x0,d10x0]
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·linarith only[high.eq,d3x0,d6x0,d10x0,d11x0]
             ·rcases splitMultiple53 hgap (by decide) (152) with d12x0|d12x0
              ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d11x0,d12x0]
              ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
               ·linarith only[high.eq,d3x0,d6x0,d12x0,d13x0]
               ·rcases splitMultiple53 hgap (by decide) (160) with d14x0|d14x0
                ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d13x0,d14x0]
                ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                 ·linarith only[high.eq,d3x0,d6x0,d14x0,d15x0]
                 ·rcases splitMultiple53 hgap (by decide) (168) with d16x0|d16x0
                  ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d15x0,d16x0]
                  ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                   ·linarith only[high.eq,d3x0,d6x0,d16x0,d17x0]
                   ·rcases splitMultiple53 hgap (by decide) (176) with d18x0|d18x0
                    ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d17x0,d18x0]
                    ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                     ·linarith only[high.eq,d3x0,d6x0,d18x0,d19x0]
                     ·rcases splitMultiple53 hgap (by decide) (184) with d20x0|d20x0
                      ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d19x0,d20x0]
                      ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                       ·linarith only[high.eq,d3x0,d6x0,d20x0,d21x0]
                       ·rcases splitMultiple53 hkpe (by decide) (192) with d22x0|d22x0
                        ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,yn,cm,ie,la,high.eq,d1x1,d3x0,d21x0,d22x0]
                        ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                         ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x1,d1x2,d3x0,d3x1,d4x0,d22x0,d23x0]
                         ·rcases splitMultiple53 hgap (by decide) (200) with d24x0|d24x0
                          ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d23x0,d24x0]
                          ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                           ·linarith only[high.eq,d3x0,d6x0,d24x0,d25x0]
                           ·rcases splitMultiple53 hgap (by decide) (208) with d26x0|d26x0
                            ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d25x0,d26x0]
                            ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                             ·linarith only[high.eq,d3x0,d6x0,d26x0,d27x0]
                             ·rcases splitMultiple53 hkpe (by decide) (216) with d28x0|d28x0
                              ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,yn,cm,ie,la,high.eq,d1x1,d3x0,d27x0,d28x0]
                              ·rcases splitMultiple53 h.hd (by decide) (27) with d29x0|d29x0
                               ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x1,d1x2,d3x0,d3x1,d4x0,d28x0,d29x0]
                               ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d6x0,d29x0]
        ·rcases splitMultiple53 hb0 (by omega) (8) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.pole.1,ut,yn,cm,la,high.eq,d3x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,ut,yn,cm,lm,high.eq,d0x0,d1x2,d3x0,d5x0,d7x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,cm,hmin,la,high.eq,d0x0,d1x1,d3x1]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,hmin,hg,high.eq,d1x2,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,ay,hmin,lm,high.eq,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,yn,hmin,lm,la,high.eq,d0x0,d1x1,d3x0,d3x1]
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,high.eq,d1x2,d3x0,d4x0]
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[h.q.hi,h.pay.pole.1,ut,yn,ay,cm,hmin,lm,high.eq,d0x0,d1x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.bi,d0x0,d1x1,d5x0]
     ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,yn,cm,hmin,lm,la,high.eq,d0x0,d1x1,d3x1]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,ay,hmin,hg,ie,hw,high.eq,d1x1,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x1,d4x0]
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x0,d2x0,d3x0,d5x0,d6x0]
        ·rcases splitMultiple53 hgap (by decide) (45) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d3x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.w5,d0x0,d2x0,d3x0,d6x0,d8x0]
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·linarith only[h.q.he.1,high.eq,d2x0,d3x0,d4x0,d7x0,d8x0]
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·linarith only[h.q.he.2,high.eq,d3x0,d4x0,d7x0,d9x0]
           ·rcases step53 k (239) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d9x0,d10x0]
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d3x0,d4x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d11x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d1x1,d3x0,d3x1]
     ·rcases splitMultiple53 hb0 (by omega) (8) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,ie,high.eq,d1x1,d3x0,d4x0]
      ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,cm,hmin,ie,lm,high.eq,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,ie,lm,high.eq,d1x1,d3x1]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,ay,hmin,hg,ie,hw,high.eq,d1x1,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x1,d4x0]
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x0,d2x0,d3x0,d5x0,d6x0]
        ·rcases splitMultiple53 hgap (by decide) (45) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d3x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.w5,d0x0,d2x0,d3x0,d6x0,d8x0]
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·linarith only[h.q.he.1,high.eq,d2x0,d3x0,d4x0,d7x0,d8x0]
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·linarith only[h.q.he.2,high.eq,d3x0,d4x0,d7x0,d9x0]
           ·rcases step53 k (239) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d9x0,d10x0]
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d3x0,d4x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d11x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d1x1,d3x0,d3x1]
     ·rcases splitMultiple53 hb0 (by omega) (8) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,ie,high.eq,d1x1,d3x0,d4x0]
      ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,cm,hmin,ie,lm,high.eq,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,ie,lm,high.eq,d1x1,d3x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,high.eq,d0x0,d0x1,d0x5,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,ay,hmin,high.eq,high.w2,d0x0,d0x5,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,ay,cm,hmin,high.eq,high.w2,d0x0,d0x5,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
theorem stE256high0x64 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,un,ut,yn,erz,kz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (-1) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by omega) (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,un,ut,uv,yn,hmin,hg,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,uv,ue,yn,hmin,hg,ie,d1x0,d2x0]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,un,ut,ue,yn,hmin,hg,d0x0,d2x0]
    ·rcases splitMultiple53 hwke (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d1x0,d2x3,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,ie,d0x0,d2x0,d2x5,d3x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hmin,hg,hw,d0x0]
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
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,yn,ya,hmin,hg,la,high.eq,d0x0,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,av,yn,ay,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,yn,hmin,lm,high.eq,high.w2,d0x0,d1x0,d2x0,d3x1]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ay,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x1]
     ·rcases splitMultiple53 htri (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0]
      ·rcases step53 w (342) with d5x0|d5x0
       ·linarith only[h.q.he.1,hmin,hg,high.eq,d3x1,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases splitMultiple53 hkpe (by decide) (57) with d7x0|d7x0
         ·linarith only[h.q.he.1,high.eq,d1x0,d2x0,d4x0,d6x0,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0]
          ·rcases splitMultiple53 hrp (by decide) (-48) with d9x0|d9x0
           ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
            ·linarith only[h.q.he.1,high.eq,d1x0,d2x0,d4x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d10x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d9x0]
     ·rcases splitMultiple53 htri (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0]
      ·rcases step53 w (342) with d5x0|d5x0
       ·linarith only[h.q.he.1,hmin,hg,high.eq,d3x1,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases splitMultiple53 hkpe (by decide) (57) with d7x0|d7x0
         ·linarith only[h.q.he.1,high.eq,d1x0,d2x0,d4x0,d6x0,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0]
          ·rcases splitMultiple53 hrp (by decide) (-48) with d9x0|d9x0
           ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
            ·linarith only[h.q.he.1,high.eq,d1x0,d2x0,d4x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d10x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d9x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,yn,hmin,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,yn,cm,hmin,lm,la,high.eq,high.w2,d0x0,d2x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,yn,ya,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hgap (by decide) (25) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,ie,high.eq,d0x0,d0x1,d0x5,d2x0]
    ·rcases splitMultiple53 hkpe (by decide) (40) with d3x0|d3x0
     ·linarith only[h.q.he.2,hg,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hg,high.eq,d0x0,d0x1,d0x5,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ay,hmin,high.eq,high.w2,d0x0,d0x5,d2x0,d2x1]
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,hmin,high.eq,d0x0,d0x1,d0x5,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
theorem stE256volume0x64 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨229649499,104813669,-117211302,55314315,41815163,-44449935,-55445416,9083151,13774512,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,h.so,un,ut,yn,erz,kz,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,ay,hmin,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,hmin,kwz,d0x0]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,d0x0,d2x0,d2x2,d2x5]
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,un,ut,yn,hmin,hg,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,re,un,ut,yn,hmin,hg,d0x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hmin,hg,d0x0,d1x0,d2x0]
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
   ·rcases splitMultiple53 htri (by decide) (51) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,yn,hmin,hg,la,high.eq,d1x0,d2x0]
    ·rcases splitMultiple53 hkpe (by decide) (39) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,ay,hg,high.eq,d1x0,d2x0,d3x0]
     ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ay,cm,hg,high.eq,d1x0,d3x0,d4x0]
      ·rcases splitMultiple53 hgap (by decide) (27) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ay,hg,high.eq,d1x0,d4x0,d5x0]
       ·rcases splitMultiple53 hkpe (by decide) (42) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,yn,hg,la,high.eq,d1x0,d5x0,d6x0]
        ·rcases splitMultiple53 h.hd (by decide) (17) with d7x0|d7x0
         ·linarith only[h.q.he.2,d1x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,hg,la,high.eq,d1x0,d7x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,av,yn,ay,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,yn,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2]
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 w (341) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pole.1,ut,yn,hmin,hg,high.eq,d0x0,d1x0,d5x0,d6x0]
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·linarith only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x1,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0,d7x0]
       ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d5x0]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,yn,hmin,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,hmin,high.eq,d0x0,d1x0,d2x0,d3x1,d5x1,d5x2]
       ·rcases splitMultiple53 hkpe (by decide) (54) with d6x0|d6x0
        ·linarith only[h.q.hi,hmin,lm,high.w5,d0x0,d1x0,d2x0,d3x1,d5x1,d6x0]
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
          ·linarith only[ay,d5x1,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0]
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d3x1,d4x0]
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d6x0]
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d3x1,d4x0]
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d6x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hmin,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,hmin,la,high.eq,d2x0,d3x0]
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.he.2,h.bi,h.so,av,yn,cm,hmin,lm,la,high.eq,d0x0,d2x0,d4x0,d5x0]
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,h.so,h.pay.pole.1,ut,yn,cm,hmin,la,high.eq,d0x0,d2x0,d5x1,d6x0,d7x0]
         ·linarith only[h.q.hi,h.q.ha,h.pay.pole.1,ut,yn,cm,hmin,high.eq,d0x0,d2x0,d3x0,d5x2,d6x0,d7x0]
        ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,ut,yn,cm,hmin,la,high.eq,d0x0,d2x0,d3x0,d5x1,d6x0]
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases splitMultiple53 hkpe (by decide) (128) with d7x0|d7x0
         ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,hmin,lm,la,d2x0,d3x0,d5x1,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d7x0,d8x0]
          ·rcases splitMultiple53 hkpe (by decide) (136) with d9x0|d9x0
           ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d8x0,d9x0]
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d9x0,d10x0]
            ·rcases splitMultiple53 hkpe (by decide) (144) with d11x0|d11x0
             ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d10x0,d11x0]
             ·rcases splitMultiple53 h.hd (by decide) (18) with d12x0|d12x0
              ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d11x0,d12x0]
              ·rcases splitMultiple53 hkpe (by decide) (152) with d13x0|d13x0
               ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d12x0,d13x0]
               ·rcases splitMultiple53 h.hd (by decide) (19) with d14x0|d14x0
                ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d13x0,d14x0]
                ·rcases splitMultiple53 hkpe (by decide) (160) with d15x0|d15x0
                 ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d14x0,d15x0]
                 ·rcases splitMultiple53 h.hd (by decide) (20) with d16x0|d16x0
                  ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d15x0,d16x0]
                  ·rcases splitMultiple53 hkpe (by decide) (168) with d17x0|d17x0
                   ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d16x0,d17x0]
                   ·rcases splitMultiple53 h.hd (by decide) (21) with d18x0|d18x0
                    ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d17x0,d18x0]
                    ·rcases splitMultiple53 hkpe (by decide) (176) with d19x0|d19x0
                     ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d18x0,d19x0]
                     ·rcases splitMultiple53 h.hd (by decide) (22) with d20x0|d20x0
                      ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d19x0,d20x0]
                      ·rcases splitMultiple53 hkpe (by decide) (184) with d21x0|d21x0
                       ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d20x0,d21x0]
                       ·rcases splitMultiple53 h.hd (by decide) (23) with d22x0|d22x0
                        ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d21x0,d22x0]
                        ·rcases splitMultiple53 hkpe (by decide) (192) with d23x0|d23x0
                         ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d22x0,d23x0]
                         ·rcases splitMultiple53 h.hd (by decide) (24) with d24x0|d24x0
                          ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d23x0,d24x0]
                          ·rcases splitMultiple53 hkpe (by decide) (200) with d25x0|d25x0
                           ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d24x0,d25x0]
                           ·rcases splitMultiple53 h.hd (by decide) (25) with d26x0|d26x0
                            ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d25x0,d26x0]
                            ·rcases splitMultiple53 hkpe (by decide) (208) with d27x0|d27x0
                             ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d26x0,d27x0]
                             ·rcases splitMultiple53 h.hd (by decide) (26) with d28x0|d28x0
                              ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d27x0,d28x0]
                              ·rcases splitMultiple53 hkpe (by decide) (216) with d29x0|d29x0
                               ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d28x0,d29x0]
                               ·rcases splitMultiple53 h.hd (by decide) (27) with d30x0|d30x0
                                ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d29x0,d30x0]
                                ·rcases splitMultiple53 hkpe (by decide) (224) with d31x0|d31x0
                                 ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,lm,la,d2x0,d3x0,d5x1,d30x0,d31x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (28) with d32x0|d32x0
                                  ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d6x0,d31x0,d32x0]
                                  ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,cm,lm,la,high.eq,d0x0,d2x0,d4x0,d6x0,d32x0]
        ·linarith only[h.q.he.2,h.bi,d0x0,d5x1,d6x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d4x0,d5x1]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d4x0,d5x1]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,av,ay,cm,hmin,lm,high.eq,d0x0,d2x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hi,h.bi,un,ut,yn,cm,hmin,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,high.eq,d2x0,d5x1,d5x2]
       ·rcases splitMultiple53 hb0 (by omega) (8) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith only[ay,d5x1,d7x0]
         ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,cm,hmin,high.eq,d2x0,d5x1,d6x0,d7x0]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ay,cm,hmin,lm,high.eq,d0x0,d2x0,d5x1,d6x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,high.eq,d0x0,d0x1,d0x5,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ay,hmin,high.eq,high.w2,d0x0,d0x5,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ay,cm,hmin,high.eq,high.w2,d0x0,d0x5,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
