import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceE256gapx67 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz,d0x0]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,hmin,erz,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hmin,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (0) with d1x0|d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.oddLimit,un,ut,hmin,hg,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.oddLimit,re,un,ut,hmin,hg,d0x0,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,un,ut,hmin,hg,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,re,un,ut,hmin,hg,d0x0,d1x0,d3x0,d5x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hmin,hg,d0x0,d1x0,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·rcases step53 w (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.oddLimit,un,ut,hmin,hg,d0x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d1x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hmin,hg,d0x0,d1x0,d4x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hmin,hg,hw,d0x0,d1x0]
  ·rcases splitMultiple53 hb0 (by omega) (0) with d1x0|d1x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,uk,hmin,hg,d0x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hmin,hg,d0x0,d0x2,d2x0,d3x0,d4x0]
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hmin,hg,d0x0,d1x0,d2x0,d4x0]
    ·linarith only[ya,d0x1,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,hmin,hg,hw,d0x0,d0x1,d1x0]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ya,hmin,hg,la,high.eq,d1x0,d2x0]
    ·rcases splitMultiple53 hkpe (by decide) (39) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,ya,hmin,hg,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,ya,cm,hg,high.eq,d0x0,d1x0,d3x0,d4x0]
      ·rcases splitMultiple53 hgap (by decide) (27) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,ya,hg,high.eq,d0x0,d1x0,d4x0,d5x0]
       ·rcases splitMultiple53 hkpe (by decide) (42) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ya,hg,la,high.eq,d1x0,d5x0,d6x0]
        ·rcases splitMultiple53 h.hd (by decide) (17) with d7x0|d7x0
         ·linarith only[h.q.he.2,d1x0,d5x0,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hg,la,high.eq,d1x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,hg,high.eq,d1x0,d7x0,d8x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,un,ya,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ya,hmin,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1]
     ·rcases splitMultiple53 hgap (by decide) (42) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases splitMultiple53 hkpe (by decide) (54) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,hmin,ie,lm,high.eq,d0x0,d1x0,d2x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d5x0,d7x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,hmin,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d5x0,d6x0]
       ·rcases splitMultiple53 htri (by decide) (3) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,high.eq,high.w5,d5x0,d6x0]
        ·rcases splitMultiple53 hkpe (by decide) (55) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases splitMultiple53 hgre (by decide) (-5) with d9x0|d9x0
           ·rcases step53 k (213) with d10x0|d10x0
            ·linarith only[h.q.hv.1,hmin,ie,high.eq,high.w5,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0,d10x0]
           ·linarith only[h.q.hv.1,ya,ie,high.eq,high.w5,d5x0,d8x0,d9x0]
          ·linarith only[hmin,high.eq,d1x0,d2x0,d6x0,d7x0,d8x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d8x0|d8x0
          ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.he.1,ay,hg,high.eq,d3x1,d4x0,d8x0,d9x0]
          ·rcases splitMultiple53 hrp (by decide) (-41) with d9x0|d9x0
           ·rcases splitMultiple53 h.hd (by decide) (16) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,high.eq,high.w5,d2x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d10x0]
           ·rcases step53 w (347) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,hmin,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,hmin,hg,high.eq,d0x0,d1x0,d3x2,d9x0,d10x0,d11x0]
            ·rcases splitMultiple53 h.hd (by decide) (16) with d11x0|d11x0
             ·rcases splitMultiple53 hgap (by decide) (39) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,hmin,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d12x0]
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,high.w5,d2x0,d10x0,d11x0,d12x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
      ·rcases splitMultiple53 hkpe (by decide) (55) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x1,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0]
     ·rcases splitMultiple53 hgap (by decide) (42) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases splitMultiple53 hkpe (by decide) (54) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,hmin,ie,lm,high.eq,d0x0,d1x0,d2x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d5x0,d7x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,hmin,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d5x0,d6x0]
       ·rcases splitMultiple53 htri (by decide) (3) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,high.eq,high.w5,d5x0,d6x0]
        ·rcases splitMultiple53 hkpe (by decide) (55) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases splitMultiple53 hgre (by decide) (-5) with d9x0|d9x0
           ·rcases step53 k (213) with d10x0|d10x0
            ·linarith only[h.q.hv.1,hmin,ie,high.eq,high.w5,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0,d10x0]
           ·linarith only[h.q.hv.1,ya,ie,high.eq,high.w5,d5x0,d8x0,d9x0]
          ·linarith only[hmin,high.eq,d1x0,d2x0,d6x0,d7x0,d8x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d8x0|d8x0
          ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.he.1,ay,hg,high.eq,d3x1,d4x0,d8x0,d9x0]
          ·rcases splitMultiple53 hrp (by decide) (-41) with d9x0|d9x0
           ·rcases splitMultiple53 h.hd (by decide) (16) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,high.eq,high.w5,d2x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d10x0]
           ·rcases step53 w (347) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,hmin,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,hmin,hg,high.eq,d0x0,d1x0,d3x2,d9x0,d10x0,d11x0]
            ·rcases splitMultiple53 h.hd (by decide) (16) with d11x0|d11x0
             ·rcases splitMultiple53 hgap (by decide) (39) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,hmin,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d12x0]
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,high.w5,d2x0,d10x0,d11x0,d12x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
      ·rcases splitMultiple53 hkpe (by decide) (55) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x1,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,ya,hmin,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,hmin,la,high.eq,d2x0,d3x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ya,cm,hmin,lm,high.eq,d0x0,d2x0,d3x0,d4x0]
      ·rcases splitMultiple53 htri (by decide) (0) with d5x0|d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[h.q.he.2,h.bi,h.so,un,ya,cm,hmin,lm,la,high.eq,d0x0,d2x0,d5x0,d6x0]
        ·rcases step53 b (0) with d7x0|d7x0
         ·linarith only[h.q.hi,h.pay.pole.1,un,ya,cm,hmin,lm,la,high.eq,d0x0,d2x0,d5x0,d6x2,d7x0]
         ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,un,ya,cm,hmin,la,high.eq,d0x0,d2x0,d3x0,d6x1,d7x0]
        ·rcases step53 b (0) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,un,ya,cm,hmin,lm,la,high.eq,d0x0,d2x0,d5x0,d7x0]
         ·linarith only[h.q.he.2,h.bi,d0x0,d6x1,d7x0]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d6x1]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d6x1]
       ·linarith only[h.q.he.1,h.q.hi,h.bi,un,ut,ya,cm,hmin,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,hmin,lm,high.eq,d0x0,d2x0,d4x1,d4x2]
      ·rcases splitMultiple53 hb0 (by omega) (8) with d5x0|d5x0
       ·rcases splitMultiple53 htri (by decide) (1) with d6x0|d6x0
        ·rcases step53 b (0) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.so,h.pay.pole.1,un,ya,cm,hmin,lm,d0x0,d2x0,d4x1,d5x0,d6x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,cm,hmin,high.eq,d2x0,d4x1,d5x0,d7x0]
        ·rcases splitMultiple53 hgap (by decide) (127) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,hmin,high.eq,d0x0,d2x0,d5x0,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·linarith only[h.q.he.2,high.eq,d2x0,d6x0,d7x0,d8x0]
          ·rcases splitMultiple53 hgap (by decide) (135) with d9x0|d9x0
           ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d8x0,d9x0]
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·linarith only[h.q.he.2,high.eq,d2x0,d6x0,d9x0,d10x0]
            ·rcases splitMultiple53 hgap (by decide) (143) with d11x0|d11x0
             ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d10x0,d11x0]
             ·rcases splitMultiple53 h.hd (by decide) (18) with d12x0|d12x0
              ·linarith only[h.q.he.2,high.eq,d2x0,d6x0,d11x0,d12x0]
              ·rcases splitMultiple53 hgap (by decide) (151) with d13x0|d13x0
               ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d12x0,d13x0]
               ·rcases splitMultiple53 h.hd (by decide) (19) with d14x0|d14x0
                ·linarith only[h.q.he.2,high.eq,d2x0,d6x0,d13x0,d14x0]
                ·rcases splitMultiple53 hgap (by decide) (159) with d15x0|d15x0
                 ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d14x0,d15x0]
                 ·rcases splitMultiple53 h.hd (by decide) (20) with d16x0|d16x0
                  ·linarith only[h.q.he.2,high.eq,d2x0,d6x0,d15x0,d16x0]
                  ·rcases splitMultiple53 hgap (by decide) (167) with d17x0|d17x0
                   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d16x0,d17x0]
                   ·rcases splitMultiple53 h.hd (by decide) (21) with d18x0|d18x0
                    ·linarith only[h.q.he.2,high.eq,d2x0,d6x0,d17x0,d18x0]
                    ·rcases splitMultiple53 hkpe (by decide) (177) with d19x0|d19x0
                     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d6x0,d18x0,d19x0]
                     ·rcases splitMultiple53 h.hd (by decide) (22) with d20x0|d20x0
                      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,d0x0,d2x0,d2x1,d5x0,d19x0,d20x0]
                      ·rcases splitMultiple53 hkpe (by decide) (185) with d21x0|d21x0
                       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d6x0,d20x0,d21x0]
                       ·rcases splitMultiple53 h.hd (by decide) (23) with d22x0|d22x0
                        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,d0x0,d2x0,d2x1,d5x0,d21x0,d22x0]
                        ·rcases splitMultiple53 hkpe (by decide) (193) with d23x0|d23x0
                         ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d6x0,d22x0,d23x0]
                         ·rcases splitMultiple53 h.hd (by decide) (24) with d24x0|d24x0
                          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,d0x0,d2x0,d2x1,d5x0,d23x0,d24x0]
                          ·rcases splitMultiple53 hkpe (by decide) (201) with d25x0|d25x0
                           ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d6x0,d24x0,d25x0]
                           ·rcases splitMultiple53 h.hd (by decide) (25) with d26x0|d26x0
                            ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,d0x0,d2x0,d2x1,d5x0,d25x0,d26x0]
                            ·rcases splitMultiple53 hkpe (by decide) (209) with d27x0|d27x0
                             ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d6x0,d26x0,d27x0]
                             ·rcases splitMultiple53 h.hd (by decide) (26) with d28x0|d28x0
                              ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,d0x0,d2x0,d2x1,d5x0,d27x0,d28x0]
                              ·rcases splitMultiple53 hkpe (by decide) (217) with d29x0|d29x0
                               ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d6x0,d28x0,d29x0]
                               ·rcases splitMultiple53 h.hd (by decide) (27) with d30x0|d30x0
                                ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,d0x0,d2x0,d2x1,d5x0,d29x0,d30x0]
                                ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x0,d5x0,d6x0,d30x0]
       ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,un,ya,cm,hmin,ie,lm,high.eq,high.w5,d0x0,d2x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,ya,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hgap (by decide) (25) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,hmin,hg,ie,high.eq,d0x0,d0x1,d2x0]
    ·rcases splitMultiple53 hkpe (by decide) (40) with d3x0|d3x0
     ·linarith only[h.q.he.2,hg,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0]
     ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
      ·linarith only[h.q.he.2,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,high.eq,d0x0,d0x1,d1x0,d4x0,d5x0]
       ·linarith only[ya,d0x1,d5x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ya,hmin,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,hmin,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,hmin,high.eq,d0x0,d0x1,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ya,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
