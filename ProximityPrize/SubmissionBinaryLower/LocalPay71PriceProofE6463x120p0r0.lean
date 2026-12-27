import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section ProofsLocalPay71PriceProofE6463x120p0r0
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x120p0r0:EvenRules53 64 ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,ez,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,d1x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,d1x0,d1x2,d2x0]
    ·exfalso;linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.pay.floor,un,uv,av,rb,hg,ie,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,d0x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,hg,ie,d1x0,d2x0,d3x0,d3x3]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hw,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hw,d3x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
  ·rcases step53 r (42) with d1x0|d1x0
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d1x0]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d4x0]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exfalso;linarith only[d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.pay.floor,un,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d6x1]
       ·linarith only[h.q.hc,h.b0,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x1,d5x2,d5x3]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.pay.pole.1,un,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x1,d5x3]
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d5x1]
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d3x0]
    ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d2x0,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·rcases step53 k (37) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d4x0,d6x0]
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d5x0,d6x0]
       ·rcases step53 i (0) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.b0,h.pay.pos,h.pay.pole.1,un,hg,ie,d1x0,d3x0,d4x0,d5x0,d6x0]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,av,hg,ie,high.eq,d3x0,d5x0,d6x0]
        ·rcases step53 k (38) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,hg,ie,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,un,hg,d1x0,d3x0,d6x0,d7x0]
       ·rcases step53 k (38) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x0,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exfalso;linarith only[ay,d5x1,d6x0]
        ·rcases step53 r (52) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d3x0,d4x0,d5x1,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (26) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d3x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d3x0,d8x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,d3x0,d5x2]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exfalso;linarith only[d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.b0,h.pay.floor,un,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d5x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x3]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d4x0,d5x0]
       ·exfalso;linarith only[h.q.hi,high.eq,d0x0,d1x0,d2x0,d4x1,d4x2,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d5x2,d5x3]
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases step53 a (18) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (25) with d9x0|d9x0
           ·rcases step53 a (14) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (24) with d12x0|d12x0
              ·linarith only[h.q.hc,h.b0,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x0,d3x0,d4x1,d5x3,d6x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d5x3,d11x0,d12x0]
             ·rcases step53 r (50) with d12x0|d12x0
              ·exfalso;linarith only[ya,hg,high.eq,high.w5,d1x0,d4x1,d6x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x0,d5x3,d10x0,d12x0]
            ·linarith only[h.q.hc,h.b0,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x0,d3x0,d5x3,d6x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d5x3,d8x0,d9x0]
          ·rcases step53 w (93) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.pay.pole.1,un,ya,hg,high.eq,d1x0,d3x0,d5x3,d8x0,d9x0]
           ·exfalso;linarith only[high.eq,high.w5,d1x0,d2x0,d4x1,d6x0,d7x0,d9x0]
         ·rcases step53 p (52) with d8x0|d8x0
          ·exfalso;linarith only[h.pay.floor,high.eq,high.w5,d1x0,d2x0,d3x0,d4x1,d6x0,d7x0,d8x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hi,d1x0,d4x1,d9x0]
           ·linarith only[h.q.hc,h.b0,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,d1x0,d2x0,d3x0,d6x0,d7x0,d9x0]
        ·exfalso;linarith only[h.q.he.2,d1x0,d4x1,d6x0]
      ·linarith only[h.q.hc,h.q.he.1,h.b0,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.b0,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d2x0,d2x1]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d2x0,d2x1]
    ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,lm,high.eq,high.w2,d2x1]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases step53 w (76) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·exfalso;linarith only[hg,hw,high.eq,d1x1,d1x3,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,hg,ie,high.eq,d1x0,d1x1,d4x0,d5x0]
      ·exfalso;linarith only[high.eq,d1x1,d1x3,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d1x1,d2x0,d3x0]
    ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,high.eq,high.w2,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,high.eq,high.w2,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,high.eq,high.w2,d1x0,d1x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x120p0r0

section ProofsLocalPay71PriceProofE6463x233p0r15
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x233p0r15 {P:ℤ} (hp0:2048≤P):EvenRules53 P ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,yn,ay,ezr,erz,az,d0x0,d1x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,erz,kz,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,ay,erz,d0x0,d1x1,d2x0]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,az,d0x0,d2x0]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d2x0]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d2x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d1x1,d1x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hmin,ez,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (0) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,ut,yn,hmin,hg,d1x0,d2x0,d3x0]
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uk,yn,hmin,hg,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,hmin,hg,d2x0,d2x2,d2x5,d3x0,d4x0]
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,hmin,hg,ie,d0x0,d1x0,d2x0,d2x5,d4x0]
   ·rcases step53 i (0) with d2x0|d2x0
    ·rcases step53 k (0) with d3x0|d3x0
     ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,d1x0,d2x0,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,hmin,hg,d0x0,d1x0,d2x0,d4x0,d4x5]
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,uk,yn,hmin,hg,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d0x0,d2x0,d3x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ay,hmin,hg,ie,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·rcases splitMultiple53 hrp (by decide) (-206) with d2x0|d2x0
    ·rcases splitMultiple53 h.hd (by decide) (128) with d3x0|d3x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0,d3x0]
     ·rcases splitMultiple53 htri (by decide) (411) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d3x0,d4x0]
      ·rcases splitMultiple53 hgap (by decide) (207) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (129) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,high.eq,d1x0,d4x0,d5x0,d6x0]
        ·rcases splitMultiple53 hgre (by decide) (-414) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (312) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,un,ut,yn,hg,ie,la,high.eq,d1x0,d6x0,d8x0]
          ·rcases splitMultiple53 hgap (by decide) (209) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d8x0,d9x0]
           ·rcases splitMultiple53 h.hd (by decide) (130) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d1x0,d8x0,d9x0,d10x0]
            ·rcases splitMultiple53 hgap (by decide) (210) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d10x0,d11x0]
             ·rcases splitMultiple53 hkpe (by decide) (315) with d12x0|d12x0
              ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d11x0,d12x0]
              ·rcases splitMultiple53 hgap (by decide) (211) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d13x0]
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d6x0,d7x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,ay,hmin,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,hmin,high.eq,high.w2,d1x0,d2x0,d3x2,d3x3]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,hmin,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2,d4x3]
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,h.pay.floor,ut,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d6x0]
        ·exfalso;linarith only[h.q.he.2,d0x0,d3x1,d6x0]
       ·exfalso;linarith only[h.q.he.2,h.bi,d0x0,d3x1,d5x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,hmin,lm,la,high.eq,d0x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,hmin,hg,high.eq,d0x0,d0x1,d0x5,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exfalso;linarith only[d0x4,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0,d3x3]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·exfalso;linarith only[ie,high.w2,d0x0,d0x1,d3x1]
     ·exfalso;linarith only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ay,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x233p0r15

section ProofsLocalPay71PriceProofE6463x88y0r5
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x88y0r5:EvenRules53 256 ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.so,un,ut,ue,hg,hw,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d1x0,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d1x2,d1x3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,d0x0]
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
  ·rcases step53 r (205) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (102) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.b0,un,ut,cm,hg,la,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (101) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d4x0]
      ·linarith only[h.q.hv.1,h.b0,h.so,un,ut,cm,hg,ie,d0x0,d3x0,d4x0]
    ·exfalso;linarith only[h.q.he.1,d1x0,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (102) with d2x0|d2x0
    ·exfalso;linarith only[h.q.he.2,d1x0,d2x0]
    ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,cm,hg,d0x0,d1x0,d2x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 p (1665) with d6x0|d6x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exfalso;linarith only[d2x0,d7x0]
         ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0,d7x1]
        ·rcases step53 k (213) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,lm,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0]
       ·rcases splitGap53 h.q.hp (by decide) (86) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,ya,ie,lm,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·rcases step53 k (213) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0,d7x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exfalso;linarith only[d2x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases step53 p (1647) with d7x0|d7x0
         ·rcases step53 k (213) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d5x1,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d1x0,d3x0,d5x1,d6x0,d7x0,d8x0]
         ·rcases step53 k (213) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d1x0,d3x0,d4x0,d6x0,d8x0]
        ·rcases splitGap53 h.q.hp (by decide) (86) with d7x0|d7x0
         ·rcases step53 w (343) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ya,hg,high.eq,d0x0,d3x0,d4x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.bi,un,ie,high.w5,d0x0,d1x0,d3x0,d4x0,d7x0,d8x0]
         ·rcases step53 k (213) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,d0x0,d1x0,d3x0,d4x0,d8x0]
     ·exfalso;linarith only[d2x0,d3x4]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,d0x0,d1x0,d2x1,d2x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d1x0,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exfalso;linarith only[d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,d0x0,d1x0,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x1,d3x0,d4x1,d4x2]
      ·rcases step53 k (213) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x1,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x1,d3x0,d5x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (1666) with d5x0|d5x0
       ·rcases step53 k (213) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0]
        ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d2x3,d4x0,d5x0,d6x0]
       ·rcases step53 k (213) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d3x0,d4x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (86) with d5x0|d5x0
       ·rcases step53 w (343) with d6x0|d6x0
        ·exfalso;linarith only[ya,hg,high.eq,d2x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d3x0,d5x0,d6x0]
       ·rcases step53 k (213) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d3x0,d6x0]
     ·exfalso;linarith only[ie,high.w2,d2x1,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (1666) with d5x0|d5x0
       ·rcases step53 k (213) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0]
        ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d2x3,d4x0,d5x0,d6x0]
       ·rcases step53 k (213) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d3x0,d4x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (86) with d5x0|d5x0
       ·rcases step53 w (343) with d6x0|d6x0
        ·exfalso;linarith only[ya,hg,high.eq,d2x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d3x0,d5x0,d6x0]
       ·rcases step53 k (213) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d3x0,d6x0]
     ·exfalso;linarith only[ie,high.w2,d2x1,d3x0,d3x1]
   ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x88y0r5
