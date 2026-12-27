import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false
section ProofsBranchE32Cert0x66
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem peakE32den0x66:EvenRules53 32 ⟨242476704,121227999,-119017821,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,erz,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.so,un,ut,yn,hg,hw]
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
    ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,cm,hg,ie,la,hw,high.eq,d2x0]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,un,ut,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ay,cm,hg,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,un,ut,yn,hg,la,high.eq,d0x0,d5x0]
       ·exfalso;linarith only[high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,ie,la,hw,high.eq,d0x0,d3x0,d3x1]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[ay,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,high.eq,d0x0,d2x1,d3x0,d5x0]
       ·linarith only[h.b0,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d2x1,d3x0,d4x0,d5x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,high.eq,d0x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,cm,hg,d0x0,d4x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d5x1,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.ha,hg,lm,d2x0,d5x1,d6x0]
        ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x0,d5x1,d5x2,d6x0]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,yn,high.eq,high.w2,d0x0,d1x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d0x0,d1x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
      ·exfalso;linarith only[d3x0,d4x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exfalso;linarith only[d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d6x0]
      ·exfalso;linarith only[d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d2x0,d3x3,d6x0,d7x0,d8x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hi,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exfalso;linarith only[ay,d6x0,d7x0]
         ·rcases step53 r (23) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d6x0,d8x0]
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
       ·exfalso;linarith only[d3x1,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exfalso;linarith only[ay,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d5x0,d7x0]
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d7x0,d8x0]
          ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x2,d4x1,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d8x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,high.eq,high.w2,d1x1]
theorem peakE32den1x66:EvenRules53 32 ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,erz,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,un,ut,ue,yn,hg,ie,hw]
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
    ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,cm,hg,ie,hw,high.eq,d2x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ay,cm,hg,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.so,un,ut,yn,hg,la,high.eq,d0x0,d1x0,d4x0,d5x0]
       ·exfalso;linarith only[high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,ie,hw,high.eq,d0x0,d3x0,d3x1]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[ay,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,cm,hg,ie,high.eq,d0x0,d2x1,d3x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,d0x0,d3x0,d4x0,d5x0,d6x0]
        ·exfalso;linarith only[d2x1,d6x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,high.eq,d0x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,cm,hg,d0x0,d4x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d5x1,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.ha,hg,lm,d2x0,d5x1,d6x0]
        ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x0,d5x1,d5x2,d6x0]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,yn,high.eq,high.w2,d0x0,d1x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d0x0,d1x0,d2x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
      ·exfalso;linarith only[d3x0,d4x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exfalso;linarith only[d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d6x0]
      ·exfalso;linarith only[d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d2x0,d3x3,d6x0,d7x0,d8x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hi,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exfalso;linarith only[ay,d6x0,d7x0]
         ·rcases step53 r (23) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d6x0,d8x0]
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
       ·exfalso;linarith only[d3x1,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exfalso;linarith only[ay,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d5x0,d7x0]
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d7x0,d8x0]
          ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x2,d4x1,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d8x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,high.eq,high.w2,d1x1]
theorem peakE32den2x66:EvenRules53 32 ⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,erz,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,un,ut,ue,yn,hg,ie,hw]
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
    ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,cm,hg,ie,la,hw,high.eq,d2x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ay,cm,hg,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,un,ut,yn,hg,la,high.eq,d0x0,d5x0]
       ·exfalso;linarith only[high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,ie,la,hw,high.eq,d0x0,d3x0,d3x1]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[ay,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,high.eq,d0x0,d2x1,d3x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,d0x0,d3x0,d4x0,d5x0,d6x0]
        ·exfalso;linarith only[d2x1,d6x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,high.eq,d0x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,cm,hg,d0x0,d4x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d5x1,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.ha,hg,lm,d2x0,d5x1,d6x0]
        ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x0,d5x1,d5x2,d6x0]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,yn,high.eq,high.w2,d0x0,d1x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d0x0,d1x0,d2x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
      ·exfalso;linarith only[d3x0,d4x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exfalso;linarith only[d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d6x0]
      ·exfalso;linarith only[d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d2x0,d3x3,d6x0,d7x0,d8x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hi,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exfalso;linarith only[ay,d6x0,d7x0]
         ·rcases step53 r (23) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d6x0,d8x0]
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
       ·exfalso;linarith only[d3x1,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exfalso;linarith only[ay,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d5x0,d7x0]
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d7x0,d8x0]
          ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x2,d4x1,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d8x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE32Cert0x66

section ProofsBranchE64Cert0x66
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem peakE64denx66:EvenRules53 64 ⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.so,h.oddLimit,un,ut,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (0) with d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.oddLimit,re,un,ut,hg,hw,d0x0]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hg,hw,d0x0,d1x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,hg,hw,d1x0,d1x1,d1x2]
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
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,un,ut,cm,hg,la,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ay,high.eq,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,un,ut,ie,la,hw,high.eq,d0x0,d1x0,d3x0,d3x1]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
   ·rcases step53 r (52) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,hg,high.eq,d0x0,d1x0,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,cm,hg,d0x0,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,hg,high.eq,d0x0,d3x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,high.w2,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d3x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,d1x0,d2x0,d3x1,d5x0,d6x0,d7x0]
        ·exfalso;linarith only[ya,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d5x1,d5x2]
       ·rcases step53 r (44) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d1x0,d2x0,d4x0,d6x0,d7x0]
        ·rcases step53 p (146) with d7x0|d7x0
         ·rcases step53 w (87) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,hg,high.eq,d0x0,d2x0,d3x1,d5x3,d6x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,high.w5,d1x0,d2x0,d3x1,d8x0,d9x0]
           ·rcases step53 a (7) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d9x0,d10x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d11x0,d12x0]
             ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d11x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d6x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d5x3,d8x0,d10x0,d11x0,d12x0]
              ·rcases step53 w (87) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x0,d6x0,d10x0,d13x0]
               ·exfalso;linarith only[h.q.he.2,high.w5,d1x0,d2x0,d3x1,d11x0,d13x0]
             ·rcases step53 a (7) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d10x0,d11x0,d12x0]
              ·rcases step53 k (54) with d13x0|d13x0
               ·linarith only[h.q.hc,h.pay.pole.1,un,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d9x0,d10x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d4x0,d9x0,d10x0,d13x0]
            ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (23) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x0,d3x1,d9x0,d10x0]
            ·rcases step53 w (90) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x0,d3x1,d10x0,d11x0]
             ·rcases step53 k (54) with d12x0|d12x0
              ·exfalso;linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d11x0,d12x0]
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d12x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d3x0,d5x0]
       ·exfalso;linarith only[d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d5x2]
       ·rcases step53 k (53) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d8x0|d8x0
          ·rcases step53 p (122) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 a (8) with d11x0|d11x0
             ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d5x3,d6x0,d9x0,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exfalso;linarith only[h.q.he.2,hg,high.eq,high.w5,d2x0,d3x1,d11x0,d12x0]
              ·exfalso;linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d5x3,d8x0,d9x0,d12x0]
            ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d10x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d5x3,d6x0,d10x0,d11x0,d12x0]
              ·rcases step53 w (87) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,d2x0,d4x0,d6x0,d10x0,d13x0]
               ·exfalso;linarith only[h.q.he.2,high.w5,d1x0,d2x0,d3x1,d11x0,d13x0]
             ·rcases step53 p (126) with d12x0|d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d10x0,d11x0,d13x0]
               ·exfalso;linarith only[h.q.he.2,ay,high.eq,high.w5,d1x0,d2x0,d3x1,d5x3,d8x0,d12x0,d13x0]
              ·rcases step53 a (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d10x0,d11x0,d13x0]
               ·rcases step53 k (54) with d14x0|d14x0
                ·linarith only[h.q.hc,h.pay.pole.1,un,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0,d10x0,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d7x0,d8x0,d10x0,d14x0]
            ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d10x0]
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x0,d3x1,d8x0,d9x0]
           ·rcases step53 w (90) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x0,d3x1,d9x0,d10x0]
            ·rcases step53 k (54) with d11x0|d11x0
             ·exfalso;linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d10x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d7x0,d11x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hi,d2x0,d3x1,d8x0]
          ·rcases step53 p (158) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d5x3,d6x0,d7x0,d9x0]
           ·rcases step53 r (44) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d3x1,d4x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d7x0,d10x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hi,d2x0,d3x1,d8x0]
          ·rcases step53 p (119) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·rcases step53 r (47) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x0,d5x3,d6x0,d9x0,d10x0,d11x0,d12x0]
              ·exfalso;linarith only[h.q.he.2,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d5x3,d9x0,d11x0,d12x0]
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exfalso;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x0,d3x1,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d10x0,d12x0]
            ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d10x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d10x0,d11x0]
            ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d10x0]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x0,d3x1,d5x0,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d9x0]
           ·exfalso;linarith only[d5x0,d8x0,d9x0]
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d5x0,d7x0]
        ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x1,d6x0]
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d5x0,d6x0]
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,high.eq,high.w5,d4x0,d6x0]
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d2x0,d3x2,d7x0,d9x0,d10x0,d11x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x2,d8x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d7x0,d8x0,d9x0]
          ·rcases step53 r (50) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d8x0,d9x0]
           ·rcases step53 e (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d7x0,d10x0]
       ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d3x1,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d0x0,d3x3,d5x0,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,d1x0,d6x0,d8x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d5x0,d6x0,d8x0]
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d6x0,d7x0,d8x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d7x0,d8x0,d9x0]
           ·rcases step53 k (53) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d9x0,d10x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d3x1,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d7x0,d8x0,d9x0]
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d10x0]
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d10x0,d11x0]
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d11x0,d13x0]
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d12x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ie,high.eq,d0x0,d1x0,d3x3,d12x0,d13x0,d14x0]
                ·rcases step53 k (55) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d3x3,d12x0,d15x0]
              ·rcases step53 r (53) with d13x0|d13x0
               ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d11x0,d13x0]
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x2,d13x0,d14x0]
                ·rcases step53 k (55) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d15x0]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x0,d3x1,d5x0,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d9x0]
           ·exfalso;linarith only[d5x0,d8x0,d9x0]
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d5x0,d7x0]
        ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x1,d6x0]
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d5x0,d6x0]
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,high.eq,high.w5,d4x0,d6x0]
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d2x0,d3x2,d7x0,d9x0,d10x0,d11x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x2,d8x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d7x0,d8x0,d9x0]
          ·rcases step53 r (50) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d8x0,d9x0]
           ·rcases step53 e (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d7x0,d10x0]
       ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d3x1,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d0x0,d3x3,d5x0,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,d1x0,d6x0,d8x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d5x0,d6x0,d8x0]
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d6x0,d7x0,d8x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d7x0,d8x0,d9x0]
           ·rcases step53 k (53) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d9x0,d10x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d3x1,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d7x0,d8x0,d9x0]
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d10x0]
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d10x0,d11x0]
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d11x0,d13x0]
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d12x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ie,high.eq,d0x0,d1x0,d3x3,d12x0,d13x0,d14x0]
                ·rcases step53 k (55) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d3x3,d12x0,d15x0]
              ·rcases step53 r (53) with d13x0|d13x0
               ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d11x0,d13x0]
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x2,d13x0,d14x0]
                ·rcases step53 k (55) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d15x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,ya,lm,la,high.eq,d1x0,d1x1]
   ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,ya,lm,la,high.eq,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,lm,la,high.eq,high.w2,d1x1]
theorem peakE64gapx66:EvenRules53 64 ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases step53 k (0) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.oddLimit,re,un,ut,hg,hw,d1x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hg,hw,d0x0,d1x0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x2,d0x3,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d2x0]
   ·exfalso;linarith only[ya,d0x1,d1x0]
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
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,cm,hg,la,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,un,ut,ay,ie,high.eq,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,un,ut,ie,la,hw,high.eq,d0x0,d1x0,d3x0,d3x1]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
   ·rcases step53 r (52) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,hg,high.eq,d0x0,d1x0,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,hg,d0x0,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,hg,high.eq,d0x0,d3x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,high.w2,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d3x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,d1x0,d2x0,d3x1,d5x0,d6x0,d7x0]
        ·exfalso;linarith only[ya,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d5x1,d5x2]
       ·rcases step53 r (44) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d1x0,d2x0,d4x0,d6x0,d7x0]
        ·rcases step53 p (146) with d7x0|d7x0
         ·rcases step53 w (87) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,hg,high.eq,d0x0,d2x0,d3x1,d5x3,d6x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,high.w5,d1x0,d2x0,d3x1,d8x0,d9x0]
           ·rcases step53 a (7) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d9x0,d10x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d11x0,d12x0]
             ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d11x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d6x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·rcases step53 a (4) with d13x0|d13x0
               ·exfalso;linarith only[h.q.he.2,high.eq,d1x0,d2x0,d3x1,d5x3,d6x0,d8x0,d12x0,d13x0]
               ·exfalso;linarith only[h.q.he.2,hg,high.eq,high.w5,d2x0,d3x1,d11x0,d13x0]
              ·rcases step53 w (87) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x0,d6x0,d10x0,d13x0]
               ·exfalso;linarith only[h.q.he.2,high.w5,d1x0,d2x0,d3x1,d11x0,d13x0]
             ·rcases step53 k (54) with d12x0|d12x0
              ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d4x0,d9x0,d10x0,d12x0]
            ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (23) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x0,d3x1,d9x0,d10x0]
            ·rcases step53 w (90) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x0,d3x1,d10x0,d11x0]
             ·rcases step53 k (54) with d12x0|d12x0
              ·exfalso;linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d11x0,d12x0]
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d12x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d3x0,d5x0]
       ·exfalso;linarith only[d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d5x2]
       ·rcases step53 k (53) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d8x0|d8x0
          ·rcases step53 p (122) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 a (8) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d5x3,d9x0,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exfalso;linarith only[h.q.he.2,hg,high.eq,high.w5,d2x0,d3x1,d11x0,d12x0]
              ·exfalso;linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d5x3,d8x0,d9x0,d12x0]
            ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d10x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·rcases step53 a (4) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d5x3,d6x0,d10x0,d12x0,d13x0]
               ·exfalso;linarith only[h.q.he.2,hg,high.eq,high.w5,d2x0,d3x1,d11x0,d13x0]
              ·rcases step53 a (4) with d13x0|d13x0
               ·rcases step53 p (158) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d5x3,d6x0,d10x0,d13x0,d14x0]
                ·rcases step53 w (87) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,d2x0,d4x0,d6x0,d10x0,d15x0]
                 ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,d1x0,d2x0,d3x1,d13x0,d15x0]
               ·exfalso;linarith only[h.q.he.2,hg,high.eq,high.w5,d2x0,d3x1,d11x0,d13x0]
             ·rcases step53 p (126) with d12x0|d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d5x3,d7x0,d10x0,d11x0,d12x0,d13x0]
               ·exfalso;linarith only[h.q.he.2,ay,high.eq,high.w5,d1x0,d2x0,d3x1,d5x3,d8x0,d12x0,d13x0]
              ·rcases step53 k (54) with d13x0|d13x0
               ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d7x0,d10x0,d11x0,d13x0]
               ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d7x0,d8x0,d10x0,d13x0]
            ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d10x0]
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x0,d3x1,d8x0,d9x0]
           ·rcases step53 w (90) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x0,d3x1,d9x0,d10x0]
            ·rcases step53 k (54) with d11x0|d11x0
             ·exfalso;linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d10x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d7x0,d11x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hi,d2x0,d3x1,d8x0]
          ·rcases step53 p (158) with d9x0|d9x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d3x1,d4x0,d10x0]
            ·exfalso;linarith only[h.q.he.2,high.eq,d1x0,d2x0,d3x1,d5x3,d6x0,d7x0,d9x0,d10x0]
           ·rcases step53 r (44) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d3x1,d4x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d7x0,d10x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hi,d2x0,d3x1,d8x0]
          ·rcases step53 p (119) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·rcases step53 r (47) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x0,d5x3,d6x0,d9x0,d10x0,d11x0,d12x0]
              ·exfalso;linarith only[h.q.he.2,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d5x3,d9x0,d11x0,d12x0]
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exfalso;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x0,d3x1,d11x0,d12x0]
              ·rcases step53 k (54) with d13x0|d13x0
               ·exfalso;linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d10x0,d13x0]
            ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d10x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d10x0,d11x0]
            ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d3x1,d10x0]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x0,d3x1,d5x0,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d9x0]
           ·exfalso;linarith only[d5x0,d8x0,d9x0]
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d5x0,d7x0]
        ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x1,d6x0]
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d5x0,d6x0]
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,high.eq,high.w5,d4x0,d6x0]
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d2x0,d3x2,d7x0,d9x0,d10x0,d11x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x2,d8x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d7x0,d8x0,d9x0]
          ·rcases step53 r (50) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d8x0,d9x0]
           ·rcases step53 e (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d7x0,d10x0]
       ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d3x1,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d0x0,d3x3,d5x0,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,d1x0,d6x0,d8x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d5x0,d6x0,d8x0]
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d6x0,d7x0,d8x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d7x0,d8x0,d9x0]
           ·rcases step53 k (53) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d9x0,d10x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d3x1,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d7x0,d8x0,d9x0]
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d10x0]
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d10x0,d11x0]
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d11x0,d13x0]
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d12x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ie,high.eq,d0x0,d1x0,d3x3,d12x0,d13x0,d14x0]
                ·rcases step53 k (55) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d3x3,d12x0,d15x0]
              ·rcases step53 r (53) with d13x0|d13x0
               ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d11x0,d13x0]
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x2,d13x0,d14x0]
                ·rcases step53 k (55) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d15x0]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x0,d3x1,d5x0,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d9x0]
           ·exfalso;linarith only[d5x0,d8x0,d9x0]
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d5x0,d7x0]
        ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x1,d6x0]
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0,d5x0,d6x0]
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,high.eq,high.w5,d4x0,d6x0]
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d2x0,d3x2,d7x0,d9x0,d10x0,d11x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x2,d8x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d7x0,d8x0,d9x0]
          ·rcases step53 r (50) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d8x0,d9x0]
           ·rcases step53 e (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d7x0,d10x0]
       ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d3x1,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d0x0,d3x3,d5x0,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,d1x0,d6x0,d8x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d5x0,d6x0,d8x0]
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d6x0,d7x0,d8x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d7x0,d8x0,d9x0]
           ·rcases step53 k (53) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d9x0,d10x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d3x1,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d2x0,d3x2,d7x0,d8x0,d9x0]
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d10x0]
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d0x0,d1x0,d2x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d10x0,d11x0]
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d11x0,d13x0]
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d12x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ie,high.eq,d0x0,d1x0,d3x3,d12x0,d13x0,d14x0]
                ·rcases step53 k (55) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d3x3,d12x0,d15x0]
              ·rcases step53 r (53) with d13x0|d13x0
               ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d11x0,d13x0]
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x2,d13x0,d14x0]
                ·rcases step53 k (55) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d15x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,lm,la,high.eq,high.w2,d1x1]
theorem planE64rangex66:EvenRules53 64 ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,re,yn,ez,ezr,erz,d0x0,d1x0]
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ezr,d0x0,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ezr,erz,d0x0,d1x1,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,d0x0,d1x1,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d3x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,ez,d0x0,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,yn,kz,d3x0,d3x5,ve,vr,vw]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,ez,d0x0,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,yn,kz,d3x0,d3x5,ve,vr,vw]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,ez,d0x0,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,yn,kz,d3x0,d3x5,ve,vr,vw]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,ez,d0x0,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,yn,kz,d3x0,d3x5,ve,vr,vw]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,ez,d0x0,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,yn,kz,d3x0,d3x5,ve,vr,vw]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (1) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,yn,hg,d1x0,d5x0]
       ·exfalso;linarith only[h.q.hv.1,h.q.hs,re,ie,d3x0,d4x0,d5x0]
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hi,h.so,un,ut,ue,yn,hg,hw,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.bi,re,un,ut,yn,hg,ie,d1x0,d3x0,d4x0,d5x0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,yn,hg,ie,d2x0,d4x0]
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d2x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x3,d1x5,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x5,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d1x3,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,hg,ie,d0x0,d1x0,d1x5,d4x0]
    ·exfalso;linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,un,ut,uv,yn,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,yn,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d0x0,d3x0,d3x3,d3x5,d4x0]
      ·exfalso;linarith only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,un,ut,uv,yn,hg,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,yn,hg,hw,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,hg,ie,d3x0,d4x0,d5x0,d5x3,d5x5]
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,un,ut,uv,yn,hg,hw,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,un,ut,uv,yn,hg,ie,hw,d5x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases h.mains60 high.toHigh53 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·linarith only[h.q.hv.2,h.bi,h.so,av,yn,cm,hg,ie,lm,la,high.eq,d0x0,d1x0]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases step53 w (77) with d3x0|d3x0
     ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,cm,hg,ie,la,high.eq,d0x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d2x0,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,high.eq,d0x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,yn,ie,la,hw,high.eq,d2x0,d4x0,d4x1]
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d2x0,d4x0]
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d2x0,d4x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x1,d1x2,d2x0,d3x0,d4x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,la,high.eq,d0x0,d1x1,d3x0,d3x1]
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·rcases step53 r (128) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ie,lm,la,high.w2,d3x0,d3x1,d4x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (7) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ie,la,high.eq,d3x0,d3x1,d7x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d3x0,d3x1,d5x0,d6x0,d7x0]
       ·rcases step53 k (127) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,high.eq,d3x0,d3x1,d5x0,d6x0]
        ·linarith only[h.bi,h.pay.pole.1,ut,ya,ie,high.eq,d0x0,d1x1,d1x2,d3x0,d3x1,d5x0,d6x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,cm,la,high.eq,d0x0,d1x1,d3x1]
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases step53 w (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d1x2,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pole.1,ut,yn,cm,hg,high.eq,d0x0,d2x0,d3x0,d4x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d1x0,d5x0]
       ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x1,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pole.1,ut,ay,hg,high.eq,d1x2,d2x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x1,d2x0,d3x0,d4x0,d5x2,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exfalso;linarith only[ay,d5x1,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,hg,lm,d0x0,d1x1,d5x1,d7x0]
         ·rcases step53 k (43) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d1x1,d1x2,d8x0,d9x0]
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,high.w5,d1x1,d4x0,d7x0,d8x0,d9x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ay,d1x2,d3x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x1,d2x0,d4x0,d7x0,d9x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exfalso;linarith only[h.q.he.2,d3x0,d8x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ya,high.eq,high.w5,d0x0,d2x0,d4x0,d9x0,d10x0,d11x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pole.1,ut,ay,hg,high.eq,d1x2,d2x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x1,d2x0,d4x0,d10x0,d11x0]
      ·linarith only[h.q.hi,h.so,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x0,d1x1,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x0,d1x1,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pole.1,ut,yn,cm,lm,la,high.eq,d0x0,d1x1,d2x0,d4x1]
    ·exfalso;linarith only[h.q.he.2,h.bi,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,ay,cm,hg,ie,hw,high.eq,d1x1,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d2x0,d5x0]
       ·rcases step53 k (52) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d5x0,d6x0]
        ·rcases step53 w (88) with d7x0|d7x0
         ·rcases step53 p (375) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,d1x3,d3x0,d4x0,d8x0,d9x0]
           ·exfalso;linarith only[h.q.hv.1,ie,high.eq,d1x3,d4x0,d5x0,d6x0,d7x0,d8x0,d9x0]
          ·rcases step53 r (44) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0,d9x0]
           ·rcases step53 p (377) with d10x0|d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.1,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d1x3,d3x0,d4x0,d9x0,d10x0,d11x0]
             ·exfalso;linarith only[h.q.hv.1,h.bi,ie,high.eq,d1x3,d4x0,d6x0,d7x0,d9x0,d10x0,d11x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d3x0,d4x0,d9x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d3x0,d4x0,d7x0,d9x0,d11x0]
         ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x0,d4x0,d6x0,d7x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,lm,high.eq,d0x0,d2x0,d4x0,d4x1]
      ·rcases step53 w (257) with d5x0|d5x0
       ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ya,ie,high.eq,d0x0,d1x1,d2x0,d4x0,d4x1,d5x0]
       ·rcases step53 r (129) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d4x0,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (64) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,d6x0,d7x0]
         ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x0,d4x0,d4x1,d7x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,cm,lm,high.eq,d0x0,d2x0,d4x1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,ay,cm,hg,ie,hw,high.eq,d1x1,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d2x0,d5x0]
       ·rcases step53 k (52) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d5x0,d6x0]
        ·rcases step53 w (88) with d7x0|d7x0
         ·rcases step53 p (375) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,d1x3,d3x0,d4x0,d8x0,d9x0]
           ·exfalso;linarith only[h.q.hv.1,ie,high.eq,d1x3,d4x0,d5x0,d6x0,d7x0,d8x0,d9x0]
          ·rcases step53 r (44) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0,d9x0]
           ·rcases step53 p (377) with d10x0|d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.1,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d1x3,d3x0,d4x0,d9x0,d10x0,d11x0]
             ·exfalso;linarith only[h.q.hv.1,h.bi,ie,high.eq,d1x3,d4x0,d6x0,d7x0,d9x0,d10x0,d11x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d3x0,d4x0,d9x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d3x0,d4x0,d7x0,d9x0,d11x0]
         ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x0,d4x0,d6x0,d7x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,lm,high.eq,d0x0,d2x0,d4x0,d4x1]
      ·rcases step53 w (257) with d5x0|d5x0
       ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ya,ie,high.eq,d0x0,d1x1,d2x0,d4x0,d4x1,d5x0]
       ·rcases step53 r (129) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d4x0,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (64) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,d6x0,d7x0]
         ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x0,d4x0,d4x1,d7x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,cm,lm,high.eq,d0x0,d2x0,d4x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,hg,high.eq,d0x0,d0x1,d0x5,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ie,high.eq,d0x0,d0x1,d0x5,d2x0,d2x1,d3x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE64Cert0x66
