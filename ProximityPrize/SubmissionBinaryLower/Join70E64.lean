import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false

set_option linter.all false
section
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
theorem certJoin70E64u773:EvenRules53 64 ⟨22415780,6206914,-25238053,7206393,5413234,-12619027,-7198870,892993,1778479,10823149,0,5000000000,206,0,0,0,0⟩:=by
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
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,un,yn,ezr,d0x0,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ez,ezr,erz,d0x0,d1x1,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ezr,d0x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d3x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,ez,erz,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,yn,kz,d3x0,d3x5,ve,vr,vw]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,ez,erz,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,yn,kz,d3x0,d3x5,ve,vr,vw]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,ez,erz,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,yn,kz,d3x0,d3x5,ve,vr,vw]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,ez,erz,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,yn,kz,d3x0,d3x5,ve,vr,vw]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,ez,erz,d2x0,d3x0,d5x0]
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
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,re,un,ut,yn,hg,ie,d4x0]
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hi,h.so,re,un,ut,yn,hg,hw,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.bi,re,un,ut,yn,hg,ie,d1x0,d3x0,d4x0,d5x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,yn,hg,d2x0,d3x0]
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d2x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,uk,yn,hg,d1x0,d5x0]
       ·exfalso;linarith only[d1x2,d1x3,d4x0,d5x0]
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
    ·rcases step53 r (51) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,cm,hg,ie,la,high.eq,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,high.eq,d0x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,yn,ie,la,hw,high.eq,d2x0,d4x0,d4x1]
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d2x0,d4x0]
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d2x0,d4x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d4x0]
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,high.w2,d0x0,d1x1,d2x0,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x1,d2x0,d3x0,d4x0,d5x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,la,high.eq,d0x0,d1x1,d3x0,d3x1]
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d3x0,d4x0]
      ·rcases step53 r (128) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ie,lm,la,high.w2,d3x0,d3x1,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x1,d3x0,d3x1,d5x0]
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
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d3x0,d4x0,d5x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d4x0,d8x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,ie,high.eq,high.w5,d0x0,d3x0,d4x0,d7x0,d8x0]
          ·rcases step53 w (88) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,hg,d0x0,d1x2,d3x0,d5x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d4x0,d6x0,d8x0,d9x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,lm,high.eq,d0x0,d2x0,d4x0,d4x1]
      ·rcases step53 w (257) with d5x0|d5x0
       ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ya,ie,high.eq,d0x0,d1x1,d2x0,d4x0,d4x1,d5x0]
       ·rcases step53 r (129) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d4x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d4x0,d4x1,d6x0]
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
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d3x0,d4x0,d5x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d4x0,d8x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,ie,high.eq,high.w5,d0x0,d3x0,d4x0,d7x0,d8x0]
          ·rcases step53 w (88) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,hg,d0x0,d1x2,d3x0,d5x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d4x0,d6x0,d8x0,d9x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,lm,high.eq,d0x0,d2x0,d4x0,d4x1]
      ·rcases step53 w (257) with d5x0|d5x0
       ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ya,ie,high.eq,d0x0,d1x1,d2x0,d4x0,d4x1,d5x0]
       ·rcases step53 r (129) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d4x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d4x0,d4x1,d6x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,cm,lm,high.eq,d0x0,d2x0,d4x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (76) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,hg,high.eq,d0x0,d0x1,d0x5,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,d0x0,d0x1,d0x5,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ie,high.eq,d0x0,d0x1,d0x5,d2x0,d2x1,d3x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]

theorem certJoin70E64u774:EvenRules53 64 ⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases cost with d1x0|d1x0|d1x0
   ·linarith only[h.q.hc,h.q.hs,h.b0,h.bi,h.so,h.oddLimit,un,ut,erz,d0x0,d1x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,erz,d0x0,d1x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.oddLimit,un,ut,d0x0,d1x0]
  ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
   rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,kz,d0x0,ve,vr,vw,d1x0]
   ·exfalso;linarith only[ya,d0x1,d1x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases step53 k (0) with d1x0|d1x0
   ·linarith only[h.q.hc,h.bi,h.so,h.oddLimit,re,un,ut,ue,hg,hw,d0x0,d1x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.oddLimit,un,ut,hg,hw,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hg,hw,d0x0,d2x0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 w (-1) with d4x0|d4x0
      ·rcases step53 k (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x2,d0x3,d1x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x2,d1x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,d0x3,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,ie,d0x0,d1x0,d2x0,d5x0]
     ·exfalso;linarith only[h.q.hv.2,hw,d0x0,d2x0,d3x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d3x0,d4x0]
     ·rcases step53 k (3) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x3,d1x0,d2x0,d5x0]
       ·exfalso;linarith only[h.q.hv.2,hw,d0x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d5x0,d6x0]
       ·rcases step53 k (4) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (0) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x3,d1x0,d4x0,d7x0]
         ·exfalso;linarith only[h.q.hv.2,hw,d0x0,d6x0,d7x0]
        ·rcases splitGap53 h.q.hp (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d6x0,d7x0]
         ·rcases step53 k (5) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,d0x0,d0x3,d1x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d8x0]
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
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,cm,hg,la,high.eq,d1x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,un,ut,ay,high.eq,d0x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.so,un,ut,ie,la,hw,high.eq,d1x0,d2x0,d4x0,d4x1]
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
    ·rcases step53 r (52) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,hg,high.eq,d1x0,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,cm,hg,d0x0,d1x0,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,ya,cm,hg,high.eq,d0x0,d1x0,d4x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0]
      ·rcases step53 k (53) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0]
      ·rcases step53 k (53) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,ya,cm,lm,la,high.eq,high.w2,d0x0,d2x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases step53 w (76) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (1) with d4x0|d4x0
      ·exfalso;linarith only[hg,hw,high.eq,d0x1,d0x3,d4x0]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0,d3x0,d4x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exfalso;linarith only[high.eq,d0x1,d0x3,d2x0,d3x0,d4x0]
      ·exfalso;linarith only[hw,high.eq,d0x1,d0x3,d2x0,d4x0]
      ·exfalso;linarith only[hw,high.eq,d0x1,d0x3,d2x0,d4x0]
      ·exfalso;linarith only[hw,high.eq,d0x1,d0x3,d2x0,d4x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d3x0,d3x1]
     ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d3x0,d4x0]
      ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ie,high.eq,d0x0,d0x1,d1x0,d3x0,d3x1,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d1x0,d3x1]
   ·exfalso;linarith only[ya,d0x1,d1x0]

theorem certJoin70E64u776cv:EvenRules53 64 ⟨150000450,73684039,-115214938,51971588,34700569,-11021748,-49342681,-3122418,12013805,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases step53 k (-1) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.limit,un,ut,ya,erz,d0x0,d1x0]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,h.so,h.oddLimit,un,ut,ezr,d0x0,d1x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.limit,un,ut,ya,erz,d0x0]
  ·linarith only[h.q.hc,h.q.hK,h.bi,h.so,h.limit,h.oddLimit,un,ut,ya,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (0) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.oddLimit,re,un,ut,hg,ie,d1x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.limit,un,ut,ya,hg,hw,d0x0,d1x0]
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
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases h.mains60 high.toHigh53 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·linarith only[h.q.hv.2,h.bi,h.so,un,ya,cm,hg,ie,lm,la,high.eq,d0x0,d1x0]
   ·rcases step53 k (42) with d2x0|d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 r (51) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (25) with d6x0|d6x0
        ·rcases step53 k (37) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pole.1,un,cm,hg,high.eq,d3x0,d7x0]
         ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,un,cm,hg,la,high.eq,d3x0,d4x0,d5x0,d6x0,d7x0]
        ·exfalso;linarith only[h.q.he.1,d5x0,d6x0]
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases splitGap53 h.q.hp (by decide) (25) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,high.eq,d0x0,d3x0,d5x0,d6x0,d7x0]
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d2x0,d6x0]
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d2x0,d6x0]
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d2x0,d6x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,d1x1,d2x0,d4x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,d3x0,d4x0,d5x0]
       ·rcases step53 r (52) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ya,hg,ie,high.eq,d3x0,d4x0,d5x0,d6x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,d4x0,d6x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ya,cm,hg,high.eq,d4x0,d7x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,d1x1,d2x0,d3x0,d4x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.ha,hg,high.eq,d2x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d5x0,d6x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d3x0,d4x0,d5x0,d6x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d5x0]
     ·linarith only[h.bi,h.so,h.pay.pole.1,un,ya,lm,la,high.eq,d0x0,d1x1,d1x2,d3x0,d3x1]
     ·rcases step53 w (256) with d4x0|d4x0
      ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,un,ya,lm,la,d0x0,d3x0,d3x1,d4x0]
      ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,d0x0,d1x1,d1x2,d3x0,d3x1,d4x0]
     ·linarith only[h.bi,h.so,h.pay.pole.1,un,ya,cm,lm,la,high.eq,d0x0,d1x1,d1x2,d3x1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·rcases step53 w (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ay,hg,high.eq,d1x2,d2x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·exfalso;linarith only[h.q.he.2,ay,lm,high.eq,d0x0,d1x1,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hi,h.so,h.pay.pole.1,un,lm,la,high.eq,d0x0,d1x1,d2x0,d3x0,d5x0,d5x1]
       ·linarith only[h.q.hi,h.so,h.pay.pole.1,un,lm,la,high.eq,d0x0,d1x1,d2x0,d3x0,d5x0,d5x1]
       ·linarith only[h.q.hi,h.so,h.pay.pole.1,un,cm,lm,la,high.eq,d0x0,d1x1,d2x0,d3x0,d5x1]
     ·exfalso;linarith only[h.q.he.2,h.bi,d0x0,d1x1,d3x0]
    ·rcases step53 b (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,ya,hg,lm,d0x0,d1x1,d2x0,d4x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases step53 k (43) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ay,hg,high.eq,d1x2,d7x0,d8x0]
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,high.w5,d1x1,d4x0,d5x0,d6x0,d8x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d1x1,d1x2,d6x0,d8x0]
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,high.w5,d1x1,d4x0,d5x0,d6x0,d8x0]
        ·rcases splitGap53 h.q.hp (by decide) (22) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,h.q.hi,hg,high.eq,d0x0,d1x2,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x1,d3x0,d4x0,d5x0,d8x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,h.q.hi,ay,hg,high.eq,d0x0,d1x2,d6x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x1,d3x0,d5x0,d7x0,d8x0,d9x0]
          ·rcases step53 k (44) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d1x1,d1x2,d9x0,d10x0]
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,high.w5,d1x1,d5x0,d7x0,d9x0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pole.1,un,ya,hg,high.eq,d1x2,d3x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x1,d3x0,d5x0,d8x0,d10x0]
       ·linarith only[h.q.he.2,h.q.hi,h.so,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x0,d3x0,d5x0,d5x1]
       ·linarith only[h.q.he.2,h.q.hi,h.so,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x0,d3x0,d5x0,d5x1]
       ·linarith only[h.q.he.2,h.q.hi,h.so,h.pay.pole.1,un,ya,cm,lm,high.eq,d0x0,d2x0,d3x0,d5x1]
     ·exfalso;linarith only[h.q.he.2,h.bi,d0x0,d1x1,d3x0]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,ya,cm,hg,ie,hw,high.eq,d1x1,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ya,ie,lm,high.eq,d1x1,d3x0,d3x1]
     ·rcases step53 w (257) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,ie,lm,high.eq,d1x1,d3x0,d3x1,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ay,ie,lm,high.eq,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d3x0,d3x1,d5x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ya,cm,ie,lm,high.eq,d1x1,d3x1]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,ya,cm,hg,ie,hw,high.eq,d1x1,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ya,ie,lm,high.eq,d1x1,d3x0,d3x1]
     ·rcases step53 w (257) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,ie,lm,high.eq,d1x1,d3x0,d3x1,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ay,ie,lm,high.eq,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d3x0,d3x1,d5x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ya,cm,ie,lm,high.eq,d1x1,d3x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d1x0,d3x1]
   ·exfalso;linarith only[ya,d0x1,d1x0]

theorem certJoin70E64u784hi:EvenRules53 64 ⟨150000450,150000350,-149999900,74650387,57439716,-132089502,-75349813,8955224,17770572,50,0,5000000000,559751,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,uk,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,ut,ay,ez,erz,kz,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,erz,d0x0,d1x1,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,ay,erz,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,erz,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,ay,erz,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,erz,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,ay,erz,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,erz,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,ay,erz,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,erz,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,ay,erz,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,erz,d2x0,d4x0]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,un,ut,yn,ay,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,yn,kz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 w (1) with d3x0|d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,un,ut,yn,hg,d1x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,un,ut,ue,yn,hg,d2x0,d4x0,d5x0]
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.so,un,ut,uk,yn,hg,d1x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.bi,re,un,ut,yn,hg,ie,d1x0,d3x0,d4x0,d5x0]
     ·rcases step53 k (-1) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,d3x0,d4x0]
      ·rcases step53 r (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exfalso;linarith only[d3x0,d4x0,d5x0,d6x0]
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hw,d2x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,un,ut,yn,hg,d2x0,d6x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,yn,hg,d1x0,d2x0,d3x0,d4x0]
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d4x0]
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,yn,hg,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.bi,un,ut,yn,hg,d1x0,d2x0,d3x0,d5x0,d6x0]
       ·rcases step53 r (3) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (0) with d7x0|d7x0
         ·exfalso;linarith only[d2x0,d5x0,d6x0,d7x0]
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hw,d4x0,d7x0]
        ·rcases splitGap53 h.q.hp (by decide) (1) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,un,ut,yn,hg,d4x0,d7x0]
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,yn,hg,d1x0,d4x0,d5x0,d6x0]
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,un,ut,yn,hg,hw,d0x0,d1x0,d5x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 k (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x3,d1x5,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d1x0,d1x3,d1x5,d2x0,d3x0]
    ·exfalso;linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,yn,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d0x0,d3x0,d3x3,d3x5,d4x0]
      ·exfalso;linarith only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,uv,yn,hg,hw,d3x0]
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
  ·rcases step53 r (50) with d1x0|d1x0
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·rcases step53 w (77) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d0x0,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,cm,hg,high.eq,d0x0,d2x0,d4x0]
     ·rcases splitMultiple53 hb0 (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,un,ut,yn,cm,hg,high.eq,d4x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,un,ut,yn,cm,hg,d1x0,d2x0,d3x0,d4x0]
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,av,ay,cm,hg,ie,high.eq,d0x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,d0x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,un,ut,yn,high.eq,d0x0,d4x0,d4x1]
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d4x0]
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d4x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[ay,d3x1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d0x0,d3x1,d5x0]
       ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,cm,hg,high.eq,d0x0,d5x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,cm,hg,high.eq,d0x0,d3x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,av,yn,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d4x0]
      ·rcases step53 k (53) with d5x0|d5x0
       ·rcases step53 a (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ya,high.eq,d1x0,d2x0,d3x2,d5x0]
     ·rcases step53 k (53) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0]
      ·rcases step53 r (43) with d5x0|d5x0
       ·rcases step53 p (189) with d6x0|d6x0
        ·rcases step53 a (0) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,lm,high.eq,d1x0,d2x0,d3x1,d3x3,d4x0,d6x0,d7x0]
         ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d3x1,d5x0,d7x0]
        ·rcases step53 w (85) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,yn,hg,high.eq,d2x0,d4x0,d7x0]
         ·exfalso;linarith only[h.q.he.2,lm,high.eq,d1x0,d2x0,d3x1,d5x0,d7x0]
       ·rcases h.highCash64 high.toHigh53 with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
        ·exfalso;linarith only[d3x0,d6x0]
        ·exfalso;linarith only[h.q.he.2,h.q.hi,high.eq,d1x0,d2x0,d3x2,d5x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d6x1,d6x2]
        ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,d5x0,d7x0]
         ·rcases step53 p (156) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·exfalso;linarith only[ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d6x3,d7x0,d8x0,d9x0]
           ·rcases step53 r (45) with d10x0|d10x0
            ·rcases step53 w (87) with d11x0|d11x0
             ·exfalso;linarith only[h.q.he.2,hg,high.eq,d2x0,d3x1,d4x0,d6x3,d8x0,d10x0,d11x0]
             ·exfalso;linarith only[h.q.he.2,high.w5,d1x0,d2x0,d3x1,d10x0,d11x0]
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·exfalso;linarith only[h.q.he.2,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d11x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d7x0,d9x0]
           ·rcases step53 r (45) with d10x0|d10x0
            ·rcases step53 w (87) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ya,hg,high.eq,d2x0,d4x0,d9x0,d11x0]
             ·exfalso;linarith only[h.q.he.2,high.w5,d1x0,d2x0,d3x1,d10x0,d11x0]
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·exfalso;linarith only[h.q.he.2,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d11x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d3x1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d5x0]
       ·rcases step53 k (52) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·rcases step53 a (4) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d8x0]
          ·rcases step53 r (44) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,d0x0,d1x0,d2x0,d3x1,d7x0,d8x0,d9x0]
         ·rcases step53 p (377) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.1,high.eq,high.w5,d0x0,d1x0,d3x3,d7x0,d8x0,d10x0]
            ·rcases step53 w (88) with d11x0|d11x0
             ·exfalso;linarith only[h.q.hv.1,ie,d3x3,d6x0,d7x0,d8x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d6x0,d9x0,d10x0,d11x0]
           ·rcases step53 w (88) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.bi,ie,d3x3,d6x0,d7x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d6x0,d9x0,d10x0]
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d7x0,d9x0,d10x0]
            ·rcases step53 w (88) with d11x0|d11x0
             ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,hg,ie,d0x0,d2x0,d5x0,d7x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d6x0,d9x0,d10x0,d11x0]
           ·rcases step53 w (88) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hg,ie,d0x0,d2x0,d5x0,d7x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d6x0,d9x0,d10x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d3x1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d5x0]
       ·rcases step53 k (52) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·rcases step53 a (4) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d8x0]
          ·rcases step53 r (44) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,d0x0,d1x0,d2x0,d3x1,d7x0,d8x0,d9x0]
         ·rcases step53 p (377) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,ie,high.eq,high.w5,d0x0,d1x0,d3x3,d7x0,d8x0,d10x0]
            ·rcases step53 w (88) with d11x0|d11x0
             ·exfalso;linarith only[h.q.hv.1,ie,d3x3,d6x0,d7x0,d8x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d6x0,d9x0,d10x0,d11x0]
           ·rcases step53 w (88) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.bi,ie,d3x3,d6x0,d7x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d6x0,d9x0,d10x0]
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x2,d7x0,d9x0,d10x0]
            ·rcases step53 w (88) with d11x0|d11x0
             ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,hg,ie,d0x0,d2x0,d5x0,d7x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d6x0,d9x0,d10x0,d11x0]
           ·rcases step53 w (88) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hg,ie,d0x0,d2x0,d5x0,d7x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d6x0,d9x0,d10x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1,d2x5]
   ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,yn,ya,lm,high.eq,high.w2,d1x0,d1x1]
   ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d1x0,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,av,ay,lm,high.eq,d1x0,d1x1,d2x0,d3x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,un,ut,yn,high.eq,d1x0,d1x1,d5x0]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[h.q.hi,h.bi,av,yn,lm,high.eq,d1x0,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,ut,yn,high.eq,d1x0,d1x1,d3x0,d6x1,d7x0]
         ·linarith only[h.q.hi,h.bi,h.pay.pole.1,ut,yn,high.eq,d1x0,d1x1,d2x0,d3x0,d4x0,d5x0,d7x0]
        ·rcases step53 w (256) with d7x0|d7x0
         ·linarith only[h.q.hi,h.bi,h.pay.pole.1,ut,yn,high.eq,d1x0,d1x1,d2x0,d3x0,d5x0,d6x2,d7x0]
         ·exfalso;linarith only[high.eq,high.w5,d1x0,d2x0,d3x0,d4x0,d6x1,d7x0]
        ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d6x1]
        ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d6x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[ay,d4x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (7) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,high.eq,d1x0,d1x1,d4x1,d5x0,d6x0]
        ·linarith only[h.b0,h.so,h.pay.pole.1,ut,ie,high.eq,d1x0,d1x1,d3x0,d4x1,d4x2,d5x0,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[ay,d4x1,d5x0]
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases step53 k (128) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,high.eq,d1x0,d4x1,d4x2,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (64) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,lm,d1x0,d4x1,d6x0,d8x0]
          ·rcases step53 w (258) with d9x0|d9x0
           ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d1x0,d1x1,d3x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d1x1,d3x0,d6x0,d9x0]
        ·rcases step53 k (127) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (7) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,d1x0,d4x2,d7x0,d8x0]
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,d2x0,d7x0,d8x0]
         ·rcases step53 r (129) with d8x0|d8x0
          ·rcases step53 w (257) with d9x0|d9x0
           ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,ut,d1x0,d1x1,d2x0,d3x0,d5x0,d6x0,d7x0,d9x0]
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d8x0,d9x0]
          ·rcases splitGap53 h.q.hp (by decide) (64) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,d8x0,d9x0]
           ·rcases step53 w (259) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.so,h.pay.pole.1,ut,ay,high.eq,d1x0,d1x1,d3x0,d6x0,d7x0,d9x0,d10x0]
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d1x1,d10x0]
     ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d1x0,d3x0,d3x1,d4x0]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,high.eq,d1x0,d1x1,d3x0,d3x1,d3x5,d4x0]
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,cm,lm,high.eq,high.w2,d1x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70A32u457w1:Rules53 .a 32 ⟨8002633,16322330,-25704523,6426356,6426506,-12852262,-1576027,1375455,3240322,28455583,0,5000000000,-6166884,1555351,569652,0,259222⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.b0,h.so,h.cz,re,un,ut,ue,yn,ezr,erz,z0x0,z0x1,z0x3]
  ·linarith only[h.q.hc,h.b0,h.so,re,un,ut,ue,yn,ezr,erz,z0x0,z0x1,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,un,ut,yn,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,av,uk,ay,az,z0x0,z0x2,d0x0,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hK,h.b0,h.cz,h.pay.pole.1,ut,yn,z0x0,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x2,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d0x0,d2x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,z0x0,z0x2,d1x0,d2x0,d2x3,d2x5,ve]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,un,ut,yn,z0x0,z0x2,d0x0,d1x0,d1x1,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (4) with d3x0|d3x0
      ·exfalso;linarith only[z0x0,d1x1,d2x0,ve,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,z0x0,z0x2,d1x0,d2x0,d2x5,d3x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,un,ut,yn,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,cm,hg,ie,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hi,h.b0,h.cz,un,ut,yn,cm,hg,ie,ef,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,ie,hk,rv,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,ie,hk,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,ie,hk,lmu,y,d0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,hk,rv,y,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,cm,ie,hk,rv,lmu,y,d0x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x0,d2x1,d2x3]
     ·rcases step53 w (42) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,ie,g0x0,wax0,wax2,d1x0,d2x0,d3x0]
      ·rcases step53 k (21) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d2x0,d3x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,av,yn,ay,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,un,av,yn,hg,lm,high.eq,wax0,wax1,wax2,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d2x1,d2x5]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y]

theorem certJoin70A32u457w2:Rules53 .a 32 ⟨7844588,16200099,-25212982,6303470,6303620,-12606491,-1540868,1178919,3195229,27570969,0,5000000000,-6047606,1533706,553360,0,255614⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.b0,h.so,h.cz,re,un,ut,ue,yn,ezr,erz,z0x0,z0x1,z0x3]
  ·linarith only[h.q.hc,h.b0,h.so,re,un,ut,ue,yn,ezr,erz,z0x0,z0x1,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,un,ut,yn,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.b0,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,av,uk,ay,az,z0x0,z0x2,d0x0,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hK,h.b0,h.cz,h.pay.pole.1,ut,yn,z0x0,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x2,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d0x0,d2x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,z0x0,z0x2,d1x0,d2x0,d2x3,d2x5,ve]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,un,ut,yn,z0x0,z0x2,d0x0,d1x0,d1x1,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (4) with d3x0|d3x0
      ·exfalso;linarith only[z0x0,d1x1,d2x0,ve,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,z0x0,z0x2,d1x0,d2x0,d2x5,d3x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,un,ut,yn,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,cm,hg,ie,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hi,h.b0,h.cz,un,ut,yn,cm,hg,ie,ef,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,ie,hk,rv,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[g0x0,d1x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,ie,hk,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,ie,hk,lmu,y,d0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,hk,rv,y,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,cm,ie,hk,rv,lmu,y,d0x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x0,d2x1,d2x3]
     ·rcases step53 w (42) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,ie,g0x0,wax0,wax2,d1x0,d2x0,d3x0]
      ·rcases step53 k (21) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d2x0,d3x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,av,yn,ay,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,un,av,yn,hg,lm,high.eq,wax0,wax1,wax2,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d2x1,d2x5]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y]

theorem certJoin70A32u467:Rules53 .a 32 ⟨150000450,94397333,-142556882,35639446,35639596,-50427410,-8932888,14147025,17324501,150000050,0,5000000000,-34253239,8315757,3365987,0,1385956⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,ezr,erz,z0x0,z0x1,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,yn,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1]
  ·rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,av,uk,ay,az,z0x0,z0x2,d1x0,d2x0,d3x0]
      ·rcases step53 r (8) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pole.1,ut,yn,z0x0,z0x2,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,z0x0,z0x2,d0x0,d2x0,d2x3,d2x5,ve]
   ·rcases splitGap53 h.q.hp (by decide) (4) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,yn,z0x0,z0x2,d0x0,d0x1,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exfalso;linarith only[z0x0,d0x1,d1x0,d2x0,ve]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,uv,yn,z0x0,z0x2,d0x0,d1x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,un,ut,uv,yn,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,yn,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x1,z0x2,d0x0]
  ·linarith only[h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,cm,hg,ie,ef,gr,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,yn,ie,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.q.hs,h.bi,h.so,h.cz,un,ut,yn,cm,ie,hs,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,un,ut,yn,ie,hk,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hv.1,h.b0,h.bi,h.so,h.cz,un,ut,yn,ie,hk,lmu,y,d0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,yn,ie,hk,rv,y,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,yn,cm,ie,hk,rv,lmu,y,d0x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ya,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ya,hg,ie,la,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax2,d0x0,d1x0,d2x0]
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x0,d2x1,d2x3]
     ·rcases step53 w (42) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,g0x0,wax0,wax2,d1x0,d2x0,d3x0]
      ·rcases step53 k (21) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d2x0,d3x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,yn,ay,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,yn,ya,hg,high.eq,high.w2,wax0,wax1,wax2,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,yn,ay,ie,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,yn,ay,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,ie,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,ie,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,av,yn,ie,lm,la,high.eq,g0x0,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70A64u735w1:Rules53 .a 64 ⟨43193467,94397333,-142556882,35639446,35639596,-71278441,-7553772,14147025,20905573,127658064,0,5000000000,-33966754,10034671,2220044,0,1672442⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,re,un,ut,yn,ezr,erz,z0x0,z0x1,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,re,un,ut,yn,ezr,erz,z0x0,z0x1,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,un,ut,yn,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,av,uk,ay,az,z0x0,z0x2,d0x0,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hK,h.b0,h.cz,h.pay.pole.1,ut,yn,z0x0,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x2,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d0x0,d2x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x2,d2x0,d3x1,d3x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,z0x0,z0x2,d1x0,d2x0,d2x3,d2x5,ve]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,un,ut,yn,z0x0,z0x2,d0x0,d1x0,d1x1,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (8) with d3x0|d3x0
      ·exfalso;linarith only[z0x0,d1x1,d2x0,ve,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,z0x0,z0x2,d1x0,d2x0,d2x5,d3x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,un,ut,yn,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hi,h.b0,h.so,h.cz,un,ut,yn,cm,ie,ef,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,ie,hs,rv,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,ie,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,hk,rv,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,hk,rv,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,cm,ie,hk,rv,y,d0x0,d1x0,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 w (83) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,un,ut,yn,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0]
       ·rcases step53 i (0) with d4x0|d4x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,wax0,d0x0,d3x0,d4x0]
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,av,ay,ie,high.eq,g0x0,wax0,wax2,d1x0,d2x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,un,ut,yn,ie,high.eq,g0x0,wax0,wax2,d1x0,d2x0,d4x0,d5x0]
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d5x1]
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,wax0,d0x0,d5x2]
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d0x0,d2x1,d2x3]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,ie,g0x0,wax0,wax2,d0x0,d1x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,av,yn,ay,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0]
      ·linarith only[h.q.hc,h.b0,h.cz,h.pay.pole.1,ut,av,yn,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,yn,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y]

theorem certJoin70A64u735w2:Rules53 .a 64 ⟨51536180,94734527,-143797368,39756202,32143083,-71898684,-11779729,0,11495864,70042072,0,5000000000,-29243568,5974807,2149175,1903317,995798⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,re,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,re,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.b0,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.b0,un,ut,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.b0,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,uk,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases step53 r (16) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x1,z0x2,d1x0,d2x1,d3x0,d4x0]
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,kwz,z0x0,z0x1,z0x2,d0x0,d1x0,d4x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ez,kz,z0x0,z0x1,z0x2,d0x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,d1x0,d4x0,d5x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x1,z0x2,d1x0,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x1,z0x2,d1x0,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x1,z0x2,d1x0,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x1,z0x2,d1x0,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x1,z0x2,d1x0,d2x1,d2x2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d1x3,d1x5,ve,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (8) with d3x0|d3x0
      ·exfalso;linarith only[z0x0,d1x0,ve,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d1x5,d2x0,d3x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,un,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,ie,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,cm,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hr,h.q.hs,h.b0,h.cz,re,un,ut,ue,hk,g0x0,wax0,wax1,wax2,d0x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,cm,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,re,un,ut,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hr,h.q.hs,h.b0,h.cz,re,un,ut,ue,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,re,un,ut,cm,hk,rv,xmu,y,d1x0,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hg,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hg,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (44) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d2x0]
      ·rcases step53 w (83) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·rcases step53 i (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,g0x0,wax0,wax1,wax2,d3x0,d4x0]
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,av,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,un,ut,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[ay,d5x1,d6x0]
          ·rcases step53 r (45) with d7x0|d7x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d5x1,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,d1x0,d4x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d4x0,d5x2]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5,d2x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.b0,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exfalso;linarith only[d0x4,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
     ·exfalso;linarith only[ie,high.w2,d0x0,d0x1,d1x1]
     ·exfalso;linarith only[ie,high.w2,d0x0,d0x1,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,ie,high.w2,high.w5,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,ie,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
