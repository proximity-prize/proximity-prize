import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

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
theorem JoinG73p128x338aux:MixRules62 .aux 128 ⟨21293781504,3481619456,-55705911296,14748901168,13104054480,-25078588928,-3770513616,0,5534756257,15037795328,0,3279587072,-12010397648,2915577000,724568288,136729678,156999218⟩ 485929500:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,h.so,h.q.hc,h.bi,h.q.hv.1,ezr,d2x0,h.q.he.2,h.cz,z0x1,z0x2,z0x3,d0x3,ez,d1x0]
     ·linarith only[ez,z0x0,re,erz,ezr,h.q.hc,h.bi,h.so,un,h.cz,z0x1,z0x2,z0x3,d0x3,d2x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hv.2,h.q.hr,re,h.q.hc,h.so,h.q.hv.1,z0x0,uk,ut,h.cz,z0x1,z0x2,z0x3,d0x3,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·linarith only[z0x0,d3x0,erz,ezr,h.q.hc,h.bi,d4x0,d2x0,h.pay.pole.1,re,h.cz,z0x1,z0x2,z0x3,d0x3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[d1x1,z0x0,d5x0,d3x0,h.q.hc,h.bi,ay,ez,d1x0,ut,h.cz,z0x1,z0x2,z0x3,d0x3,erz,d4x0]
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[d2x0,d6x0,h.so,z0x0,h.q.hc,h.bi,d3x0,d4x0,d1x0,ut,h.cz,z0x1,z0x2,z0x3,d0x3]
         ·linarith only[z0x0,erz,d6x0,h.q.hc,h.bi,ez,h.q.hv.1,ue,ut,h.cz,z0x1,z0x2,z0x3,d0x3,h.oddLimit,d5x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[z0x0,d1x1,ez,vr,h.q.hv.2,h.q.hc,h.bi,h.q.hi,uv,ut,h.cz,z0x1,z0x2,z0x3,d0x3,d3x1]
    ·linarith only[h.so,d1x1,ez,z0x0,h.q.hc,h.bi,erz,d1x2,h.pay.pole.1,un,h.cz,z0x1,z0x2,z0x3,d0x3,ezr]
    ·linarith only[d1x2,ez,z0x0,ut,h.q.hc,h.bi,av,h.q.hi,h.pay.pole.1,h.so,h.cz,z0x1,z0x2,z0x3,d0x3,d1x1]
    ·linarith only[d1x2,ez,z0x0,ut,h.q.hc,h.bi,av,h.q.hi,h.pay.pole.1,h.so,h.cz,z0x1,z0x2,z0x3,d0x3,d1x1]
    ·linarith only[d1x2,ez,z0x0,h.q.hc,h.bi,h.q.hv.2,h.q.hi,d1x0,ut,h.cz,z0x1,z0x2,z0x3,d0x3,h.so,d1x1]
    ·linarith only[d1x2,ez,z0x0,h.q.hc,h.bi,h.q.hi,h.q.he.1,erz,d1x0,ut,h.cz,z0x1,z0x2,z0x3,d0x3,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,h.so,h.q.hc,h.bi,h.q.hv.1,ezr,d2x0,h.q.he.2,d1x0,z0x1,z0x2,z0x3,d0x4,ez,d0x3]
     ·linarith only[ez,z0x0,re,erz,ezr,h.q.hc,h.bi,h.so,un,d2x0,z0x1,z0x2,z0x3,d0x4,d0x3]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hv.2,h.q.hr,re,h.q.hc,h.so,h.q.hv.1,z0x0,uk,ut,d2x0,z0x1,z0x2,z0x3,d0x4,d0x3]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·linarith only[z0x0,d3x0,erz,ezr,h.q.hc,h.bi,d4x0,d2x0,h.pay.pole.1,re,z0x1,z0x2,z0x3,d0x4,d0x3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[d1x1,z0x0,d5x0,d3x0,h.q.hc,h.bi,ay,ez,d1x0,ut,d4x0,z0x1,z0x2,z0x3,d0x4,erz,d0x3]
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[d2x0,d6x0,h.so,z0x0,h.q.hc,h.bi,d3x0,d4x0,d1x0,ut,z0x1,z0x2,z0x3,d0x4,d0x3]
         ·linarith only[z0x0,erz,d6x0,h.q.hc,h.bi,ez,h.q.hv.1,ue,ut,d5x0,z0x1,z0x2,z0x3,d0x4,h.oddLimit,d0x3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[z0x0,d1x1,ez,vr,h.q.hv.2,h.q.hc,h.bi,h.q.hi,uv,ut,z0x1,z0x2,z0x3,d0x4,d3x1,d0x3]
    ·linarith only[h.so,d1x1,ez,z0x0,h.q.hc,h.bi,erz,d1x2,h.pay.pole.1,un,ezr,z0x1,z0x2,z0x3,d0x4,d0x3]
    ·linarith only[d1x2,ez,z0x0,ut,h.q.hc,h.bi,av,h.q.hi,h.pay.pole.1,h.so,d1x1,z0x1,z0x2,z0x3,d0x4,d0x3]
    ·linarith only[d1x2,ez,z0x0,ut,h.q.hc,h.bi,av,h.q.hi,h.pay.pole.1,h.so,d1x1,z0x1,z0x2,z0x3,d0x4,d0x3]
    ·linarith only[d1x2,ez,z0x0,h.q.hc,h.bi,h.q.hv.2,h.q.hi,d1x0,ut,d1x1,z0x1,z0x2,z0x3,d0x4,h.so,d0x3]
    ·linarith only[d1x2,ez,z0x0,h.q.hc,h.bi,h.q.hi,h.q.he.1,erz,d1x0,ut,d1x1,z0x1,z0x2,z0x3,d0x4,d0x3]
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[ez,h.pay.pole.1,ut,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
   ·linarith only[d0x1,ez,h.pay.pole.1,ut,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,ezr,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[ez,h.pay.pole.1,ut,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[ez,h.q.hr,h.pay.pole.1,ut,h.q.hc,h.bi,erz,h.q.hv.2,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·exfalso;linarith only[kwz,d1x0,h.q.hv.1,ez,z0x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d5x0,d4x0,d6x0]
         ·linarith only[d6x0,h.so,d1x0,d3x0,h.q.hc,h.bi,d4x0,ez,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.he.2,d0x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 k (-1) with d7x0|d7x0
          ·linarith only[d7x0,h.so,h.q.he.1,d1x0,h.q.hc,h.q.hv.1,h.q.hv.2,uk,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
          ·rcases step53 r (32) with d8x0|d8x0
           ·linarith only[d4x0,d8x0,d1x0,d3x0,h.q.hc,h.bi,h.so,d7x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
           ·linarith only[d3x0,h.q.he.2,d8x0,ay,h.q.hc,h.bi,d5x1,h.q.hi,d4x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d6x0,d0x0]
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 r (32) with d8x0|d8x0
           ·rcases step53 k (-1) with d9x0|d9x0
            ·linarith only[h.so,d1x0,d9x0,h.q.hc,h.q.hv.1,h.q.hv.2,h.q.he.1,uk,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
            ·linarith only[h.so,d1x0,d8x0,h.q.hc,h.bi,d9x0,d3x0,uk,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
           ·rcases step53 e (0) with d9x0|d9x0
            ·linarith only[d8x0,h.so,d9x0,d3x0,h.q.hc,h.bi,d4x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.hv.2,d0x0]
            ·exfalso;linarith only[d7x0,h.so,h.q.hv.1,d8x0,d9x0,h.b0,ez,d0x0]
          ·linarith only[d3x0,ez,d1x0,h.q.hi,h.q.hc,h.bi,d7x0,d4x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
        ·linarith only[ez,h.q.hi,h.so,d5x1,h.q.hc,h.bi,d5x2,d3x0,d4x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
        ·linarith only[ez,h.so,d5x1,h.q.hc,h.bi,d5x2,h.q.he.2,d4x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d3x0,z0x0]
        ·linarith only[ez,h.q.hi,h.so,d5x1,h.q.hc,h.bi,d5x2,d3x0,d4x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
        ·linarith only[ez,d3x0,h.so,d5x1,h.q.hc,h.bi,d5x2,d4x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.he.2,z0x0]
        ·linarith only[h.q.he.2,d3x0,h.so,d5x1,h.q.hc,h.bi,d5x2,d4x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,ez,z0x0]
       ·linarith only[h.q.he.2,d1x0,d4x1,h.q.hc,h.bi,d4x4,d3x0,ez,h.cz,h.q.hL,d0x1,z0x1,d0x2,um,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x0,ut,h.q.hi,h.q.hc,h.bi,h.so,d3x0,ez,h.cz,h.q.hL,d0x1,z0x1,d0x2,uv,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d2x0,d2x1,d1x0,h.q.hc,h.bi,h.q.hi,ut,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,um,d0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·exfalso;linarith only[d3x0,ve,d2x1,d4x0,z0x0]
       ·linarith only[h.q.he.1,ut,d4x0,h.q.hi,h.q.hc,h.bi,d2x0,d3x0,uv,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
   ·linarith only[d0x1,ez,kwz,h.q.hc,h.bi,h.q.hv.1,kz,uk,ut,h.q.he.2,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hv.1,kz,uk,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hK,d1x0,h.q.he.2,h.q.hi,h.so,h.q.hc,h.bi,h.q.hv.2,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.hv.1,h.q.hc,h.bi,h.q.hv.2,av,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.bi,d1x0,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hv.1,h.q.hc,h.bi,av,d1x0,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,d1x0,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
    ·rcases h.far1 hg more z0x0 with d2x0|d2x0
     ·rcases step53 r (140) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,z0x0,h.so,h.q.ha,h.q.hv.2,h.b0,d1x0,d3x0,hg]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·linarith only[cm,z0x0,d4x0,h.q.hv.2,h.q.he.2,d3x0,d5x0,h.bi,h.so,d6x0,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2]
         ·linarith only[hg,z0x0,h.q.he.2,d6x2,d6x1,h.so,h.q.hc,h.bi,d4x0,d1x0,h.q.hv.2,h.cz,h.q.hL,d2x0,z0x1,d0x2,um]
        ·linarith only[av,z0x0,d5x1,h.q.hv.1,d1x0,h.q.he.2,h.bi,h.so,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,d2x0,z0x1,d0x2,d5x0]
        ·linarith only[d5x1,h.q.hv.2,h.so,h.q.hv.1,d1x0,z0x0,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,h.q.hL,d2x0,z0x1,d0x2,d5x0]
        ·linarith only[z0x0,h.q.hv.2,h.so,h.q.hv.1,d5x1,d1x0,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,h.q.hL,d2x0,z0x1,d0x2,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (70) with d5x0|d5x0
        ·exfalso;linarith only[hg,z0x0,h.q.he.2,d5x0,d4x3,d4x1,d1x0]
        ·linarith only[h.q.hi,z0x0,h.q.hv.2,d4x1,cm,h.so,h.bi,ie,d1x0,uv,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2,d5x0]
     ·linarith only[av,z0x0,cm,h.q.he.2,h.q.hv.1,d1x0,h.bi,h.so,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,d2x0]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d1x0,h.q.he.2,h.q.hi,h.q.hc,h.bi,hg,h.q.hv.2,uv,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[her,d1x0,d2x0,h.q.he.2,gr,ef,h.bi,hw,cm,av,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
     ·rcases step53 r (129) with d3x0|d3x0
      ·exfalso;linarith only[d1x0,d2x3,d2x1,hg,d3x0,d0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·linarith only[h.q.he.2,cm,h.so,ie,d3x0,d4x0,h.bi,h.q.hi,uv,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
       ·linarith only[d4x0,h.so,d2x0,h.q.hv.2,d4x1,h.q.he.2,d2x1,h.bi,d1x0,uv,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,d0x0]
       ·linarith only[d1x0,d4x1,h.q.hv.2,d2x1,d0x0,h.so,h.bi,h.q.hi,h.q.he.2,uv,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,d4x0]
       ·linarith only[d0x0,h.so,h.q.he.2,h.q.hv.2,d4x1,d1x0,h.bi,av,d2x1,h.pay.pole.1,d2x0,h.cz,d0x1,h.q.hX,z0x2,d0x2,d4x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,uv,ut,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,ut,cm,uv,h.q.hi,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,d0x0,hX,wax1,d0x1,lmu2,hg]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,d0x0,hX,wax1,d0x1,lmu2,hg]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d0x0,wax1,d0x3,xmu2,d0x1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,hg,d0x0,wax1,d0x3,xmu2,d0x1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,wax1,xmu2,lmu2,d0x3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hv.1,d0x2,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,h.cz,hg,d2x0,wax1,d0x1,wax0,av,d0x3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,hg,wax1,d0x1,wax0,d2x0,d0x3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,re,cm,wax1,xmu2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hv.1,d2x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,hg,wax1,d0x0,wax0,av,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,d0x1,hg,wax1,d0x0,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax3,wax2,hg,d0x1,d0x0,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,wax3,wax2,hg,d0x1,d0x0,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax3,d0x0,hg,d0x3,xmu2,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,wax3,d0x0,hg,d0x3,xmu2,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax3,d1x0,hg,xmu2,lmu2,d0x3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hv.1,d0x2,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,h.cz,wax3,d2x0,hg,wax1,wax0,av,d0x3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,wax3,hg,wax1,wax0,d2x0,d0x3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,re,wax3,cm,xmu2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hv.1,d2x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,wax3,hg,d0x0,wax0,av,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,d0x1,wax3,hg,d0x0,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,wax2,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,wax1,d0x1,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,hg,d1x0,wax1,d0x1,d0x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,wax2,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,wax1,d0x3,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,hg,d1x0,wax1,d0x3,d0x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,d0x3,xmu2,lmu2,wax3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hv.1,wax0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,h.cz,hg,d2x0,d0x3,xmu,lmu,av,wax3]
      ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·rcases step53 k (20) with d5x0|d5x0
         ·linarith only[hk,d5x0,h.q.he.2,wax0,h.q.hc,h.q.hv.1,lmu2,d4x0,ut,h.cz,hg,d1x0,d0x3,xmu2,h.so,d2x0,h.q.hv.2,wax3]
         ·linarith only[d5x0,hk,h.q.he.2,lmu2,wax0,h.q.hc,h.bi,d3x0,d4x0,ut,h.cz,hg,d1x0,d0x3,xmu2,h.q.hv.2,d2x0,wax3]
        ·rcases step53 k (20) with d5x0|d5x0
         ·linarith only[hk,h.q.he.2,lmu2,wax0,h.q.hc,h.q.hv.1,h.so,h.q.hv.2,d5x0,h.cz,hg,d1x0,d0x3,xmu2,um,d2x0,ut,wax3]
         ·linarith only[hk,h.q.he.2,d3x0,h.q.hv.2,wax0,h.q.hc,h.bi,d5x0,lmu2,d4x0,h.cz,hg,d1x0,d0x3,xmu2,d2x0,um,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,g0x0,h.bi,ie,uv,ut,h.cz,cm,d0x3,wax1,d3x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,re,cm,xmu2,wax3,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hv.1,d2x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,hg,d0x0,wax3,wax0,av,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,d0x1,hg,d0x0,wax3,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax1,hg,wax0,d0x1,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,wax1,hg,wax0,d0x1,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax1,hg,wax0,d0x3,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,wax1,hg,wax0,d0x3,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax1,d0x3,wax0,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.bi,h.q.he.2,uv,ut,h.cz,wax1,d0x3,wax0,hg,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.cz,re,cm,xmu2,wax2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,rv,d2x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,h.cz,re,cm,xmu,wax2,lmu,av,d0x2]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases nearDiv53 nuq2 with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,hk,h.q.he.2,d3x0,d1x0,g0x0,h.bi,h.q.hv.2,d4x0,ut,h.cz,wax1,cm,wax0,wax2,d5x0,d0x2]
         ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
          ·linarith only[h.so,h.q.he.2,d3x0,hk,g0x0,h.bi,h.q.hv.2,d4x0,ut,h.cz,wax1,cm,wax0,wax2,d6x0,d2x0,d0x2]
          ·rcases step53 k (-1) with d7x0|d7x0
           ·exfalso;linarith only[h.q.hv.2,re,h.q.hv.1,ie,h.b0,h.so,d7x0,hk]
           ·linarith only[re,d4x0,d3x0,d7x0,g0x0,h.bi,h.so,uk,ut,h.cz,wax1,cm,wax0,wax2,hk,d0x2]
        ·linarith only[uk,hk,h.q.he.2,d4x1,g0x0,h.bi,uv,h.q.hv.2,h.cz,wax1,cm,wax0,wax2,ur,d4x0,d0x2]
       ·have vr:=hv d3x0
        rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,g0x0,h.bi,h.q.hi,h.q.he.2,uv,ut,h.cz,wax1,cm,wax0,wax2,d4x0,d0x2]
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.bi,h.q.hi,h.q.he.2,uv,ut,h.cz,wax1,cm,wax0,wax2,d5x0,d2x0,d0x2]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[vr,h.q.he.2,d6x0]
          ·linarith only[d6x0,ie,h.q.hi,g0x0,h.bi,h.so,uv,ut,h.cz,wax1,cm,wax0,wax2,hk,h.q.he.2,d0x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d0x0,av,h.bi,h.q.he.2,cm,h.pay.pole.1,un,h.cz,y,re,xmu2,y2,lmu2,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,h.q.hv.1,d0x0,h.so,h.bi,h.q.he.2,h.pay.pole.1,un,h.cz,y,re,lmu2,xmu2,y2,av,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,rv,d1x0,h.so,h.bi,h.q.he.2,h.pay.pole.1,un,h.cz,re,y2,lmu,y,xmu,av,g0x0]
    ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.bi,cm,uv,ut,h.cz,y,y2,xmu2,d2x0,lmu2,d1x0,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,d2x0,h.q.hv.2,y2,hk,h.bi,h.q.he.2,re,ut,h.cz,d2x1,d3x1,rv,xmu2,y,d1x0,uv,g0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.so,d2x0,h.q.he.2,d4x0,d3x1,y2,h.bi,h.q.hv.2,d5x0,ut,h.cz,d2x1,hk,d6x0,xmu2,y,d1x0,d3x0]
         ·rcases step53 k (-1) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.2,re,h.q.hv.1,h.b0,h.so,hk,d7x0,ie]
          ·linarith only[d2x0,re,d5x0,d4x0,d6x1,y2,h.bi,h.so,d7x0,uk,ut,h.cz,d2x1,d3x1,xmu2,y,hk,d3x0]
        ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.so,d2x0,h.q.he.2,d5x1,d3x1,y2,h.bi,uv,h.q.hv.2,h.cz,d2x1,hk,d6x0,xmu2,y,d1x0,h.q.hv.1,d3x0]
         ·linarith only[d5x0,d2x0,h.q.he.2,uk,d5x1,d6x1,y2,h.bi,uv,ie,d5x3,h.cz,d2x1,d3x1,xmu2,y,hk,d3x0]
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.so,d2x0,h.q.hv.2,d3x1,y2,h.bi,h.q.hi,h.q.he.2,uv,ut,h.cz,d2x1,hk,d5x0,xmu2,y,d1x0,d3x0]
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[vr,h.q.he.2,d6x0]
         ·linarith only[d2x0,d6x0,ie,h.q.hi,d5x1,y2,h.bi,h.so,uv,ut,h.cz,d2x1,hk,d3x1,xmu2,y,h.q.he.2,d3x0]
      ·linarith only[h.so,d2x0,h.q.hv.2,d3x1,y2,h.bi,h.q.he.2,re,ut,h.cz,d2x1,hk,rv,xmu2,y,d1x0,uv,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 r (127) with d3x0|d3x0
       ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,d3x0,high.eq,wax0]
       ·linarith only[h.q.hv.1,h.so,ut,cm,d3x0,g0x0,h.q.he.2,h.q.hv.2,d2x0,hw,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
      ·exfalso;linarith only[h.b0,h.q.hv.1,h.so,d2x2,hg,h.q.hv.2,high.eq,hw,wax0]
     ·exfalso;linarith only[d1x3,d1x1,hg,high.eq,hw,wax0]
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·linarith only[h.q.he.2,high.eq,h.so,h.q.hv.2,la,h.q.hc,h.bi,av,hg,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,wax1,d0x1,wax0]
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[h.bi,high.eq,h.so,h.q.hv.2,la,h.q.hc,h.q.he.2,d0x3,av,h.pay.pole.1,un,h.cz,wax1,wax2,wax3,hg,wax0]
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[h.so,la,av,h.q.hv.2,high.eq,h.q.hc,h.bi,hg,h.q.he.2,h.pay.pole.1,un,h.cz,h.q.hL,wax1,wax2,d0x2,wax0]
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[av,h.q.hv.2,high.w2,lm,g0x0,h.bi,h.q.he.2,cm,high.eq,d1x0,d2x0,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
      ·exfalso;linarith only[d1x0,d2x4]
     ·linarith only[d1x2,h.q.he.2,h.q.hv.1,high.eq,g0x0,h.bi,cm,ie,av,ut,h.cz,wax1,h.q.hX,wax2,d0x2,high.w2,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d1x1,d2x0,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,high.eq,wax0]
      ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
     ·linarith only[h.q.he.2,cm,high.eq,lm,d1x1,g0x0,h.bi,d1x2,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
     ·linarith only[d1x2,h.q.he.2,d1x1,high.eq,g0x0,h.bi,cm,lm,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·linarith only[lm,h.q.hv.2,high.eq,g0x0,h.bi,h.q.he.2,cm,high.w2,high.w5,ut,h.cz,h.q.hL,h.q.hX,y7,d0x1,uv,wax0]
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·linarith only[ge8,h.q.he.2,lm,high.eq,g0x0,h.bi,high.w5,cm,high.w2,h.q.hv.2,ut,h.cz,h.q.hL,h.q.hX,wax1,d0x1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,lm,la,h.q.he.2,h.so,h.bi,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,g0x1,h.q.hv.2,high.w2,lm,high.eq,la,h.q.he.2,h.so,h.bi,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,lm,la,h.q.he.2,h.so,h.bi,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
theorem JoinG73p128x351aux:MixRules62 .aux 128 ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ 16302:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,h.cz,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x2,z0x3,d0x4,d0x3]
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
   ·linarith only[d0x1,h.pay.pole.1,ezr,h.q.hc,erz,un,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·exfalso;linarith only[kwz,d1x0,h.q.hv.1,ez,z0x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d5x0,d4x0,d6x0]
         ·linarith only[d6x0,h.so,d1x0,d3x0,h.q.hc,h.b0,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.he.2,d0x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·linarith only[d7x0,d1x0,d3x0,h.q.hc,h.q.hK,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
          ·linarith only[d3x0,h.q.he.2,d7x0,ay,h.q.hc,d5x1,h.q.hi,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d6x0,d0x0]
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 r (32) with d8x0|d8x0
           ·linarith only[d1x0,d8x0,h.q.hc,kz,d3x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
           ·rcases step53 e (0) with d9x0|d9x0
            ·linarith only[h.so,d9x0,d8x0,d3x0,h.q.hc,h.b0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
            ·exfalso;linarith only[d7x0,h.so,h.q.hv.1,d8x0,d9x0,h.b0,ez,d0x0]
          ·linarith only[d3x0,ez,d1x0,h.q.hi,h.q.hc,d7x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
        ·linarith only[ez,h.q.hi,h.so,d5x1,h.q.hc,h.b0,d5x2,d3x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
        ·linarith only[h.so,d5x1,h.q.hc,h.b0,d5x2,h.q.he.2,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d3x0,z0x0]
        ·linarith only[ez,h.q.hi,h.so,d5x1,h.q.hc,h.b0,d5x2,d3x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
        ·linarith only[h.q.he.2,d3x0,h.so,d5x1,h.q.hc,h.b0,d5x2,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
        ·linarith only[h.q.he.2,d3x0,h.so,d5x1,h.q.hc,h.b0,d5x2,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
       ·linarith only[h.q.he.2,d1x0,d4x1,h.q.hc,d4x4,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,um,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x0,ut,h.q.hi,h.q.hc,h.b0,h.so,d3x0,ez,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d2x0,d1x0,h.q.hc,h.q.hi,ut,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·exfalso;linarith only[d3x0,ve,d2x1,d4x0,z0x0]
       ·linarith only[ut,d4x0,h.q.hi,h.q.hc,d2x0,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
   ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,kz,ut,h.q.he.2,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.q.hi,kz,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hK,d1x0,ie,h.q.hi,h.so,h.q.hc,h.b0,h.q.he.2,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hg]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hc,h.b0,av,d1x0,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d1x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
    ·rcases h.far1 hg more z0x0 with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (70) with d3x0|d3x0
      ·rcases step53 r (140) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,z0x0,h.so,h.q.ha,h.q.hv.2,h.b0,d1x0,d4x0,hg]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[cm,z0x0,d4x0,h.q.hv.2,d5x0,h.so,h.b0,d1x0,h.q.ha,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2,d3x0]
        ·exfalso;linarith only[hg,z0x0,h.q.he.2,d3x0,d5x3,d5x1,d1x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·linarith only[cm,z0x0,ie,d3x0,d4x0,h.b0,h.q.hi,h.q.he.1,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2,h.so]
       ·linarith only[h.q.hi,z0x0,d4x1,h.q.ha,d1x0,ie,h.b0,h.so,h.q.he.1,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2,d4x0]
       ·linarith only[d4x1,h.q.he.1,h.so,h.q.ha,d1x0,z0x0,h.b0,ie,h.q.hi,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2,d4x0]
       ·linarith only[z0x0,h.q.he.1,h.so,h.q.ha,d4x1,d1x0,h.b0,ie,h.q.hi,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2,d4x0]
     ·linarith only[h.q.hi,z0x0,cm,ie,h.q.ha,d1x0,h.b0,h.so,h.q.he.1,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,d2x0]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.so,ie,her,gr,h.b0,cm,h.q.hi,h.q.hc,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,ut,cm,h.q.hi,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,d0x0,hX,wax1,d0x1,lmu2,hg]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,ut,h.cz,d0x0,hX,wax1,d0x1,lmu2,hg]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,hg,d0x0,wax1,d0x3,xmu2,d0x1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,ut,h.cz,hg,d0x0,wax1,d0x3,xmu2,d0x1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,hg,d1x0,wax1,xmu2,lmu2,d0x3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.he.1,d0x2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,h.cz,hg,d2x0,wax1,d0x1,wax0,av,d0x3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,ie,ut,h.cz,hg,wax1,d0x1,wax0,d2x0,d0x3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[h.q.hK,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,h.q.hr,cm,wax1,xmu2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,h.cz,d0x1,hg,wax1,d0x0,wax0,av,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,ut,h.cz,d0x1,hg,wax1,d0x0,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,wax3,wax2,hg,d0x1,d0x0,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,ut,h.cz,wax3,wax2,hg,d0x1,d0x0,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,wax3,d0x0,hg,d0x3,xmu2,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,ut,h.cz,wax3,d0x0,hg,d0x3,xmu2,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,wax3,d1x0,hg,xmu2,lmu2,d0x3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.he.1,d0x2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,h.cz,wax3,d2x0,hg,wax1,wax0,av,d0x3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,ie,ut,h.cz,wax3,hg,wax1,wax0,d2x0,d0x3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[h.q.hK,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,h.q.hr,wax3,cm,xmu2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,h.cz,d0x1,wax3,hg,d0x0,wax0,av,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,ut,h.cz,d0x1,wax3,hg,d0x0,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,hg,d1x0,wax1,d0x1,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,ie,ut,h.cz,hg,d1x0,wax1,d0x1,d0x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,hg,d1x0,wax1,d0x3,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,ie,ut,h.cz,hg,d1x0,wax1,d0x3,d0x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,hg,d1x0,d0x3,xmu2,lmu2,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,ut,h.cz,hg,d1x0,d0x3,xmu2,lmu2,wax3]
    ·linarith only[h.q.hK,h.q.hr,h.b0,re,ie,g0x0,h.q.hi,h.so,ut,h.cz,d0x1,cm,d0x0,wax3,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,wax1,hg,wax0,d0x1,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,ut,h.cz,wax1,hg,wax0,d0x1,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,wax1,hg,wax0,d0x3,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,ut,h.cz,wax1,hg,wax0,d0x3,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,ut,h.cz,wax1,d0x3,wax0,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,ut,h.cz,wax1,d0x3,wax0,hg,d0x0,wax2]
    ·linarith only[h.q.hK,h.q.hr,h.b0,re,ie,g0x0,h.q.hi,h.so,ut,h.cz,wax1,cm,wax0,wax2,d0x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,ut,h.cz,y,h.q.hr,xmu2,y2,lmu2,d1x0,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.he.1,d0x0,h.so,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,h.cz,y,h.q.hr,lmu2,xmu2,y2,av,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,h.q.he.1,d1x0,h.so,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,h.cz,h.q.hr,y2,lmu,y,xmu,av,g0x0]
    ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,ie,h.b0,cm,ut,h.cz,y,y2,xmu2,d2x0,lmu2,d1x0,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,d2x0,h.q.hi,y2,hk,h.b0,h.q.hs,ie,ut,h.cz,d2x1,d3x1,rv,xmu2,y,d1x0,g0x0]
      ·linarith only[h.so,d2x0,h.q.hi,d3x1,y2,h.b0,h.q.hs,ie,ut,h.cz,d2x1,hk,rv,xmu2,y,d1x0,d3x0]
      ·linarith only[h.so,d2x0,h.q.hi,d3x1,y2,h.b0,h.q.hs,ie,ut,h.cz,d2x1,hk,rv,xmu2,y,d1x0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[hw,av,un,h.pay.pole.1,ie,h.so,h.q.hc,h.b0,h.q.hv.1,hg,high.eq,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·linarith only[ie,high.eq,h.so,h.q.he.1,h.q.hc,h.b0,av,hg,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,wax1,d0x1,wax0]
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hc,ie,d0x3,av,h.pay.pole.1,un,h.cz,wax1,wax2,wax3,hg,wax0]
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (89) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.so,d1x0,h.q.ha,high.eq,h.q.hc,h.b0,hg,ie,ut,h.cz,h.q.hL,wax1,wax2,d0x2,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,h.b0,ie,d1x0,h.q.hv.1,d3x0,h.so,wax0]
        ·linarith only[d4x0,d2x0,g0x0,h.b0,cm,d1x0,h.so,ut,h.cz,h.q.hL,wax1,wax2,d0x2,wax0]
       ·linarith only[h.q.he.1,h.q.hi,d1x0,d3x0,g0x0,d2x0,cm,ut,h.cz,h.q.hL,wax1,wax2,d0x2,wax0]
      ·linarith only[ie,high.eq,h.q.hi,h.so,d2x1,h.q.hc,d2x0,h.b0,hg,ut,h.cz,h.q.hL,wax1,wax2,d0x2,wax0]
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·linarith only[uv,h.q.he.1,high.eq,g0x0,ie,cm,lm,d3x0,av,h.cz,wax1,h.q.hX,wax2,d0x2,d1x0,wax0]
       ·linarith only[h.q.he.1,high.w2,lm,g0x0,ie,cm,high.eq,d3x0,h.q.hi,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
      ·exfalso;linarith only[d1x0,d2x4]
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·linarith only[av,h.q.hv.2,d1x1,lm,h.q.hc,hg,h.q.he.2,h.pay.pole.1,un,h.cz,wax1,h.q.hX,wax2,d0x2,d2x0,wax0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[high.eq,d3x0,h.q.he.1,h.q.hi,g0x0,d1x1,cm,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d2x0,wax0]
       ·linarith only[high.eq,high.w2,d3x0,h.q.hi,g0x0,ie,cm,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d3x1,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[cm,h.q.ha,lm,g0x0,h.q.hi,d1x1,d2x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,high.eq,wax0]
      ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,high.eq,lm,d1x1,d3x0,ay,ie]
       ·rcases step53 k (106) with d4x0|d4x0
        ·linarith only[h.q.he.2,cm,ya,lm,d4x0,g0x0,d3x0,high.eq,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
        ·linarith only[h.q.he.1,hg,d1x1,d2x0,h.q.hi,h.q.hc,high.eq,d4x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
      ·exfalso;linarith only[d2x0,high.w2,d1x1,ie,d2x1]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,d1x1,ay,high.eq,lm,ie,d3x0]
       ·rcases step53 k (106) with d4x0|d4x0
        ·linarith only[h.q.he.2,d4x0,lm,high.eq,g0x0,cm,ya,d3x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
        ·linarith only[d4x0,high.eq,ie,d1x1,wax0,h.q.hc,d2x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,h.q.hi,hg]
      ·exfalso;linarith only[d1x1,d2x0,high.w2,ie,d2x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·linarith only[h.q.hi,lm,high.eq,ie,g0x0,h.q.he.1,cm,high.w2,ut,h.cz,h.q.hL,h.q.hX,y7,d0x1,wax0]
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·linarith only[ge8,high.eq,lm,h.q.hi,ie,g0x0,h.q.he.1,cm,high.w2,ut,h.cz,h.q.hL,h.q.hX,wax1,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,g0x1,h.q.ha,lm,h.b0,ie,h.so,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hi,g0x1,h.q.he.1,h.q.ha,lm,high.eq,h.b0,ie,h.so,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.b0,ie,h.so,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
theorem JoinG73p128x352aux:MixRules62 .aux 128 ⟨7770415360,7770415360,-23798785920,6210230580,5689162380,-11899392960,-1560184780,0,2368665290,7965868160,0,2064488800,-5202438649,1256452218,307340755,56743061,73523989⟩ 209408703:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,h.cz,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x2,z0x3,d0x4,d0x3]
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
   ·linarith only[d0x1,h.pay.pole.1,ezr,h.q.hc,erz,un,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·exfalso;linarith only[kwz,d1x0,h.q.hv.1,ez,z0x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d5x0,d4x0,d6x0]
         ·linarith only[d6x0,h.so,d1x0,d3x0,h.q.hc,h.b0,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.he.2,d0x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·linarith only[d7x0,d1x0,d3x0,h.q.hc,h.q.hK,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
          ·linarith only[d3x0,h.q.he.2,d7x0,ay,h.q.hc,d5x1,h.q.hi,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d6x0,d0x0]
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 r (32) with d8x0|d8x0
           ·linarith only[d1x0,d8x0,h.q.hc,kz,d3x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
           ·rcases step53 e (0) with d9x0|d9x0
            ·linarith only[h.so,d9x0,d8x0,d3x0,h.q.hc,h.b0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
            ·exfalso;linarith only[d7x0,h.so,h.q.hv.1,d8x0,d9x0,h.b0,ez,d0x0]
          ·linarith only[d3x0,ez,d1x0,h.q.hi,h.q.hc,d7x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
        ·linarith only[ez,h.q.hi,h.so,d5x1,h.q.hc,h.b0,d5x2,d3x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
        ·linarith only[h.so,d5x1,h.q.hc,h.b0,d5x2,h.q.he.2,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d3x0,z0x0]
        ·linarith only[ez,h.q.hi,h.so,d5x1,h.q.hc,h.b0,d5x2,d3x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
        ·linarith only[h.q.he.2,d3x0,h.so,d5x1,h.q.hc,h.b0,d5x2,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
        ·linarith only[h.q.he.2,d3x0,h.so,d5x1,h.q.hc,h.b0,d5x2,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
       ·linarith only[h.q.he.2,d1x0,d4x1,h.q.hc,d4x4,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,um,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x0,ut,h.q.hi,h.q.hc,h.b0,h.so,d3x0,ez,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d2x0,d1x0,h.q.hc,h.q.hi,ut,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·exfalso;linarith only[d3x0,ve,d2x1,d4x0,z0x0]
       ·linarith only[ut,d4x0,h.q.hi,h.q.hc,d2x0,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
   ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,kz,ut,h.q.he.2,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.q.hi,kz,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hK,d1x0,h.q.he.2,h.q.hi,h.so,h.q.hc,h.b0,h.q.hv.2,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d1x0,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
    ·rcases h.far1 hg more z0x0 with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (70) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (69) with d5x0|d5x0
        ·exfalso;linarith only[h.so,z0x0,h.q.he.2,h.q.ha,h.q.hv.2,h.b0,d5x0,d1x0,h.q.hv.1,hg]
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases step53 r (140) with d7x0|d7x0
          ·exfalso;linarith only[hg,z0x0,d7x0,h.q.ha,h.so,h.b0,ie,d1x0,h.q.hv.1,d5x0]
          ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
           ·rcases step53 k (57) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[d10x0,z0x0,h.so,d9x0,h.q.hv.1,h.b0,d7x0]
             ·rcases step53 k (56) with d11x0|d11x0
              ·exfalso;linarith only[z0x0,d11x0,h.q.hv.1,h.so,h.b0,h.q.hv.2,d7x0]
              ·linarith only[d10x0,z0x0,d5x0,cm,d6x0,h.q.hv.2,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2,d11x0,d7x0]
            ·linarith only[cm,z0x0,d7x0,h.q.hi,d4x0,d6x0,d9x0,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2,d5x0]
           ·exfalso;linarith only[hg,z0x0,h.q.hv.2,d8x2,h.so,h.b0,h.q.hv.1,d1x0,h.q.he.2,d3x0]
         ·exfalso;linarith only[gr,d3x0,h.q.he.2,d6x0]
         ·exfalso;linarith only[gr,h.q.he.2,d3x0,d6x0]
         ·exfalso;linarith only[gr,h.q.he.2,d3x0,d6x0]
       ·exfalso;linarith only[d4x3,z0x0,h.q.he.2,d4x1,d1x0,d3x0,hg]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[cm,z0x0,ut,h.q.he.1,d4x0,h.b0,d5x0,h.cz,h.q.hL,d2x0,z0x1,d0x2,h.so,d3x0]
        ·rcases step53 k (59) with d6x0|d6x0
         ·exfalso;linarith only[d5x3,z0x0,d6x0,d5x0,h.q.hi,ie,d3x0]
         ·linarith only[h.q.hi,z0x0,h.q.hv.2,cm,d4x0,ie,d6x0,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2,d3x0]
       ·linarith only[av,z0x0,d4x1,d1x0,h.q.he.2,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,d2x0,z0x1,d0x2,d4x0]
       ·linarith only[d4x1,h.q.hv.2,h.so,d1x0,z0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,h.q.hL,d2x0,z0x1,d0x2,d4x0]
       ·linarith only[z0x0,h.q.hv.2,h.so,d4x1,d1x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,h.q.hL,d2x0,z0x1,d0x2,d4x0]
     ·linarith only[av,z0x0,cm,h.q.he.2,d1x0,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,d2x0]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d1x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
    ·rcases step53 r (129) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d1x0,d3x0,her,ie,ef,h.so,h.b0,cm,z0x0,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,h.q.ha]
      ·exfalso;linarith only[d1x0,d3x3,d3x1,hg,d2x0,d0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[cm,h.q.he.2,d4x0,d3x0,h.b0,ef,d2x0,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
       ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.he.2,d2x0]
        ·linarith only[h.q.he.2,cm,ie,h.so,d3x0,h.b0,d5x0,h.q.hi,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
      ·linarith only[d3x0,h.so,av,d3x1,h.q.hv.2,h.b0,h.q.he.2,d1x0,h.pay.pole.1,un,h.cz,d0x1,h.q.hX,z0x2,d0x2,d0x0]
      ·linarith only[d1x0,d3x1,h.q.hv.2,d0x0,h.so,h.b0,av,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,h.q.hX,z0x2,d0x2,d3x0]
      ·linarith only[av,d0x0,h.q.he.2,d3x1,d1x0,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.cz,d0x1,h.q.hX,z0x2,d0x2,d3x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,ut,cm,h.q.hi,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,d0x0,hX,wax1,d0x1,lmu2,hg]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,d0x0,hX,wax1,d0x1,lmu2,hg]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d0x0,wax1,d0x3,xmu2,d0x1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,hg,d0x0,wax1,d0x3,xmu2,d0x1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,wax1,xmu2,lmu2,d0x3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,hg,d2x0,wax1,d0x1,wax0,av,d0x3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,h.q.he.2,ut,h.cz,hg,wax1,d0x1,wax0,d2x0,d0x3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,cm,wax1,xmu2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,hg,wax1,d0x0,wax0,av,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,ut,h.cz,d0x1,hg,wax1,d0x0,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax3,wax2,hg,d0x1,d0x0,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax3,wax2,hg,d0x1,d0x0,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax3,d0x0,hg,d0x3,xmu2,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax3,d0x0,hg,d0x3,xmu2,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax3,d1x0,hg,xmu2,lmu2,d0x3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,wax3,d2x0,hg,wax1,wax0,av,d0x3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax3,hg,wax1,wax0,d2x0,d0x3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax3,cm,xmu2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,wax3,hg,d0x0,wax0,av,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,ut,h.cz,d0x1,wax3,hg,d0x0,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,wax1,d0x1,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,ut,h.cz,hg,d1x0,wax1,d0x1,d0x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,wax1,d0x3,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,ut,h.cz,hg,d1x0,wax1,d0x3,d0x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,d0x3,xmu2,lmu2,wax3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,wax0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,hg,d2x0,d0x3,xmu,lmu,av,wax3]
      ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.he.2,lmu2,wax0,h.q.hc,h.b0,d3x0,ut,h.cz,hg,d1x0,d0x3,xmu2,h.q.hv.2,d2x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,g0x0,h.b0,ie,ut,h.cz,cm,d0x3,wax1,d3x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,cm,xmu2,wax3,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,hg,d0x0,wax3,wax0,av,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,ut,h.cz,d0x1,hg,d0x0,wax3,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax1,hg,wax0,d0x1,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax1,hg,wax0,d0x1,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax1,hg,wax0,d0x3,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax1,hg,wax0,d0x3,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax1,d0x3,wax0,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax1,d0x3,wax0,hg,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,cm,xmu2,wax2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,rv,cm,xmu,wax2,lmu,av,d0x2]
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,g0x0,h.b0,h.q.he.2,ut,h.cz,wax1,cm,wax0,wax2,d3x0,d0x2]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[re,d4x0,h.q.hK,g0x0,h.b0,h.so,rv,ut,h.cz,wax1,cm,wax0,wax2,d0x2]
        ·have vr:=hv d4x0
         rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,ut,h.cz,wax1,cm,wax0,wax2,d5x0,d2x0,d0x2]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[vr,h.q.he.2,d6x0]
          ·linarith only[d6x0,ie,h.q.hi,g0x0,h.b0,h.so,ut,h.cz,wax1,cm,wax0,wax2,hk,h.q.he.2,d0x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,h.cz,y,xmu2,y2,lmu2,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.cz,y,rv,lmu2,xmu2,y2,av,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.cz,rv,y2,lmu,y,xmu,av,g0x0]
    ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,cm,ut,h.cz,y,y2,xmu2,d2x0,lmu2,d1x0,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,d2x0,h.q.hv.2,h.q.hi,y2,hk,h.b0,h.q.he.2,ut,h.cz,d2x1,d3x1,rv,xmu2,y,d1x0,g0x0]
      ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.so,d2x0,h.q.hv.2,h.q.hi,d3x1,y2,h.b0,h.q.he.2,ut,h.cz,d2x1,hk,d4x0,xmu2,y,d1x0,d3x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[d2x0,re,d5x0,d4x1,y2,h.b0,h.so,rv,ut,h.cz,d2x1,d3x1,xmu2,y,h.q.hK,d3x0]
        ·have vr:=hv d5x0
         rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[vr,h.q.he.2,d6x0]
         ·linarith only[d2x0,d6x0,ie,h.q.hi,d4x1,y2,h.b0,h.so,ut,h.cz,d2x1,hk,d3x1,xmu2,y,h.q.he.2,d3x0]
      ·linarith only[h.so,d2x0,h.q.hv.2,h.q.hi,d3x1,y2,h.b0,h.q.he.2,ut,h.cz,d2x1,hk,rv,xmu2,y,d1x0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (127) with d2x0|d2x0
      ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,d2x0,high.eq,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,h.q.he.2,d2x0]
       ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,d3x0,hw,h.q.hv.2,wax0]
     ·exfalso;linarith only[d1x3,d1x1,hg,high.eq,hw,wax0]
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·linarith only[h.q.he.2,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,av,hg,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,wax1,d0x1,wax0]
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[h.b0,high.eq,h.so,h.q.hv.2,h.q.hc,h.q.he.2,d0x3,av,h.pay.pole.1,un,h.cz,wax1,wax2,wax3,hg,wax0]
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[h.so,av,h.q.hv.2,high.eq,h.q.hc,h.b0,hg,h.q.he.2,h.pay.pole.1,un,h.cz,h.q.hL,wax1,wax2,d0x2,wax0]
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[av,h.q.hv.2,high.w2,lm,g0x0,h.q.he.2,cm,high.eq,d1x0,d2x0,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
      ·exfalso;linarith only[d1x0,d2x4]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hv.2,d2x0,h.q.he.2,lm,high.eq,g0x0,cm,h.q.ha,ut,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
      ·linarith only[d2x0,high.w2,h.q.hi,high.eq,g0x0,cm,h.q.he.2,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d2x1,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[cm,h.q.ha,lm,g0x0,h.q.he.2,d1x1,d2x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,high.eq,wax0]
      ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
     ·linarith only[h.q.hi,cm,high.eq,lm,d1x1,g0x0,d1x2,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
     ·linarith only[d1x2,h.q.hi,d1x1,high.eq,g0x0,cm,lm,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·linarith only[h.q.hi,h.q.hv.2,h.q.he.2,g0x0,high.w5,cm,high.w2,ut,h.cz,h.q.hL,h.q.hX,y7,d0x1,wax0]
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,g0x0,high.w5,cm,high.w2,ut,h.cz,h.q.hL,h.q.hX,wax1,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,g0x1,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
theorem JoinG73p128x353aux:MixRules62 .aux 128 ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ 14654:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,h.cz,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x2,z0x3,d0x4,d0x3]
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
   ·linarith only[d0x1,h.pay.pole.1,ezr,h.q.hc,erz,un,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·exfalso;linarith only[kwz,d1x0,h.q.hv.1,ez,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d4x0,d3x0,d5x0]
        ·linarith only[d5x0,h.so,d1x0,d2x0,h.q.hc,h.b0,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.he.2,d0x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (32) with d6x0|d6x0
         ·linarith only[d6x0,d1x0,d2x0,h.q.hc,h.q.hK,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
         ·linarith only[d2x0,h.q.he.2,d6x0,ay,h.q.hc,d4x1,h.q.hi,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d5x0,d0x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·linarith only[d1x0,d7x0,h.q.hc,kz,d2x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
          ·rcases step53 e (0) with d8x0|d8x0
           ·linarith only[h.so,d8x0,d7x0,d2x0,h.q.hc,h.b0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
           ·exfalso;linarith only[d6x0,h.so,h.q.hv.1,d7x0,d8x0,h.b0,ez,d0x0]
         ·linarith only[d2x0,ez,d1x0,h.q.hi,h.q.hc,d6x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
       ·linarith only[ez,h.q.hi,h.so,d4x1,h.q.hc,h.b0,d4x2,d2x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
       ·linarith only[h.so,d4x1,h.q.hc,h.b0,d4x2,h.q.he.2,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d2x0,z0x0]
       ·linarith only[ez,h.q.hi,h.so,d4x1,h.q.hc,h.b0,d4x2,d2x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
       ·linarith only[h.q.he.2,d2x0,h.so,d4x1,h.q.hc,h.b0,d4x2,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
       ·linarith only[h.q.he.2,d2x0,h.so,d4x1,h.q.hc,h.b0,d4x2,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
      ·linarith only[h.q.he.2,d1x0,d3x1,h.q.hc,d3x4,d2x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,um,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,ut,h.q.hi,h.q.hc,h.b0,h.so,d2x0,ez,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
      ·rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,ve,d3x1,d4x0,z0x0]
       ·linarith only[ut,d4x0,h.q.hi,h.q.hc,d3x0,d2x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
   ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,kz,ut,h.q.he.2,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.q.hi,kz,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hK,d1x0,h.q.he.2,h.q.hi,h.so,h.q.hc,h.b0,h.q.hv.2,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d1x0,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
    ·rcases h.far1 hg more z0x0 with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (70) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (69) with d5x0|d5x0
        ·exfalso;linarith only[h.so,z0x0,h.q.he.2,h.q.ha,h.q.hv.2,h.b0,d5x0,d1x0,h.q.hv.1,hg]
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 k (57) with d8x0|d8x0
           ·rcases step53 k (56) with d9x0|d9x0
            ·exfalso;linarith only[z0x0,d9x0,h.so,h.q.hv.1,h.b0,ie,h.q.hv.2,d5x0]
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[hg,z0x0,d8x0,d10x0,h.q.ha,h.so,h.b0,h.q.hv.1,d1x0]
             ·linarith only[cm,z0x0,d10x0,ie,d6x0,h.q.he.2,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2,d9x0,d5x0]
           ·linarith only[cm,z0x0,h.q.hi,h.q.he.2,ut,d6x0,d8x0,d4x0,h.cz,h.q.hL,d2x0,z0x1,d0x2,d5x0]
          ·exfalso;linarith only[hg,z0x0,d7x2,h.q.hv.1,h.so,h.b0,h.q.he.2,d1x0,d3x0,h.q.hv.2]
         ·exfalso;linarith only[gr,d3x0,h.q.he.2,d6x0]
         ·exfalso;linarith only[gr,h.q.he.2,d3x0,d6x0]
         ·exfalso;linarith only[gr,h.q.he.2,d3x0,d6x0]
       ·exfalso;linarith only[d4x3,z0x0,h.q.he.2,d4x1,d1x0,d3x0,hg]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[cm,z0x0,h.q.he.2,ut,d4x0,h.b0,h.so,d5x0,h.cz,h.q.hL,d2x0,z0x1,d0x2,d3x0]
        ·rcases step53 k (59) with d6x0|d6x0
         ·exfalso;linarith only[d5x3,z0x0,d6x0,d5x0,h.q.hi,ie,d3x0]
         ·linarith only[h.q.hi,z0x0,h.q.hv.2,cm,d4x0,h.q.he.2,d6x0,ut,h.cz,h.q.hL,d2x0,z0x1,d0x2,d3x0]
       ·linarith only[av,z0x0,d4x1,d1x0,h.q.he.2,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,d2x0,z0x1,d0x2,d4x0]
       ·linarith only[d4x1,h.q.hv.2,h.so,d1x0,z0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,h.q.hL,d2x0,z0x1,d0x2,d4x0]
       ·linarith only[z0x0,h.q.hv.2,h.so,d4x1,d1x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,h.q.hL,d2x0,z0x1,d0x2,d4x0]
     ·linarith only[av,z0x0,cm,h.q.he.2,d1x0,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,d2x0]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d1x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
    ·rcases step53 r (129) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 k (64) with d5x0|d5x0
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·linarith only[her,h.b0,ef,d8x0,d4x0,cm,d3x0,d5x0,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
           ·linarith only[h.q.he.2,d3x0,hw,her,d8x0,d4x0,cm,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
          ·rcases step53 i (0) with d8x0|d8x0
           ·exfalso;linarith only[d7x0,h.q.hv.1,d1x0,d8x0,d5x0,h.b0,hg,h.so,ya,z0x0]
           ·linarith only[cm,d3x0,her,d8x0,d4x0,hw,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,h.q.he.2,z0x0]
         ·exfalso;linarith only[d1x0,d6x2,hw,hg,d2x0]
        ·linarith only[d3x0,her,h.q.hi,d4x0,h.q.he.2,cm,d5x0,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,d0x0]
       ·exfalso;linarith only[d4x0,gr,d2x0]
       ·exfalso;linarith only[gr,d2x0,d4x0]
       ·exfalso;linarith only[gr,d2x0,d4x0]
      ·exfalso;linarith only[d1x0,d3x3,d3x1,hg,d2x0,d0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[cm,h.q.he.2,d4x0,d3x0,h.b0,ef,d2x0,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
       ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.he.2,d2x0]
        ·rcases step53 k (66) with d6x0|d6x0
         ·exfalso;linarith only[ie,h.q.hi,d6x0,d4x3,d5x0,d4x0,z0x0]
         ·linarith only[h.q.he.2,cm,ie,d6x0,d3x0,d5x0,h.q.hi,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,d0x0]
      ·linarith only[d3x0,h.so,av,d3x1,h.q.hv.2,h.b0,h.q.he.2,d1x0,h.pay.pole.1,un,h.cz,d0x1,h.q.hX,z0x2,d0x2,d0x0]
      ·linarith only[d1x0,d3x1,h.q.hv.2,d0x0,h.so,h.b0,av,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,h.q.hX,z0x2,d0x2,d3x0]
      ·linarith only[av,d0x0,h.q.he.2,d3x1,d1x0,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.cz,d0x1,h.q.hX,z0x2,d0x2,d3x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,ut,cm,h.q.hi,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,d0x0,hX,wax1,d0x1,lmu2,hg]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,d0x0,hX,wax1,d0x1,lmu2,hg]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d0x0,wax1,d0x3,xmu2,d0x1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,hg,d0x0,wax1,d0x3,xmu2,d0x1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,wax1,xmu2,lmu2,d0x3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,hg,d2x0,wax1,d0x1,wax0,av,d0x3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,h.q.he.2,ut,h.cz,hg,wax1,d0x1,wax0,d2x0,d0x3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,cm,wax1,xmu2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,hg,wax1,d0x0,wax0,av,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,ut,h.cz,d0x1,hg,wax1,d0x0,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax3,wax2,hg,d0x1,d0x0,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax3,wax2,hg,d0x1,d0x0,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax3,d0x0,hg,d0x3,xmu2,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax3,d0x0,hg,d0x3,xmu2,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax3,d1x0,hg,xmu2,lmu2,d0x3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,wax3,d2x0,hg,wax1,wax0,av,d0x3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax3,hg,wax1,wax0,d2x0,d0x3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax3,cm,xmu2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,wax3,hg,d0x0,wax0,av,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,ut,h.cz,d0x1,wax3,hg,d0x0,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,wax1,d0x1,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,ut,h.cz,hg,d1x0,wax1,d0x1,d0x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,wax1,d0x3,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,ut,h.cz,hg,d1x0,wax1,d0x3,d0x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,d0x3,xmu2,lmu2,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,hg,d1x0,d0x3,xmu2,lmu2,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,cm,xmu2,wax3,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,hg,d0x0,wax3,wax0,av,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,ut,h.cz,d0x1,hg,d0x0,wax3,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax1,hg,wax0,d0x1,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax1,hg,wax0,d0x1,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax1,hg,wax0,d0x3,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax1,hg,wax0,d0x3,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,wax1,d0x3,wax0,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,h.cz,wax1,d0x3,wax0,hg,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,cm,xmu2,wax2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,rv,cm,xmu,wax2,lmu,av,d0x2]
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,g0x0,h.b0,h.q.he.2,ut,h.cz,wax1,cm,wax0,wax2,d3x0,d0x2]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,h.q.hv.2,d4x0,hk,g0x0,h.b0,h.q.he.2,ut,h.cz,wax1,cm,wax0,wax2,d5x0,d2x0,d0x2]
         ·rcases step53 k (0) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·linarith only[re,h.q.hv.1,d7x0,hk,g0x0,h.b0,h.so,ut,h.cz,wax1,cm,wax0,wax2,d6x0,d0x2]
           ·rcases step53 k (-1) with d8x0|d8x0
            ·exfalso;linarith only[hk,re,h.q.hv.2,ie,h.b0,d8x0,h.so,h.q.hv.1]
            ·linarith only[d8x0,re,ie,g0x0,hk,ut,h.cz,wax1,cm,wax0,wax2,d7x0,h.q.he.2,d0x2]
          ·linarith only[hk,re,d4x0,g0x0,h.q.hi,ut,h.cz,wax1,cm,wax0,wax2,d6x0,h.q.he.2,d0x2]
        ·have vr:=hv d4x0
         rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,ut,h.cz,wax1,cm,wax0,wax2,d5x0,d2x0,d0x2]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[vr,h.q.he.2,d6x0]
          ·rcases step53 k (2) with d7x0|d7x0
           ·exfalso;linarith only[d4x3,d6x0,d7x0,h.q.hi,ie,hk,d4x0]
           ·linarith only[d6x0,h.q.he.2,g0x0,hk,d4x0,h.q.hi,h.cz,wax1,cm,wax0,wax2,d7x0,ut,d0x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,h.cz,y,hX,xmu2,y2,lmu2,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.cz,y,rv,lmu2,xmu2,y2,av,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.cz,rv,y2,lmu,y,xmu,av,g0x0]
    ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,cm,ut,h.cz,y,y2,xmu2,d2x0,lmu2,d1x0,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,d2x0,h.q.hv.2,h.q.hi,y2,hk,h.b0,h.q.he.2,ut,h.cz,d2x1,d3x1,rv,xmu2,y,d1x0,g0x0]
      ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.so,d2x0,h.q.hv.2,h.q.hi,d3x1,y2,h.b0,h.q.he.2,ut,h.cz,d2x1,hk,d4x0,xmu2,y,d1x0,d3x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 k (-1) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.2,re,h.q.hv.1,h.b0,h.so,hk,d6x0,ie]
         ·rcases step53 i (0) with d7x0|d7x0
          ·rcases step53 k (0) with d8x0|d8x0
           ·linarith only[d2x0,re,h.q.hv.1,d7x0,d4x1,y2,h.b0,h.so,d8x0,ut,h.cz,d2x1,d3x1,xmu2,y,hk,d3x0]
           ·linarith only[hk,d2x0,re,d5x0,d4x1,y2,h.q.hi,ut,h.cz,d2x1,d8x0,d3x1,xmu2,y,h.q.he.2,d3x0]
          ·linarith only[d2x0,re,d6x0,d4x1,y2,h.q.he.2,hk,ut,h.cz,d2x1,d7x0,d3x1,xmu2,y,ie,d3x0]
        ·have vr:=hv d5x0
         rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[vr,h.q.he.2,d6x0]
         ·rcases step53 k (2) with d7x0|d7x0
          ·exfalso;linarith only[d5x3,d6x0,d7x0,h.q.hi,ie,hk,d5x0]
          ·linarith only[d2x0,d6x0,h.q.he.2,d4x1,y2,hk,d5x0,h.q.hi,h.cz,d2x1,d7x0,d3x1,xmu2,y,ut,d3x0]
      ·linarith only[h.so,d2x0,h.q.hv.2,h.q.hi,d3x1,y2,h.b0,h.q.he.2,ut,h.cz,d2x1,hk,rv,xmu2,y,d1x0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (127) with d2x0|d2x0
      ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,d2x0,high.eq,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,h.q.he.2,d2x0]
       ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,d3x0,hw,h.q.hv.2,wax0]
     ·exfalso;linarith only[d1x3,d1x1,hg,high.eq,hw,wax0]
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·linarith only[h.q.he.2,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,av,hg,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,wax1,d0x1,wax0]
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[h.b0,high.eq,h.so,h.q.hv.2,h.q.hc,h.q.he.2,d0x3,av,h.pay.pole.1,un,h.cz,wax1,wax2,wax3,hg,wax0]
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[h.so,av,h.q.hv.2,high.eq,h.q.hc,h.b0,hg,h.q.he.2,h.pay.pole.1,un,h.cz,h.q.hL,wax1,wax2,d0x2,wax0]
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[av,h.q.hv.2,high.w2,lm,g0x0,h.q.he.2,cm,high.eq,d1x0,d2x0,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
      ·exfalso;linarith only[d1x0,d2x4]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hv.2,d2x0,h.q.ha,lm,high.eq,g0x0,cm,h.q.he.2,ut,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
      ·linarith only[d2x0,high.w2,h.q.hi,high.eq,g0x0,cm,h.q.he.2,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d2x1,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[cm,h.q.ha,lm,g0x0,h.q.he.2,d1x1,d2x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,high.eq,wax0]
      ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
     ·linarith only[h.q.he.2,cm,high.eq,lm,d1x1,g0x0,d1x2,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
     ·linarith only[d1x2,h.q.he.2,d1x1,high.eq,g0x0,cm,lm,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·linarith only[h.q.hi,h.q.hv.2,h.q.he.2,g0x0,high.w5,cm,high.w2,ut,h.cz,h.q.hL,h.q.hX,y7,d0x1,wax0]
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,g0x0,high.w5,cm,high.w2,ut,h.cz,h.q.hL,h.q.hX,wax1,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,g0x1,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
