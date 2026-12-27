import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section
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
theorem G32Psi73psidx199a0n0sb:JRulesB72 .d .psi 32 ⟨252900877832491084316772912384,249183397749545406349107223488,-303315981219392908547689716096,93317197810486051936406521560,153751004296356962464006989480,-247068202106843014400413511040,-48554788632850584598731440040,0,3540296542947641661149092123,152546153221209221201929000320,3983946707302903676137317120,-49799333841286295951716464000,-95353116623355293992902566670,3451056785449803787339402268,9712854669490296038081580780,0,1148131620740520575924985942⟩ 7694752226454904109541895012 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 32≤z ∨ 4*(k-r+w)≤ -3*32 ∨ (4*(k-r+w)= -2*32 ∧ 4*32≤yJ ∧ -4*32≤yW) ∨ (4*(k-r+w)= -32 ∧ 2*32≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[d1x0,z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.q.hv.1,h.cz,z0x1,z0x3,d0x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,h.cz,z0x1,z0x3,d0x3,d1x0]
   ·linarith only[bone,z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.q.hv.1,z0x1,z0x3,d0x4,bzero,d0x3]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d3x1,h.pay.pos,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,d2x0,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·linarith only[d3x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d3x2,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d4x0,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.he.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[h.limit,h.q.hv.2,h.q.hv.1,h.q.hc,h.bi,ezr,erz,d4x1,d1x0,h.q.hr,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.bi,h.q.he.1,d3x2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.bi,h.q.he.1,erz,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.bi,h.q.he.1,erz,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,h.q.hr,h.q.hv.1,d2x0,h.q.hc,h.bi,ezr,erz,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.limit,h.q.hr,ut,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d2x0,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[h.limit,d6x1,h.q.hv.2,re,h.q.hc,h.bi,erz,h.q.hv.1,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·linarith only[d3x3,d5x0,re,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.1,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[erz,h.q.hr,h.q.hv.1,d2x0,h.q.hc,h.bi,ezr,d3x3,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[erz,h.q.hv.1,d3x3,h.q.hr,h.q.hc,h.bi,ezr,d2x0,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.1,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d3x3,d4x0,ez,d2x0,h.q.hc,h.bi,h.q.hv.2,d3x2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,h.bi,erz,d3x2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,re,d7x0,h.q.hc,h.bi,ezr,d5x0,d2x0,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
          ·linarith only[h.limit,d7x0,h.q.he.1,h.q.hv.1,h.q.hc,h.bi,d1x0,h.q.hr,erz,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d3x3,d7x0,d2x0,erz,h.q.hv.1,h.q.hc,h.bi,ezr,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
          ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,d7x1,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d2x0,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x0,hz.hw,ez,h.q.hv.1,h.q.hc,h.bi,erz,h.limit,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,d1x0,un,h.q.hc,h.bi,h.q.hv.1,d2x0,ezr,h.q.hr,h.cz,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x0,hz.hw,h.q.hv.1,h.q.hc,h.bi,erz,h.limit,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,ez,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exfalso;linarith only[vw,h.q.he.1,d2x0,d5x0,vr,d3x2,h.q.hv.2,z0x0]
       ·linarith only[d3x3,ez,h.q.hv.2,d2x0,h.q.hc,h.bi,erz,d4x0,d3x2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,d7x0,d5x0,h.q.hc,h.bi,d1x0,re,d2x0,ezr,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
          ·linarith only[h.limit,d7x0,ut,h.q.hc,h.bi,d1x0,h.q.hr,erz,h.q.hv.1,h.q.he.1,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d3x3,erz,h.q.hr,re,h.q.hc,h.bi,ezr,d2x0,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x1,h.q.hr,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
         ·linarith only[d3x3,d6x0,ez,h.q.hc,h.bi,erz,h.q.hv.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d2x0,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[h.limit,d7x0,ez,h.q.hc,h.bi,erz,h.q.hv.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d2x0,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[h.limit,d7x0,ez,h.q.hc,h.bi,erz,h.q.hv.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exfalso;linarith only[h.q.he.1,d2x0,d5x0,vr,vw,d3x2,h.q.hv.2,z0x0]
       ·linarith only[d3x3,ez,h.q.hv.2,d2x0,h.q.hc,h.bi,erz,d4x0,d3x2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[d2x0,h.limit,ez,ezr,d1x0,h.q.hc,h.bi,d3x1,un,h.q.he.2,h.cz,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·linarith only[d3x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d3x2,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d4x0,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.he.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.limit,d4x1,d1x0,h.q.hr,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.bi,h.q.he.1,d3x2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[d4x0,d1x0,ezr,h.limit,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,erz,h.q.hr,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d5x0,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.hr,ez,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d3x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[h.limit,d6x1,erz,ez,h.q.hc,h.bi,h.q.he.1,h.q.hr,h.q.hv.1,d1x0,h.cz,h.q.hL,z0x1,d0x1,ut,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.he.1,erz,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,ezr,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,ut,h.limit,h.q.hv.1,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.he.1,d3x3,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,erz,h.q.hc,h.bi,h.q.hi,d1x0,h.q.he.2,re,h.cz,h.q.hL,z0x1,d0x1,ezr,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,h.bi,erz,d3x2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,hz.hw,ut,h.q.he.1,h.q.hc,h.bi,d4x0,h.q.hr,d1x0,erz,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d5x0,d4x1,h.q.hr,d4x0,erz,h.q.hc,h.bi,ezr,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
        ·linarith only[h.q.hv.2,d5x1,h.limit,h.q.hr,erz,h.q.hc,h.bi,ezr,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,ez,h.q.hv.1,h.q.hc,h.bi,erz,h.limit,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,d1x0,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,erz,ezr,h.q.hr,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.q.hv.1,h.q.hc,h.bi,erz,h.limit,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,ez,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,hz.hw,ut,h.q.he.1,h.q.hc,h.bi,d4x0,h.q.hr,d1x0,erz,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d3x3,d4x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d3x3,d4x0,ez,h.q.hc,h.bi,erz,h.q.hv.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hc,h.bi,erz,h.q.hv.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hc,h.bi,erz,h.q.hv.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
    ·linarith only[d1x2,hz.hw,re,az,ez,h.q.hc,h.bi,bone,ezr,h.pay.pos,erz,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,z0x0]
   ·linarith only[d0x1,h.q.hr,ezr,erz,h.pay.floor,h.q.hc,h.bi,av,re,bone,h.q.hv.1,h.pay.pos,h.q.hL,z0x1,d0x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,h.bi,d1x0,h.q.hv.2,h.pay.pos,um,bone,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.1,bone,ezr,h.cz,h.q.hL,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[d1x0,h.q.hr,ez,az,hz.hw,h.q.hc,h.bi,erz,h.q.hv.1,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
     ·linarith only[d2x2,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.1,bone,h.cz,h.q.hL,z0x1,d0x1,ezr,d1x0,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,erz,um,bone,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases cashZ with d1x0|d1x0|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[d1x0,h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,uk,h.pay.pos,bone,h.q.hL,z0x1,d0x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exfalso;linarith only[d2x0,h.q.hv.1,kwz,ez,z0x0]
     ·linarith only[h.so,uv,d2x0,ez,h.q.hc,h.b0,h.q.hi,h.pay.pos,bone,h.cz,h.q.hL,z0x1,d0x2,uk,z0x0,bzero]
    ·exfalso;linarith only[d1x0,z0x0]
   ·linarith only[d0x1,h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,uk,h.pay.pos,bone,h.q.hL,z0x1,d0x2,bzero,z0x0]
   ·rcases cashZ with d1x0|d1x0|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exfalso;linarith only[kwz,d2x0,h.q.hv.1,ez,d0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·rcases splitMultiple53 hb0 (by decide) (-3) with d6x0|d6x0
         ·linarith only[h.q.he.2,d1x0,d5x0,h.q.hc,h.bi,h.q.hi,h.q.hK,h.pay.pos,ut,d3x0,kwz,h.q.hL,z0x1,d0x1,bzero,d6x0]
         ·rcases h.zeros60 with ⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
          ·exfalso;linarith only[d7x0,d5x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·linarith only[d5x0,ay,d1x0,d3x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,d7x1,ut,d2x0,h.q.hL,z0x1,d0x1,d8x0,bzero,d6x0]
           ·rcases step53 k (0) with d9x0|d9x0
            ·linarith only[h.so,d9x0,d1x0,h.q.hv.1,h.q.hc,h.b0,d2x0,ez,h.pay.pos,d5x0,ut,h.q.hL,z0x1,d0x1,bzero,d6x0]
            ·linarith only[ez,d1x0,h.q.hi,h.q.hc,h.bi,d9x0,d3x0,h.pay.pos,d5x0,ut,d2x0,h.q.hL,z0x1,d0x1,bzero,d0x0]
          ·linarith only[h.q.hi,h.q.he.2,d1x0,h.q.hc,h.b0,d7x2,h.so,h.pay.pos,d5x0,ut,d7x1,h.q.hL,z0x1,d0x1,d3x0,bzero,d0x0]
          ·linarith only[d7x3,h.so,ez,d1x0,h.q.hc,h.b0,d7x2,h.q.he.2,d5x0,ut,d7x1,h.q.hL,z0x1,d0x1,h.q.hi,bzero,d0x0]
          ·linarith only[h.q.hi,h.q.he.2,d1x0,h.q.hc,h.b0,d7x2,h.so,h.pay.pos,d5x0,ut,d7x1,h.q.hL,z0x1,d0x1,d3x0,bzero,d0x0]
          ·linarith only[h.q.he.2,h.so,d1x0,h.q.hc,h.b0,d7x3,h.q.hi,d7x2,d5x0,ut,d7x1,h.q.hL,z0x1,d0x1,ez,bzero,d0x0]
          ·linarith only[h.q.he.2,h.so,d7x2,d1x0,h.q.hc,h.b0,d7x3,ez,d5x0,ut,d7x1,h.q.hL,z0x1,d0x1,h.q.hi,bzero,d0x0]
        ·linarith only[d5x0,d2x0,d1x0,d3x0,h.q.hc,h.bi,av,d5x2,h.q.he.2,d4x0,uk,h.q.hL,z0x1,d0x1,ez,bzero,d0x0]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with d5x0|d5x0
        ·linarith only[d4x0,bone,h.q.he.2,d1x0,h.q.hc,h.bi,uk,h.pay.pos,h.q.hi,d3x0,kwz,h.q.hL,z0x1,d0x1,h.q.hK,d5x0]
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 k (0) with d7x0|d7x0
          ·linarith only[d7x0,d6x0,d1x0,ez,h.q.hc,h.b0,d4x0,d5x0,h.pay.pos,bone,h.so,d2x0,h.q.hL,z0x1,d0x1,h.q.hv.1]
          ·linarith only[d6x0,d1x0,h.q.he.2,h.q.hc,h.bi,d7x0,d4x0,h.pay.pos,h.q.hi,bone,d2x0,h.q.hL,z0x1,d0x1,d3x0,d0x0]
         ·linarith only[d4x0,h.q.he.2,d2x0,d1x0,um,h.q.hc,h.bi,d6x4,h.pay.pos,d3x0,h.q.hL,z0x1,d0x1,bone,h.q.hi,d0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[ut,ez,d1x0,h.q.hi,h.q.hc,h.bi,kz,h.pay.pos,d3x4,d3x0,d2x0,h.q.hL,z0x1,d0x1,bzero,d0x0]
    ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,bone,h.cz,h.q.hL,z0x1,d0x1,kz,bzero,d1x0]
    ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,bone,h.cz,h.q.hL,z0x1,d1x2,kz,d0x0,bzero]
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[uk,d1x0,h.q.he.2,h.q.hi,h.so,h.q.hc,h.b0,h.q.hv.2,h.pay.pos,bone,h.cz,h.q.hL,z0x1,d0x1,h.q.hK,bzero,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,h.q.hL,z0x1,d0x1,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x2,h.q.hv.1,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.so,z0x0,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.he.2,d2x0,h.pay.pos,bone,h.cz,h.q.hL,z0x1,d0x2,um,bzero,hg]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases step53 k (14) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exfalso;linarith only[h.so,z0x0,d4x0,h.q.ha,d5x0,h.b0,h.q.hv.1,d2x0,hg]
        ·linarith only[z0x0,h.so,h.q.he.2,h.q.ha,d5x0,h.q.hc,h.b0,h.q.hv.1,d2x0,h.pay.pos,av,d3x0,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
       ·linarith only[d4x0,z0x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,av,d2x0,h.pay.pos,d3x0,d1x0,h.cz,h.q.hL,z0x1,d0x2,h.so,bzero,hg]
      ·rcases step53 k (14) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exfalso;linarith only[z0x0,d4x0,h.q.ha,h.b0,h.q.hv.1,d2x0,d5x0,h.so,hg]
        ·linarith only[av,z0x0,h.so,d3x0,h.q.ha,d5x0,h.q.hc,h.b0,h.q.hv.1,d2x0,h.pay.pos,bone,h.q.he.2,h.cz,h.q.hL,z0x1,d0x2,hg]
       ·linarith only[d4x0,z0x0,h.q.he.2,d3x0,h.q.ha,av,h.q.hc,h.bi,d1x0,d2x0,h.pay.pos,h.q.hi,bone,h.cz,h.q.hL,z0x1,d0x2,hg]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.so,z0x0,h.q.hv.2,ut,h.q.hc,h.b0,h.q.he.2,d2x0,h.pay.pos,uv,d1x4,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
     ·linarith only[h.so,z0x0,h.q.he.2,h.q.hi,ut,h.q.hc,h.b0,d1x1,d2x0,h.pay.pos,d1x0,d1x4,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d2x0,h.q.he.2,d1x0,h.q.hc,h.b0,hg,h.q.hv.2,bone,h.cz,d0x1,z0x2,d0x2,um,bzero,z0x0]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·linarith only[h.pay.pos,her,d2x0,z0x0,d4x0,h.q.hi,ef,h.b0,d1x0,cm,d3x0,av,h.cz,d0x1,z0x2,d0x2,bzero,h.so]
       ·rcases splitGap53 h.q.hp (by decide) (16) with d5x0|d5x0
        ·exfalso;linarith only[d2x0,d4x2,hw,hg,h.q.he.2,d5x0]
        ·linarith only[cm,d2x0,h.q.he.2,d4x2,d5x0,h.so,h.b0,d1x0,h.q.hi,um,d3x0,h.cz,d0x1,z0x2,d0x2,h.pay.pos,bzero,d0x0]
      ·linarith only[d3x0,her,d2x0,z0x0,h.q.ha,h.q.hi,ef,h.b0,d1x0,cm,bone,h.pay.pos,av,h.cz,d0x1,z0x2,d0x2,h.so]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d2x0,h.q.he.2,h.q.hc,h.b0,ut,hg,h.q.hv.2,uv,d1x4,h.cz,d0x1,z0x2,d0x2,bzero,z0x0]
     ·linarith only[ut,h.so,d2x0,h.pay.pos,d1x1,h.q.hi,h.q.hc,h.b0,d0x0,hg,d1x0,d1x4,h.cz,d0x1,z0x2,d0x2,bzero,h.q.he.2]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,h.pay.pos,gr,h.bi,av,cm,h.q.hi,uv,bone,h.cz,h.q.hL,z0x2,d0x1,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,h.pay.pos,gr,h.bi,bone,cm,uv,h.q.hi,h.cz,h.q.hL,z0x2,d0x1,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,h.pay.pos,gr,h.bi,uv,cm,h.q.hi,bone,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.hi,h.so,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,h.cz,d0x0,wax1,d0x1,lmu,bzero,hg]
    ·have d2x0:=d1x0
     linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,d0x0,wax1,d0x1,lmu,h.q.hv.1,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.hi,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax3,d0x0,hg,d0x3,d2x0,bzero,wax1]
    ·have d2x0:=d1x0
     linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,wax3,d0x0,hg,d0x3,h.q.hv.1,d2x0,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,h.cz,hg,d1x0,d0x3,lmu,bzero,wax3]
    ·have d2x0:=d1x0
     linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,hg,d1x0,d0x3,lmu,h.q.hv.1,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hi,h.so,rv,d1x0,g0x0,h.b0,h.q.he.2,un,h.pay.pos,av,bone,h.cz,re,cm,d0x2,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
      ·linarith only[uk,hk,d5x0,g0x0,h.bi,h.q.hK,h.q.hi,h.pay.pos,d6x0,h.cz,d0x2,wax0,h.q.hr,ue,cm,bzero,wax2]
      ·linarith only[hk,h.q.hs,h.q.he.1,d6x0,d5x0,g0x0,h.bi,h.q.hi,h.pay.pos,bone,ur,h.cz,d0x2,wax0,re,cm,wax2]
     ·have vr:=hv d5x0
      linarith only[h.so,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,d5x4,h.cz,d0x2,wax0,rv,d5x0,cm,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hv.1,h.b0,h.q.he.2,cm,h.pay.pos,av,bone,h.cz,y2,y,hL,lmu3,d2x0,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.ha,d0x0,h.so,h.b0,h.q.hv.1,h.q.he.2,lmu,bone,h.cz,y,h.q.hi,lmu3,h.pay.pos,y2,av,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,re,d1x0,h.q.hv.1,d0x0,h.so,h.b0,un,h.q.he.2,bone,h.cz,y2,lmu3,h.q.hi,y,h.pay.pos,av,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,h.q.hi,d1x0,rv,d0x0,h.so,h.b0,un,h.q.he.2,bone,h.cz,y2,re,y,h.pay.pos,d2x0,av,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d0x0,h.q.ha,d1x0,h.so,h.b0,h.q.hv.1,h.q.he.2,lmu3,bone,h.cz,h.q.hi,lmu2,y,y2,d2x0,av,h.pay.pos,bzero,g0x0]
     ·linarith only[cm,hk,d0x0,h.q.ha,d1x0,h.so,h.b0,h.q.hv.1,h.q.he.2,lmu3,bone,h.cz,y,h.q.hi,lmu2,h.pay.pos,y2,av,d2x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,re,h.q.hv.1,d2x0,h.so,h.b0,un,h.q.he.2,bone,h.cz,y2,lmu,h.q.hi,y,h.pay.pos,av,d1x0,bzero,g0x0]
     ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.he.2,h.b0,cm,h.pay.pos,ue,bone,h.cz,y2,rv,y,lmu3,d2x0,uv,d1x0,bzero,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*32 ∨ 4*(k-r+w)=3*32 ∧ -3*32≤yW ∨ 4*32≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases step53 r (31) with d2x0|d2x0
     ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,h.b0,hg,d2x0,h.q.hv.2,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[h.b0,h.so,d1x0,cm,d2x0,g0x0,h.q.he.2,h.q.hv.1,h.pay.pos,d3x0,hw,h.cz,wax1,wax2,d0x2,bzero,wax0]
      ·exfalso;linarith only[h.so,h.b0,h.q.hv.2,d3x2,high.eq,hg,h.q.hv.1,hw,wax0]
    ·rcases step53 r (31) with d2x0|d2x0
     ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.ha,h.b0,hg,h.q.hv.2,h.so,d2x0,wax0]
     ·linarith only[d1x0,h.b0,bone,av,cm,d2x0,g0x0,h.q.he.2,h.q.hv.1,h.pay.pos,hw,h.cz,wax1,wax2,d0x2,high.eq,h.so,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases fresh73 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,wax0]
    ·obtain ⟨d2x0,d2x1⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·exfalso;linarith only[d4x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,wax0]
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.pay.pos,la,high.eq,d6x0,d5x0,d4x0,h.q.hc,h.b0,h.so,hg,av,d3x0,h.cz,h.q.hL,wax1,d1x1,wax0,bzero]
        ·linarith only[h.q.he.2,h.so,high.eq,h.pay.pos,d6x1,h.q.hi,h.q.hc,h.b0,d6x0,hg,d5x0,d3x0,h.cz,h.q.hL,wax1,d1x1,wax0,bzero]
       ·linarith only[h.pay.pos,h.so,high.eq,h.q.hi,d5x2,h.b0,h.q.hc,wax0,h.q.he.2,uv,h.q.hv.1,d3x0,h.cz,h.q.hL,wax1,d1x1,hg,bzero]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.q.he.2,h.q.ha,h.so,h.b0,hg,h.q.hv.2,d4x0,wax0,h.q.hv.1]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[d3x0,la,high.eq,d5x0,h.q.ha,d4x0,h.q.hc,h.b0,bone,h.so,hg,av,h.pay.pos,h.cz,h.q.hL,wax1,d1x1,wax0]
       ·exfalso;linarith only[d3x0,d5x4,un]
    ·exfalso;linarith only[wax0,d1x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[av,high.eq,h.b0,h.so,la,h.q.hv.2,h.q.hc,h.q.he.2,h.pay.pos,hg,bone,h.q.hv.1,h.cz,wax1,wax3,d0x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d2x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 k (20) with d5x0|d5x0
        ·linarith only[ie,h.q.hv.1,d5x0,h.b0,g0x0,h.so,h.pay.pos,cm,d2x0,d3x0,d1x0,h.cz,h.q.hL,wax2,d0x2,bzero,wax0]
        ·rcases step53 r (22) with d6x0|d6x0
         ·exfalso;linarith only[hg,high.eq,d5x0,h.q.ha,d6x0,wax0]
         ·linarith only[h.q.hi,d2x0,d3x0,d6x0,g0x0,h.b0,d4x0,cm,h.pay.pos,h.so,d1x0,h.cz,h.q.hL,wax2,d0x2,bzero,wax0]
       ·linarith only[high.eq,h.so,h.pay.pos,d4x1,d4x0,h.q.hc,h.q.hi,h.b0,hg,h.q.he.2,d3x0,d1x0,h.cz,h.q.hL,wax2,d0x2,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
       ·exfalso;linarith only[h.so,high.eq,h.b0,h.q.he.2,d3x2,d4x0,h.q.hv.1,hg,h.q.hv.2,wax0]
       ·linarith only[h.so,d4x0,high.eq,d3x2,g0x0,h.b0,uv,h.pay.pos,h.q.hi,h.q.hv.1,d1x0,h.cz,h.q.hL,wax2,d0x2,cm,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exfalso;linarith only[d2x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,h.q.hv.2,h.q.hv.1,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (20) with d4x0|d4x0
       ·linarith only[ie,high.eq,bone,d4x0,h.b0,g0x0,d1x0,h.pay.pos,cm,d2x0,av,h.so,h.cz,h.q.hL,wax2,d0x2,h.q.hv.1,wax0]
       ·rcases step53 r (22) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,d4x0,h.q.ha,hg,d5x0,wax0]
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·linarith only[d1x0,h.q.hi,d2x0,h.so,d5x0,g0x0,h.b0,d3x0,cm,h.pay.pos,d6x0,bone,h.cz,h.q.hL,wax2,d0x2,wax0]
         ·linarith only[d1x0,high.eq,h.q.hi,h.so,d6x2,h.q.hv.1,h.q.hc,h.b0,h.pay.pos,hg,um,h.cz,h.q.hL,wax2,d0x2,bone,h.q.he.2,wax0]
      ·exfalso;linarith only[d1x0,d3x4,un]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,high.w2,h.q.hv.2,d1x0,lm,g0x0,h.bi,ie,bone,h.pay.pos,cm,av,h.cz,wax1,wax2,d0x2,high.eq,wax0]
     ·rcases step53 p (53) with d3x0|d3x0
      ·linarith only[d2x3,h.q.hv.1,h.q.hv.2,d2x1,h.q.he.2,high.eq,g0x0,h.bi,cm,d2x0,ut,h.cz,wax1,wax2,d0x2,d3x0,bzero,wax0]
      ·rcases step53 b (0) with d4x0|d4x0
       ·linarith only[d2x3,av,lm,d1x0,high.eq,g0x0,d4x0,cm,d3x0,d2x2,d2x0,un,h.cz,wax1,wax2,d0x2,bzero,wax0]
       ·linarith only[lm,h.bi,h.q.hv.2,d4x0,h.q.ha,high.eq,g0x0,cm,d3x0,h.q.he.2,av,d2x0,h.cz,wax1,wax2,d0x2,bzero,wax0]
     ·linarith only[d2x3,high.eq,cm,h.q.ha,g0x0,h.bi,h.q.he.2,d2x1,lm,d2x0,ut,h.cz,wax1,wax2,d0x2,d1x0,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,d2x1,high.eq,ie,g0x0,h.bi,lm,cm,h.q.he.2,d2x0,ut,h.cz,wax1,wax2,d0x2,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,cm,h.q.he.2,high.eq,g0x0,h.bi,ie,d2x1,lm,d2x0,ut,h.cz,wax1,wax2,d0x2,bzero,wax0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d2x0,d1x4]
     ·linarith only[d2x3,d1x0,high.w2,h.q.hi,high.eq,g0x0,h.bi,cm,h.q.he.2,uv,d1x4,h.cz,wax1,wax2,d0x2,d1x1,bzero,wax0]
     ·exfalso;linarith only[high.w2,h.q.hi,d1x0,h.q.he.2,d2x2,d1x1]
     ·exfalso;linarith only[d1x0,ie,d2x1,high.w2,d1x1]
     ·exfalso;linarith only[d1x0,d2x1,ie,high.w2,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,high.w2,h.q.hv.2,h.pay.floor,ie,g0x0,h.bi,lm,cm,bone,av,h.cz,h.q.hL,y7,d0x1,uv,high.eq,wax0]
     ·linarith only[d1x3,h.q.hv.1,h.q.he.2,high.eq,lm,d1x1,g0x0,h.bi,cm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,high.w2,bzero,wax0]
     ·linarith only[d1x3,h.q.hv.2,cm,high.w5,high.w2,g0x0,h.bi,h.q.he.2,ut,uv,d1x0,h.cz,h.q.hL,y7,d0x1,high.eq,bzero,wax0]
     ·linarith only[d1x3,h.q.hv.1,cm,high.eq,ie,d1x1,g0x0,h.bi,h.q.he.2,lm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,bzero,wax0]
     ·linarith only[d1x3,cm,h.q.he.2,d1x1,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,ie,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[ge8,h.pay.floor,h.q.he.2,lm,bone,high.eq,g0x0,h.bi,av,cm,high.w2,h.q.hv.2,h.cz,h.q.hL,wax1,d0x1,uv,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,high.eq,la,g0x1,h.q.ha,d1x0,h.b0,h.q.he.2,h.so,h.pay.pos,av,bone,h.cz,h.q.hL,y,y2,bzero,g0x0]
    ·linarith only[la,h.q.hv.2,h.q.hv.1,g0x1,high.eq,h.so,h.b0,h.pay.pos,g0x0,h.q.he.2,av,bone,h.cz,d1x1,y,y2,bzero,d1x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.mains60 high with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.2,h.q.ha,d4x0,g0x0,lm,h.q.hv.1]
       ·rcases step53 r (42) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,d3x1,h.q.ha,d4x0,d5x0,g0x0]
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[d3x3,high.eq,d5x0,g0x1,d3x1,g0x0,h.q.hi,h.bi,d6x0,ie,d2x0,ut,h.cz,h.q.hL,y,y2,bzero,d1x0]
         ·rcases step53 k (45) with d7x0|d7x0
          ·linarith only[high.eq,d5x0,g0x1,h.q.hv.2,d6x0,d7x0,h.bi,g0x0,d3x2,h.pay.pos,d2x0,ut,h.cz,h.q.hL,y,y2,bzero,d1x0]
          ·linarith only[d3x3,high.eq,h.q.ha,g0x1,h.q.hi,g0x0,d0x0,h.bi,d7x0,h.q.he.2,d2x0,ut,h.cz,h.q.hL,y,y2,bzero,d3x2]
      ·rcases step53 b (0) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·rcases step53 k (45) with d6x0|d6x0
         ·exfalso;linarith only[high.eq,g0x0,lm,d5x0,d0x0,d3x1,d6x0,d1x0]
         ·rcases step53 r (42) with d7x0|d7x0
          ·exfalso;linarith only[g0x0,d3x1,high.w2,lm,high.eq,h.q.ha,d7x0,d5x0]
          ·rcases step53 p (29) with d8x0|d8x0
           ·rcases step53 a (0) with d9x0|d9x0
            ·exfalso;linarith only[d3x3,g0x0,d0x0,d9x0,high.eq,d6x0,d7x0,h.q.he.2,d8x0,d5x0]
            ·linarith only[d3x3,g0x1,g0x0,d9x0,high.eq,d6x0,h.bi,d0x0,h.q.he.2,lm,d2x0,ut,h.cz,h.q.hL,y,y2,h.q.hi,bzero]
           ·rcases step53 w (85) with d9x0|d9x0
            ·linarith only[d3x3,g0x1,g0x0,h.q.ha,d9x0,high.eq,h.bi,d0x0,h.q.hi,d6x0,av,d2x0,h.cz,h.q.hL,y,y2,bzero,h.q.he.2]
            ·linarith only[d6x0,g0x1,g0x0,h.q.hi,high.eq,d8x0,h.bi,d0x0,h.q.he.2,d9x0,d2x0,ut,h.cz,h.q.hL,y,y2,bzero,lm]
        ·exfalso;linarith only[d5x0,d0x0,h.q.he.2,d3x1]
       ·exfalso;linarith only[h.bi,h.q.he.2,d0x0,d4x0,d3x1]
      ·linarith only[d3x3,h.q.hv.1,g0x0,h.q.hv.2,ie,lm,h.bi,g0x1,high.eq,d2x0,ut,h.cz,h.q.hL,y,y2,d3x1,bzero,d1x0]
      ·linarith only[d3x3,g0x1,high.eq,g0x0,lm,h.q.hv.1,h.bi,ie,d3x1,h.q.he.2,d2x0,ut,h.cz,h.q.hL,y,y2,bzero,d1x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[d2x2,g0x1,bone,ie,high.eq,d0x0,h.bi,g0x0,d3x1,lm,high.w2,av,h.cz,h.q.hL,y,y2,d2x0,d1x0]
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[high.eq,d0x0,g0x1,h.q.hi,d0x1,d1x0,h.b0,h.so,ut,h.pay.pos,d0x4,h.q.he.2,h.cz,h.q.hL,y,y2,bzero,g0x0]
    ·linarith only[h.so,h.q.he.2,h.pay.pos,g0x1,high.eq,d0x1,ut,h.b0,g0x0,h.q.hi,d0x0,d0x4,h.cz,d1x1,y,y2,bzero,d1x0]
    ·linarith only[d1x0,h.pay.floor,h.q.hv.2,g0x1,high.eq,h.bi,h.q.he.2,g0x0,high.w2,uv,d0x4,h.cz,h.q.hL,y,y2,d0x1,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,la,d0x0,h.q.ha,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,av,bone,h.cz,h.q.hL,y,y2,bzero,g0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[h.pay.pos,g0x0,lm,d2x0,d1x0,high.eq,la,h.b0,h.q.he.2,cm,av,d3x0,h.cz,d0x1,y,y2,bzero,d0x0]
      ·linarith only[d3x0,g0x0,lm,d1x0,h.q.ha,high.eq,la,h.b0,bone,cm,av,h.pay.pos,h.cz,d0x1,y,y2,h.q.he.2,d0x0]
     ·linarith only[g0x1,h.q.hi,d2x2,high.eq,h.so,h.pay.pos,h.q.hv.1,g0x0,h.b0,bone,um,h.cz,d0x1,y,y2,h.q.he.2,bzero,d0x0]
    ·linarith only[ut,g0x0,h.q.hi,h.pay.pos,high.eq,high.w2,h.bi,h.q.he.2,cm,d1x0,d1x4,h.cz,d0x1,y,y2,d1x1,bzero,d0x0]
   ·linarith only[d0x0,g0x0,uv,lm,h.q.he.2,high.eq,h.pay.floor,h.bi,av,cm,high.w2,bone,h.cz,h.q.hL,y,y2,h.q.hv.2,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[av,high.eq,la,h.q.hi,g0x1,lm,h.b0,h.q.he.2,h.so,h.pay.pos,d1x0,d0x0,h.cz,h.q.hL,y,y2,bzero,g0x0]
    ·linarith only[av,high.eq,la,d1x0,high.w2,g0x1,lm,h.b0,h.q.he.2,d0x0,h.pay.pos,bone,un,h.cz,h.q.hL,y,y2,g0x0]
   ·linarith only[la,high.eq,h.q.he.2,h.q.hi,high.w2,g0x1,h.b0,d0x0,ut,h.pay.pos,d0x4,h.cz,h.q.hL,y,y2,av,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G32Psi73skipdx253a0n0sb:JRulesB72 .d .skip 32 ⟨19779792746827712,19779792746827712,-31779240162999296,4938044940671904,13882016473216096,-18820061413888000,-5084922728576096,0,1563099981541322,16082249907073792,439854687232000,-4398546872320000,-6210408175518208,0,248365466077728,161238271749552,516510402951426⟩ 0 42318934697903:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d1x0,h.q.hv.1,z0x1,z0x2,z0x3,d0x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,z0x3,d0x3,d1x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d1x0,h.q.hv.1,z0x1,z0x2,z0x3,d0x4,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d1x0,z0x1,z0x2,z0x3,d0x4]
  ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d3x1,h.pay.pos,d1x0,ut,h.q.hL,h.q.hX,z0x1,d2x0,d0x1,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·linarith only[d3x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d3x2,d1x0,un,h.q.hL,h.q.hX,z0x1,d4x0,d0x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
       ·linarith only[h.limit,h.q.hv.2,h.q.hv.1,h.q.hc,ezr,erz,d4x1,d1x0,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,erz,ezr,h.limit,h.q.hc,h.q.he.1,h.q.hv.1,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
       ·linarith only[d4x0,erz,ezr,h.limit,h.q.hc,h.q.he.1,h.q.hv.1,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d1x0]
         ·exfalso;linarith only[d3x1,d6x0]
         ·linarith only[d3x3,h.q.hr,d1x0,h.q.hc,ezr,erz,un,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.limit,ut,h.q.hc,h.q.hv.2,d1x0,erz,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x1,h.q.hv.2,h.q.he.1,h.q.hc,h.q.hv.1,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,d3x3,h.q.hr,h.q.hc,h.q.hv.1,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,erz,h.q.hr,h.q.hc,h.q.hv.1,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,h.q.hv.1,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exfalso;linarith only[vr,h.q.he.1,d2x0,d3x2,d5x0,h.q.hv.2,vw,z0x0]
       ·linarith only[d3x3,d4x0,ez,d2x0,h.q.hc,h.q.hv.2,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,d0x1,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,erz,re,d6x0,h.q.hc,ezr,d4x0,d2x0,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hv.1,h.limit,h.q.hc,d1x0,erz,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d3x3,d6x0,d2x0,erz,h.q.hv.1,h.q.hc,ezr,d1x0,un,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
         ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,ezr,d6x1,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,erz,d1x0,un,h.q.hc,h.q.hv.1,d2x0,ezr,h.q.hr,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exfalso;linarith only[vw,h.q.he.1,d2x0,d4x0,vr,d3x2,h.q.hv.2,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,d7x0,d4x0,h.q.hc,d1x0,re,d2x0,ezr,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[d7x0,ut,h.limit,h.q.hc,d1x0,erz,h.q.hv.1,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d3x3,erz,h.q.hr,re,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x1,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,erz,d0x1,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.limit,d7x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.limit,d7x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
        ·linarith only[d3x3,ez,erz,d2x0,h.q.hc,d4x0,d5x0,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exfalso;linarith only[h.q.he.1,d2x0,d4x0,vr,vw,d3x2,h.q.hv.2,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[d2x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d3x1,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x1,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·linarith only[d3x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d3x2,d1x0,un,h.q.hL,h.q.hX,z0x1,d4x0,d0x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
       ·linarith only[d4x0,un,h.q.hv.2,h.q.hc,ezr,h.limit,d4x1,d1x0,erz,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,d1x0,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,ezr,h.limit,h.q.hc,h.q.he.1,erz,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hv.1,d0x1,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d1x0]
         ·exfalso;linarith only[d3x1,d6x0]
         ·rcases h.zero67 with d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d1x0]
          ·exfalso;linarith only[d7x0,d3x1]
          ·linarith only[d3x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d7x0,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
          ·linarith only[d3x3,d7x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
          ·linarith only[d3x3,d7x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,d3x3,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,h.q.he.1,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x1,erz,h.q.he.1,h.q.hc,h.q.hv.1,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,d3x3,h.q.hc,h.q.hv.1,h.q.hv.2,ezr,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,h.q.hv.1,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,h.q.hv.1,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[d3x3,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d1x0,h.q.hL,h.q.hX,z0x1,d5x1,d0x1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,ez,erz,h.q.hc,h.q.hi,h.q.he.2,un,d1x0,h.q.hL,h.q.hX,z0x1,ezr,d0x1,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,ezr,ut,h.q.he.1,h.q.hc,d5x0,h.q.hr,d1x0,erz,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.limit,ez,h.q.he.1,h.q.hc,h.q.hv.1,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d6x0,d5x1,h.q.hr,d5x0,erz,h.q.hc,ezr,d1x0,un,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[h.q.hv.2,d6x1,h.limit,erz,h.q.hc,ezr,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,d5x0,d1x0,un,h.q.hc,h.q.he.1,erz,ezr,h.q.hr,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,d2x0,ez,h.q.hv.2,h.q.hc,h.q.hi,vr,uv,d1x0,h.q.hL,h.q.hX,z0x1,d4x1,d0x1,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,ezr,ut,h.q.he.1,h.q.hc,d5x0,h.q.hr,d1x0,erz,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.limit,ez,h.q.he.1,h.q.hc,h.q.hv.1,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d3x3,d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x1,h.limit,h.q.he.1,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,erz,ez,h.q.hv.2,h.q.hc,h.q.hi,vr,uv,d1x0,h.q.hL,h.q.hX,z0x1,d4x1,d0x1,bzero,z0x0]
    ·linarith only[d1x2,hz.hw,h.q.he.1,az,ez,h.q.hc,bone,ezr,h.pay.pos,erz,un,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d3x1,h.pay.pos,d1x0,ut,h.q.hL,h.q.hX,z0x1,d2x0,d0x2,bzero,z0x0]
      ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,h.limit,d0x2,bzero,z0x0]
      ·linarith only[d2x0,h.q.hv.1,h.q.hc,ezr,erz,ez,d1x0,un,d3x3,h.q.hL,h.q.hX,z0x1,h.limit,d0x2,bzero,z0x0]
      ·linarith only[h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d3x2,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hv.1,h.limit,h.q.hc,d1x0,erz,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
        ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,ezr,d5x1,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
        ·linarith only[d5x0,d1x0,h.q.he.1,h.q.hc,h.q.hv.2,h.q.hr,erz,hz.hw,h.limit,h.q.hL,h.q.hX,z0x1,ut,d0x2,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exfalso;linarith only[vw,h.q.he.1,d2x0,d4x0,vr,d3x2,h.q.hv.2,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d1x0]
         ·exfalso;linarith only[d3x1,d6x0]
         ·linarith only[d6x0,d1x0,h.limit,h.q.hc,h.q.hv.1,erz,ut,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
         ·linarith only[erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d1x0,h.q.hv.1,d6x1,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
        ·linarith only[ez,erz,d2x0,h.q.hc,d4x0,d5x0,d3x2,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exfalso;linarith only[h.q.he.1,d2x0,d4x0,vr,vw,d3x2,h.q.hv.2,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.limit,ez,ezr,h.q.hv.2,h.q.hc,d3x1,d1x0,d2x0,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x2,bzero,z0x0]
      ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,h.limit,d0x2,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.hr,h.q.hv.2,erz,h.q.hc,d5x0,d4x0,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,h.limit,d0x2,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d1x0,d3x3,h.q.hL,h.q.hX,z0x1,d5x1,d0x2,bzero,z0x0]
       ·linarith only[d4x0,ez,erz,h.q.hc,h.q.hi,h.q.he.2,un,d1x0,d3x3,h.q.hL,h.q.hX,z0x1,ezr,d0x2,bzero,z0x0]
      ·linarith only[h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d3x2,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·linarith only[ez,h.limit,h.q.he.1,h.q.hc,d5x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,d0x2,bzero,z0x0]
        ·linarith only[d5x1,h.limit,erz,h.q.hc,ezr,d1x0,h.q.hv.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x2,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
        ·linarith only[d5x0,d1x0,h.q.he.1,h.q.hc,h.q.hv.2,h.q.hr,erz,hz.hw,h.limit,h.q.hL,h.q.hX,z0x1,ut,d0x2,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d2x0,ez,h.q.hv.2,h.q.hc,h.q.hi,vr,uv,d1x0,d3x3,h.q.hL,h.q.hX,z0x1,d4x1,d0x2,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d5x0,d3x1]
        ·linarith only[ez,h.limit,erz,h.q.hc,d5x0,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,d0x2,bzero,z0x0]
        ·linarith only[d5x1,h.limit,h.q.he.1,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[erz,ez,h.q.hv.2,h.q.hc,h.q.hi,vr,uv,d1x0,d3x3,h.q.hL,h.q.hX,z0x1,d4x1,d0x2,bzero,z0x0]
    ·linarith only[hz.hw,h.q.he.1,az,ez,h.q.hc,bone,ezr,h.pay.pos,erz,un,d1x2,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
  ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d1x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·linarith only[d1x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d3x1,d2x0,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x1,bzero,z0x0]
      ·linarith only[d3x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
      ·linarith only[d3x3,ezr,ez,erz,h.q.hc,h.q.hi,h.q.he.2,un,d2x0,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d3x2,ez,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
      ·linarith only[d3x3,d1x0,ez,erz,h.q.hc,ezr,h.q.hv.2,d2x0,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
      ·linarith only[d3x3,erz,ez,h.q.hi,h.q.hc,ezr,h.q.hv.2,d2x0,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
     ·linarith only[d2x2,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.q.hL,h.q.hX,z0x1,ezr,d0x1,d1x0,z0x0]
  ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[az,h.q.he.1,d1x0,hz.hw,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,h.pay.floor,z0x0]
    ·linarith only[d1x0,ez,az,hz.hw,h.q.hc,erz,h.q.hv.2,bone,h.q.hL,h.q.hX,z0x1,ezr,d0x1,bzero,z0x0]
  ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[kz,kwz,ez,h.q.hc,h.q.hi,uk,h.pay.pos,bone,h.q.hL,d0x1,z0x1,uv,d0x2,bzero,z0x0]
   ·linarith only[kz,kwz,ez,h.q.hc,h.q.hi,uk,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,uv,d0x2,bzero,z0x0]
   ·linarith only[uk,ez,kwz,h.q.hc,h.q.hi,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,kz,d0x1,bzero,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.pay.floor,h.q.hc,av,h.q.hv.2,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,uv,jetCost,bzero,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hi,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pos,bone,un,h.q.hL,h.q.hX,z0x1,jetCost,bzero,hg]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.so,z0x0,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.he.2,d2x0,h.pay.pos,bone,h.q.hL,d0x0,z0x1,um,jetCost,bzero,hg]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[h.so,z0x0,h.q.he.2,h.q.ha,h.q.hi,h.q.hc,h.b0,av,d2x0,h.pay.pos,d3x0,d1x0,h.q.hL,d0x0,z0x1,jetCost,bzero,hg]
      ·linarith only[h.so,z0x0,h.q.he.2,d3x0,h.q.ha,un,h.q.hc,h.b0,d1x0,d2x0,h.pay.pos,h.q.hi,bone,h.q.hL,d0x0,z0x1,jetCost,hg]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d2x0,h.pay.pos,uv,d1x4,h.q.hL,d0x0,z0x1,jetCost,bzero,hg]
     ·linarith only[h.so,z0x0,h.q.he.2,h.q.hi,ut,h.q.hc,h.b0,d1x1,d2x0,h.pay.pos,uv,d1x4,h.q.hL,d0x0,z0x1,jetCost,bzero,hg]
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,gr,h.q.he.2,h.b0,cm,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,jetCost,bzero,d0x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d2x0,h.q.he.2,d1x0,h.q.hc,h.b0,hg,h.q.hv.2,bone,d0x1,h.q.hX,z0x2,um,jetCost,bzero,z0x0]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[h.pay.pos,her,d2x0,ef,h.q.hc,h.q.hi,h.so,h.b0,d1x0,hg,d3x0,av,d0x1,h.q.hX,z0x2,jetCost,bzero,z0x0]
      ·linarith only[d3x0,her,d2x0,z0x0,h.q.ha,h.q.hi,h.so,h.b0,d1x0,hg,bone,h.pay.pos,un,d0x1,h.q.hX,z0x2,jetCost,h.q.hc]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d2x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,hg,h.q.hv.2,uv,d1x4,d0x1,h.q.hX,z0x2,jetCost,bzero,z0x0]
     ·rcases step53 r (33) with d3x0|d3x0
      ·exfalso;linarith only[d1x3,d2x0,d1x1,d0x0,hg,d3x0]
      ·linarith only[h.q.he.2,cm,ie,h.q.hi,d1x1,d3x0,h.so,h.b0,h.pay.pos,d2x0,uv,d1x4,d0x1,h.q.hX,z0x2,jetCost,bzero,z0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,av,cm,h.q.hi,uv,bone,h.q.hL,h.q.hX,z0x2,jetCost,bzero,d0x0]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,bone,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,jetCost,bzero,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,uv,cm,h.q.hi,bone,h.q.hL,h.q.hX,z0x1,jetCost,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost cost jetCost (by decide) (by decide) (by decide)
   simp only[JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,bone,un,d0x0,hX,wax1,hg,lmu,bzero,d0x1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,d0x0,hX,wax1,hg,lmu,bzero,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,bone,un,wax3,d0x0,d0x3,hg,xmu,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,wax3,d0x0,d0x3,hg,xmu,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,bone,un,d0x3,d1x0,xmu,hg,lmu,bzero,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,d0x3,d1x0,xmu,hg,lmu,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.so,h.q.hi,d1x0,g0x0,h.b0,h.q.he.2,av,h.pay.pos,bone,ue,rv,d0x2,xmu,uv,cm,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·linarith only[h.so,hk,ue,d3x0,g0x0,h.b0,h.q.hs,re,h.pay.pos,d4x0,wax1,d0x2,wax0,ur,cm,bzero,wax2]
      ·linarith only[h.q.hK,hk,re,d4x0,d3x0,g0x0,h.q.hi,h.pay.pos,bone,un,wax1,d0x2,wax0,h.q.hr,cm,wax2]
     ·have vr:=hv d3x0
      linarith only[h.so,hk,ut,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pos,d3x0,d3x4,wax1,d0x2,wax0,rv,cm,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pos,bone,un,y,hX,xmu3,lmu3,y3,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,ue,d1x0,d0x0,h.so,h.b0,uv,h.q.he.2,xmu3,bone,y,h.q.hi,rv,h.pay.pos,av,y3,lmu3,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,un,h.q.he.2,lmu3,bone,xmu3,h.q.hi,lmu,y,av,y3,h.pay.pos,bzero,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.he.2,h.b0,cm,h.pay.pos,uv,bone,y,rv,xmu3,lmu3,ue,y3,d1x0,bzero,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 r (31) with d4x0|d4x0
        ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,h.b0,hg,d4x0,h.q.hv.2,wax0]
        ·linarith only[h.b0,h.so,d2x0,cm,d4x0,g0x0,h.q.he.2,h.q.hv.2,h.pay.pos,d3x0,hw,wax1,h.q.hX,wax2,d0x2,bzero,wax0]
       ·exfalso;linarith only[high.eq,h.b0,d3x2,h.so,hg,h.q.hv.2,h.q.hv.1,hw,wax0]
      ·linarith only[d2x0,high.eq,h.pay.pos,av,d1x0,h.so,h.q.hc,h.b0,un,hg,bone,la,h.q.he.2,wax1,h.q.hX,wax2,d0x2,wax0]
     ·exfalso;linarith only[d1x3,high.eq,d1x1,hg,hw,wax0]
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,wax0]
        ·rcases step53 r (28) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,high.eq,d4x0,h.q.ha,ie,h.so,d5x0,hg,h.b0,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (14) with d6x0|d6x0
          ·rcases step53 k (17) with d7x0|d7x0
           ·linarith only[cm,d1x0,h.so,d3x0,d7x0,d5x0,g0x0,h.b0,h.pay.pos,d4x0,d2x0,h.q.hL,h.q.hX,wax1,wax0,bzero,d0x1]
           ·linarith only[hg,d7x0,d6x0,h.pay.pos,la,h.q.hc,h.b0,d1x0,d3x0,wax0,high.eq,d2x0,h.q.hL,h.q.hX,wax1,d5x0,bzero,d0x1]
          ·linarith only[cm,h.q.he.1,d2x0,h.pay.pos,h.q.hi,g0x0,h.b0,d1x0,wax0,d3x0,h.q.hL,h.q.hX,wax1,h.so,d6x0,bzero,d0x1]
       ·rcases step53 r (30) with d4x0|d4x0
        ·linarith only[h.q.hv.2,high.eq,h.q.he.2,h.so,d3x2,h.pay.pos,h.q.hc,d4x0,wax0,hg,h.b0,um,d2x0,h.q.hL,h.q.hX,wax1,bzero,d0x1]
        ·linarith only[cm,d4x0,h.q.hi,d2x0,h.pay.pos,g0x0,h.b0,uv,h.so,wax0,d3x1,h.q.hL,h.q.hX,wax1,h.q.he.2,bzero,d0x1]
      ·linarith only[d2x0,high.eq,d1x0,la,h.q.ha,h.q.hv.2,h.q.hc,h.b0,un,hg,h.pay.pos,bone,h.q.hL,h.q.hX,wax1,wax0,h.so,d0x1]
     ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,d1x1,d1x3,d2x0,hg,h.q.he.2,wax0]
      ·linarith only[ut,ie,high.eq,h.q.hi,d2x0,g0x0,wax0,h.pay.pos,uv,d1x4,h.q.hL,h.q.hX,wax1,d1x1,cm,bzero,d0x1]
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·linarith only[d1x0,high.eq,h.b0,la,h.so,h.q.hi,h.q.hc,h.q.he.2,h.pay.pos,d0x3,av,d2x0,wax1,wax2,wax3,hg,bzero,wax0]
      ·linarith only[bone,high.eq,h.b0,la,h.q.ha,d2x0,h.q.hc,h.so,h.pay.pos,d0x3,un,h.q.hv.2,wax1,wax2,wax3,hg,d1x0,wax0]
     ·linarith only[h.b0,high.eq,ut,h.so,d1x1,h.pay.pos,h.q.hc,h.q.he.2,h.q.hi,d0x3,uv,d1x4,wax1,wax2,wax3,hg,bzero,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d4x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
        ·rcases step53 k (20) with d5x0|d5x0
         ·linarith only[ie,h.q.hv.1,d5x0,h.b0,g0x0,h.so,h.pay.pos,cm,d4x0,d3x0,d2x0,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
         ·rcases step53 r (22) with d6x0|d6x0
          ·exfalso;linarith only[hg,high.eq,d5x0,h.q.ha,d6x0,wax0]
          ·linarith only[h.q.hi,d4x0,d3x0,d6x0,g0x0,h.b0,d1x0,cm,h.pay.pos,h.so,d2x0,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,h.so,h.q.hv.1,d3x2,high.eq,h.b0,h.q.he.2,hg,h.q.hv.2,wax0]
        ·rcases step53 k (21) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.pay.pos,h.so,g0x0,h.b0,d5x0,ie,d4x0,um,d2x0,h.q.hL,wax1,wax2,cm,d0x2,bzero,wax0]
         ·linarith only[d5x0,d4x0,high.eq,d3x2,h.q.hc,d1x0,cm,h.q.hi,um,d2x0,h.q.hL,wax1,wax2,h.pay.pos,d0x2,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,h.q.hv.2,h.q.hv.1,wax0]
       ·rcases step53 k (20) with d4x0|d4x0
        ·linarith only[ie,bone,d4x0,h.b0,g0x0,d2x0,h.pay.pos,cm,d3x0,un,h.so,h.q.hL,wax1,wax2,d0x2,h.q.hv.1,wax0]
        ·linarith only[d2x0,high.eq,h.q.hi,d1x0,h.q.ha,d4x0,h.q.hc,h.b0,h.pay.pos,bone,un,hg,h.q.hL,wax1,wax2,d0x2,la,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,d1x1,high.eq,d1x3,h.q.he.2,hg,wax0]
      ·linarith only[d2x0,h.pay.floor,high.eq,ie,d1x0,h.q.hi,g0x0,cm,uv,d1x4,h.q.hL,wax1,wax2,d1x1,d0x2,bzero,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[d1x1,high.w2,h.q.hv.2,h.pay.floor,ie,g0x0,lm,cm,bone,av,h.q.hL,h.q.hX,y7,uv,d0x1,high.eq,wax0]
      ·rcases step53 p (213) with d2x0|d2x0
       ·linarith only[d1x3,h.q.hv.1,high.eq,h.q.he.2,d1x1,g0x0,cm,ie,d1x0,ut,h.q.hL,h.q.hX,y7,d2x0,d0x1,bzero,wax0]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases step53 e (0) with d4x0|d4x0
         ·linarith only[h.q.hi,d1x1,d4x0,h.q.ha,high.eq,g0x0,cm,ie,d1x3,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,bzero,wax0]
         ·rcases step53 k (34) with d5x0|d5x0
          ·linarith only[d2x0,d5x0,lm,high.w2,high.eq,d4x0,g0x0,av,cm,d1x0,h.q.hv.2,h.q.hL,h.q.hX,y7,d0x1,bzero,wax0]
          ·linarith only[d3x0,d1x2,d5x0,h.q.ha,high.eq,g0x0,cm,d4x0,d1x3,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,bzero,wax0]
        ·linarith only[h.q.he.2,d3x0,cm,high.eq,high.w2,h.q.hv.2,g0x0,d1x3,uv,d1x0,h.q.hL,h.q.hX,y7,d3x1,d0x1,bzero,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[d1x3,cm,lm,g0x0,h.q.he.2,d1x1,d2x0,d1x0,ut,h.q.hL,h.q.hX,y7,high.eq,d0x1,bzero,wax0]
       ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
      ·linarith only[d1x3,h.q.hv.1,cm,high.eq,ie,d1x1,g0x0,h.q.he.1,lm,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,bzero,wax0]
      ·linarith only[d1x3,cm,h.q.he.1,d1x1,high.eq,g0x0,h.q.hv.1,lm,d1x0,ut,h.q.hL,h.q.hX,y7,ie,d0x1,bzero,wax0]
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[d1x1,av,h.q.hv.2,high.w2,ie,g0x0,cm,high.eq,lm,bone,h.q.hL,h.q.hX,wax1,uv,d0x1,h.pay.floor,ge8]
      ·linarith only[d1x3,high.eq,h.q.hv.1,d1x1,h.q.he.2,d1x2,g0x0,cm,high.w2,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,bzero,ge8]
      ·linarith only[d1x3,h.q.he.2,cm,high.w5,h.q.hv.2,g0x0,high.w2,h.q.hi,uv,d1x0,h.q.hL,h.q.hX,wax1,high.eq,d0x1,bzero,ge8]
      ·linarith only[d1x3,lm,h.q.he.1,high.eq,ie,d1x1,g0x0,h.q.hv.1,cm,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,bzero,ge8]
      ·linarith only[d1x3,h.q.hv.1,cm,d1x1,h.q.he.1,g0x0,high.eq,lm,d1x0,ut,h.q.hL,h.q.hX,wax1,ie,d0x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[av,high.eq,la,g0x1,d0x0,d1x0,h.b0,h.q.he.2,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,y3,bzero,g0x0]
    ·linarith only[la,h.q.hv.2,d0x0,g0x1,high.eq,h.q.ha,h.b0,h.pay.pos,g0x0,h.so,av,bone,d1x1,h.q.hX,y,y3,bzero,d1x0]
    ·linarith only[h.pay.pos,d1x0,h.q.hi,lm,g0x1,high.eq,d0x0,un,g0x0,h.q.he.1,av,bone,h.q.hL,h.q.hX,y,y3,bzero]
   ·linarith only[la,high.eq,h.q.he.2,g0x1,high.w2,h.q.hi,h.b0,d0x0,av,h.pay.pos,d0x4,h.q.hL,h.q.hX,y,ut,y3,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,h.q.hi,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,y3,bzero,g0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[h.pay.pos,g0x1,lm,d1x0,d3x0,high.eq,la,h.b0,h.q.he.1,g0x0,av,d2x0,d0x1,d0x2,y,y3,bzero,d0x0]
      ·linarith only[g0x1,h.q.hi,d3x2,high.eq,h.so,h.pay.pos,d1x0,g0x0,h.b0,um,d2x0,d0x1,d0x2,y,h.q.he.2,y3,bzero,d0x0]
     ·linarith only[d2x0,g0x1,lm,d1x0,h.q.ha,high.eq,la,h.b0,bone,g0x0,un,h.pay.pos,d0x1,d0x2,y,y3,h.q.he.1,d0x0]
    ·linarith only[ut,g0x0,h.q.hi,h.pay.pos,high.eq,high.w2,h.q.he.2,cm,d1x0,d1x4,d0x1,d0x2,y,d1x1,y3,bzero,d0x0]
   ·linarith only[d0x0,g0x0,uv,lm,ie,high.eq,h.pay.floor,cm,high.w2,av,bone,h.q.hL,h.q.hX,y,h.q.he.2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   linarith only[av,high.eq,la,high.w2,g0x1,lm,h.b0,h.q.hi,h.so,h.pay.pos,bone,h.q.he.2,h.q.hL,h.q.hX,y,y3,bzero,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G128Boost73psiex301a0n0M1:JRulesB72 .e .psi 128 ⟨1290173027207943075722403840,1137892997610632250613064448,-1351794467453592209361897472,262599141181832026422463880,834449426992476306986611320,-1097048568174308333409075200,-185271217131086591843687032,0,41687208808440216347763773,1351794467453592209361897472,25972057219664760528957440,-127372949639641937976411136,-471870684096301566088839410,0,46908645941482680803581976,0,6281836846983189837055634⟩ 27472293741822078449754856 15716451564147415910620416:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hv.1,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hv.1,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x3,d1x4]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hv.1,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x3]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hv.1,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,d3x1,h.bi,z0x0]
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,d0x1,h.q.hL,z0x1,d2x1,d3x2,h.bi,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,d0x1,h.q.hL,z0x1,d2x2,d3x1,h.bi,z0x0]
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,d0x1,h.q.hL,z0x1,d2x2,d3x2,h.bi,z0x0]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x1,hz.hw,d2x0,az,av,h.q.hc,h.bi,d3x1,erz,h.q.hv.1,h.q.hr,h.q.hL,z0x1,d1x1,bone,d4x1,z0x0]
       ·linarith only[hz.hw,d2x0,az,av,h.q.hc,h.bi,d3x1,erz,h.q.hv.1,h.q.hr,d2x1,h.q.hL,z0x1,d1x1,bone,d4x2,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d0x0,h.limit,ez,ezr,d2x0,h.q.hc,h.bi,d2x1,un,re,h.q.hL,z0x1,d1x1,h.q.hi,d3x1,bzero,z0x0]
      ·linarith only[h.limit,ez,ezr,d2x0,h.q.hc,h.bi,d2x1,un,re,d0x0,h.q.hL,z0x1,d1x1,h.q.hi,d3x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d2x1]
       ·linarith only[d2x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d2x2,d2x0,un,h.q.hL,z0x1,d1x1,d4x0,d3x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,un,erz,h.q.hc,h.bi,ezr,h.limit,d4x1,d2x0,h.q.hr,h.q.hL,z0x1,d1x1,h.q.hv.1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,d2x0,h.q.hc,h.bi,erz,h.q.he.1,d2x2,ut,h.q.hL,z0x1,d1x1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hr,d2x0,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,d2x0,h.limit,erz,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hL,z0x1,d1x1,ezr,d3x1,bzero,z0x0]
      ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.q.hr,d3x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d5x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d3x1,bzero,z0x0]
         ·linarith only[d6x0,erz,ez,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d3x1,bzero,z0x0]
         ·linarith only[h.limit,d6x1,ut,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,d2x0,h.q.hL,z0x1,d1x1,ez,d3x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,re,h.q.hc,h.bi,d2x0,h.q.hv.2,erz,h.q.hv.1,ut,h.q.hL,z0x1,d1x1,h.q.hr,d3x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d3x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.hv.2,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d3x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,h.bi,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d3x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d2x0,h.q.hL,z0x1,d1x1,h.q.hr,d3x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,ez,erz,h.q.hc,h.bi,h.q.hi,d2x0,un,re,h.q.hL,z0x1,d1x1,ezr,d3x1,bzero,z0x0]
      ·linarith only[ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d2x0,un,re,d2x3,h.q.hL,z0x1,d1x1,h.limit,d3x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d2x3,d2x0,ez,h.q.hr,erz,h.q.hc,h.bi,d2x2,h.q.hv.1,h.q.he.1,ut,h.q.hL,z0x1,d1x1,d3x1,bzero,z0x0]
      ·linarith only[d2x0,ez,h.q.hr,erz,h.q.hc,h.bi,d2x2,h.q.hv.1,h.q.he.1,ut,d2x3,h.q.hL,z0x1,d1x1,d3x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d2x3,d2x0,ezr,h.q.he.1,h.q.hc,h.bi,hz.hw,d4x0,h.q.hr,erz,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,erz,d4x0,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d3x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d3x1,bzero,z0x0]
      ·linarith only[d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,un,re,d2x3,h.q.hL,z0x1,d1x1,h.limit,d3x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d2x3,h.q.hr,d2x0,h.q.he.1,h.q.hc,h.bi,hz.hw,d4x0,ut,erz,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d2x3,d4x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d3x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.hv.2,hz.hw,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d3x1,bzero,z0x0]
      ·linarith only[d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,un,re,d2x3,h.q.hL,z0x1,d1x1,h.limit,d3x2,bzero,z0x0]
    ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hr,ez,az,hz.hw,h.q.hc,h.bi,erz,h.q.hv.1,bone,d0x0,h.q.hL,z0x1,d1x2,ezr,d2x1,bzero,z0x0]
     ·linarith only[h.q.hr,ez,az,hz.hw,h.q.hc,h.bi,erz,h.q.hv.1,bone,d0x0,h.q.hL,z0x1,d1x2,ezr,d2x2,bzero,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,d3x1,h.bi,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x1,hz.hw,bone,az,av,h.q.hc,h.bi,d2x1,erz,d1x0,h.q.hr,h.q.hL,z0x1,d3x1,h.q.hv.1,d4x1,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.limit,ez,ezr,d1x0,h.q.hc,h.bi,d1x1,un,re,h.q.hL,z0x1,d2x1,h.q.hi,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d1x0,ez,h.q.hr,erz,h.q.hc,h.bi,d1x2,h.q.hv.1,h.q.he.1,ut,h.q.hL,z0x1,d2x1,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,h.bi,bone,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,d3x1,erz,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x1,hz.hw,d1x0,az,h.q.hv.1,h.q.hc,h.bi,d2x1,erz,h.q.hr,av,h.q.hL,z0x1,d3x1,bone,d4x1,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.limit,ez,ezr,d1x0,h.q.hc,h.bi,d1x1,un,re,h.q.hL,z0x1,d2x1,h.q.hi,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d1x0,ez,h.q.hr,erz,h.q.hc,h.bi,d1x2,h.q.hv.1,h.q.he.1,ut,h.q.hL,z0x1,d2x1,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,kz,d1x1,bzero,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,d0x0,ie,h.q.he.2,h.q.hc,h.bi,uk,h.pay.pos,bone,h.q.hL,z0x1,d1x1,uv,jetCost,bzero,hg]
    ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hc,h.bi,d0x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,bone,h.q.hv.1,h.q.hL,z0x1,d1x1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.bi,ie,d0x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.bi,hg,uv,bone,d1x1,z0x2,d2x2,h.q.he.1,jetCost,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.bi,hg,uv,bone,h.q.hL,z0x2,d2x1,h.q.he.1,jetCost,bzero,d1x0]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,av,h.q.hv.1,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,bone,un,d1x1,z0x2,d2x2,jetCost,bzero,d1x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.floor,d0x0,av,ie,h.q.hi,hw,h.bi,her,cm,h.q.he.2,un,bone,h.q.hL,z0x2,d2x1,jetCost,bzero,d1x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,bone,cm,uv,h.q.hi,h.q.hL,z0x2,d0x1,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,bone,h.q.hL,z0x1,d0x1,jetCost,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     obtain ⟨d4x0,d4x1⟩:=jetCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,bone,wax0,wax1,d3x1,lmu,d4x1,bzero,hg]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax0,wax1,d4x1,lmu,h.q.he.1,d5x1,bzero,hg]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      exfalso;linarith only[d5x0,d1x1,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,bone,wax3,wax0,hg,d3x3,d2x0,d4x3,bzero,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,wax0,hg,d4x3,d3x0,h.q.he.1,d5x3,bzero,wax1]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exfalso;linarith only[d1x1,d5x0,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,bone,hg,d0x0,d3x3,lmu,d4x3,bzero,wax3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d0x0,d4x3,lmu,h.q.he.1,d5x3,bzero,wax3]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exfalso;linarith only[d1x1,hg,d5x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     linarith only[hk,re,h.so,ie,d0x0,g0x0,h.b0,uk,h.q.hi,h.pay.pos,av,bone,d4x2,cm,d3x2,lmu,h.q.hr,bzero,wax2]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·linarith only[h.so,hk,h.q.hi,g0x0,h.bi,h.q.he.1,ie,h.pay.pos,ur,d5x0,d4x2,cm,d3x2,wax0,rv,bzero,wax2]
     ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,h.q.hi,g0x0,h.bi,h.q.hv.1,h.pay.pos,bone,un,d4x2,cm,d3x2,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,h.q.hv.1,cm,h.pay.pos,av,bone,y2,hL,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,y,h.pay.pos,h.q.hr,lmu3,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,ie,d0x0,h.so,h.b0,h.q.he.1,un,h.q.hi,bone,y2,h.pay.pos,lmu3,h.q.hr,y,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,d1x0,ie,d0x0,h.so,h.b0,re,uk,h.q.hi,bone,y2,h.pay.pos,h.q.hr,y,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,h.pay.pos,lmu2,y,y2,d3x0,av,y3,lmu3,bzero,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,y,h.pay.pos,d1x0,lmu2,y2,av,y3,d3x0,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,ie,d3x0,h.so,h.b0,h.q.he.1,un,h.q.hi,bone,y2,h.pay.pos,lmu,d1x0,y,av,y3,d2x0,bzero,g0x0]
      ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.bi,cm,h.pay.pos,uv,bone,y2,d1x0,y,lmu3,d3x0,h.q.he.1,y3,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[d1x0,h.q.he.1,lmu2,h.q.ha,d2x0,h.q.hi,h.b0,h.q.hv.1,cm,h.pay.pos,av,bone,h.so,y,y2,d3x0,y3,hk,bzero,g0x0]
      ·linarith only[cm,h.q.hr,d3x0,h.q.ha,d2x0,h.so,h.b0,bone,lmu2,h.q.hi,h.q.he.1,h.q.hv.1,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,h.q.hr,d2x0,h.q.ha,d3x0,h.so,h.b0,h.q.he.1,lmu,h.q.hi,bone,ie,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,g0x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[hk,d1x0,h.q.he.1,d6x0,h.q.hs,h.bi,h.q.hr,h.q.hi,h.pay.pos,d5x0,d4x1,y2,ur,y,d3x0,y3,d2x0,bzero,g0x0]
         ·have vr:=hv d6x0
          linarith only[h.so,d1x0,uv,hk,h.bi,h.q.hi,ie,h.pay.pos,d6x0,d5x0,d4x1,y2,rv,y,d3x0,y3,d2x0,bzero,g0x0]
        ·linarith only[hk,d1x0,h.q.he.1,d5x0,h.q.hi,h.q.hs,h.bi,ie,h.pay.pos,bone,un,d4x1,y2,rv,y,d3x0,y3,d2x0,g0x0]
       ·linarith only[h.so,d1x0,h.q.hi,d4x1,h.bi,h.q.he.1,ie,h.pay.pos,ur,bone,hk,y2,rv,y,d3x0,y3,d2x0,bzero,d4x0]
       ·linarith only[h.so,d1x0,h.q.hi,d4x1,h.bi,h.q.he.1,ie,h.pay.pos,ur,bone,hk,y2,rv,y,d3x0,y3,d2x0,bzero,d4x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,d0x2,d1x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (57) with d3x0|d3x0
     ·rcases step53 k (69) with d4x0|d4x0
      ·exfalso;linarith only[d4x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
      ·rcases step53 i (0) with d5x0|d5x0
       ·exfalso;linarith only[d5x0,high.eq,la,h.q.hv.1,h.q.ha,h.b0,h.q.he.2,hg,d3x0,wax0]
       ·linarith only[ie,high.eq,la,h.bi,d5x0,h.q.hc,d4x0,h.q.hv.2,hg,h.pay.pos,av,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d5x0,d4x0,d2x0]
       ·linarith only[d3x0,high.eq,h.q.hi,d5x0,g0x0,h.bi,wax0,h.pay.pos,ie,d2x0,h.q.he.1,h.q.hL,wax1,d0x1,d4x0,d1x1,bzero,cm]
       ·linarith only[wax0,d5x1,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,h.q.hi,d2x0,h.q.hL,wax1,d0x1,h.q.he.1,d1x1,bzero,d4x0]
       ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d5x2,hg,h.q.hv.1,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (58) with d5x0|d5x0
       ·linarith only[hg,high.eq,d5x0,d4x2,uv,h.q.hc,h.b0,wax0,h.so,h.q.hi,h.q.hv.1,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
       ·linarith only[d5x0,cm,h.so,h.q.he.1,g0x0,h.bi,wax0,uv,h.q.hi,h.q.hv.1,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
    ·linarith only[d2x0,high.eq,bone,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.hv.1,h.q.hL,wax1,d0x1,d1x1,av,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (102) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (50) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,d4x0,hg,h.q.he.2,wax0]
      ·exfalso;linarith only[d3x0,d4x0,high.eq,h.b0,h.q.ha,h.q.hv.1,h.so,hg,ie,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (51) with d6x0|d6x0
        ·linarith only[h.q.hi,h.pay.pos,h.so,d4x0,cm,g0x0,h.bi,d5x0,d6x0,d3x0,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
        ·linarith only[cm,d6x0,h.pay.pos,d4x0,h.q.hi,g0x0,h.bi,d5x0,h.q.he.1,d2x0,wax1,wax3,d0x3,h.so,d1x3,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (51) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,d5x1,d6x0,d5x3,hg,high.eq,wax0]
        ·linarith only[high.eq,h.pay.floor,d6x0,uv,h.q.hi,g0x0,h.bi,d5x0,ie,cm,d2x0,wax1,wax3,d0x3,d5x1,d1x3,bzero,wax0]
      ·rcases step53 k (77) with d5x0|d5x0
       ·linarith only[h.so,h.q.hv.1,h.pay.pos,um,d5x0,ie,h.q.hc,hg,h.b0,d4x2,high.eq,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
       ·linarith only[h.q.he.1,d5x0,d4x1,d4x2,uv,h.q.hc,h.bi,h.pay.pos,hg,high.eq,d2x0,wax1,wax3,d0x3,h.q.hi,d1x3,bzero,wax0]
    ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,d2x0,h.pay.pos,hg,bone,un,h.q.hv.1,wax1,wax3,d0x3,d1x3,av,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (89) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.so,d3x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 k (83) with d6x0|d6x0
        ·linarith only[ie,h.pay.pos,h.q.hv.1,d6x0,g0x0,h.b0,cm,d3x0,h.so,d4x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
        ·linarith only[h.q.he.1,h.q.hi,d3x0,d4x0,g0x0,h.bi,d5x0,cm,h.pay.pos,d6x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
       ·linarith only[ie,high.eq,h.q.hi,h.so,d5x1,h.pay.pos,h.q.hc,d5x0,h.b0,hg,d4x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
      ·rcases step53 r (91) with d5x0|d5x0
       ·linarith only[high.eq,h.so,d4x2,h.q.hv.1,h.q.hc,d5x0,ie,hg,h.b0,um,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
       ·linarith only[d5x0,h.q.hv.1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.bi,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
    ·linarith only[h.so,h.q.hi,bone,h.q.he.1,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d2x0,un,h.q.hv.1,h.q.hL,wax2,d0x2,d1x2,av,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x1,cm,high.eq,ie,bone,g0x0,h.bi,lm,h.q.he.1,high.w2,d0x0,av,wax1,wax2,d2x2,d3x2,h.q.hv.1,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
     ·rcases step53 p (373) with d4x0|d4x0
      ·exfalso;linarith only[d0x3,h.q.hv.1,h.q.hv.2,d0x1,d4x0,high.eq,g0x0,h.q.he.2,d3x0,wax0]
      ·linarith only[av,d0x2,d3x0,h.q.ha,high.eq,h.q.hc,h.bi,hg,d4x0,h.q.hv.2,d0x0,h.q.hv.1,wax1,wax2,d1x2,d2x2,bzero,wax0]
     ·linarith only[d0x3,high.eq,h.q.hi,d0x2,ie,g0x0,h.bi,d0x1,cm,d0x0,ut,wax1,wax2,d1x2,d3x0,d2x2,bzero,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,wax1,wax2,d2x2,high.eq,d3x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.bi,h.q.he.1,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.he.1,h.q.hv.1,d0x1,high.eq,g0x0,h.bi,cm,lm,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,high.eq,ie,bone,g0x0,h.bi,lm,h.q.he.1,high.w2,d0x0,av,h.q.hL,y7,d2x1,d3x1,h.q.hv.1,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,h.q.hv.1,d0x1,lm,h.q.he.1,g0x0,h.bi,cm,d0x0,ut,h.q.hL,y7,d1x1,high.w2,d2x1,bzero,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,h.q.hL,y7,d2x1,high.eq,d3x1,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,h.bi,d0x1,cm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,d0x0,ie,high.eq,g0x0,h.bi,bone,h.q.he.1,high.w2,lm,av,h.q.hL,wax1,d2x1,d3x1,h.q.hv.1,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,high.w2,d0x1,lm,h.q.he.1,g0x0,h.bi,cm,h.q.hv.1,d0x0,ut,h.q.hL,wax1,d1x1,d2x1,bzero,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,h.q.he.2,cm,h.q.ha,g0x0,h.bi,lm,d0x1,d1x0,d0x0,ut,h.q.hL,wax1,d2x1,high.eq,d3x1,bzero,ge8]
      ·exfalso;linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.bi,h.q.hv.1,cm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,la,g0x1,h.q.hi,d0x0,h.b0,h.q.he.1,h.so,h.pay.pos,bone,h.q.hv.1,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,bone,un,d0x1,y,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hv.1,d1x0,h.q.he.1,lm,high.w2,h.bi,ie,g0x0,bone,av,h.q.hL,y,y2,y3,high.eq,d0x0]
    ·linarith only[d1x3,h.q.he.1,h.q.hv.1,g0x1,lm,high.eq,d1x1,h.bi,g0x0,d1x0,ut,h.q.hL,y,y2,high.w2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,high.w2,ut,h.bi,ie,h.q.he.2,uv,d1x0,h.q.hL,y,y2,high.eq,y3,bzero,d0x0]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,d1x1,g0x0,h.bi,g0x1,ie,h.q.he.1,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.he.1,d1x1,ie,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,la,d0x0,h.q.hi,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,bone,h.q.hv.1,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.bi,h.q.hv.1,h.q.ha,bone,h.so,d0x1,y,y2,y3,bzero,g0x0]
   ·linarith only[d0x0,g0x0,h.q.he.2,lm,ie,high.eq,h.pay.floor,h.bi,h.q.hv.1,cm,high.w2,av,bone,h.q.hL,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,lm,h.bi,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
private theorem CJet73x55geFarG64Psi73skipzx462a0n0sb {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G64Psi73skipzx462a0n0sb:JRulesB72 .z .skip 64 ⟨1584605498838288367612167746215610590920373478784,1584605498838288367612167746215610590920373478784,-2964999298453587585503507647117468318880555257280,514386943744454491779521704082151227451421272472,1196971308763176272400181206898664062251351389288,-1711358252507630764179702910980815289702772661760,56669737182780548923623529237988966926431206232,0,380597997133706445309055193011862453649094537458,2964999298453587585503507647117468318880555257280,36351235234729497572782889399078978399851077824,-454390440434118719659786117488487229998138472800,-1125618471351694800710239315942229137495667299713,0,146650118706535875769957926944957919353427679577,45107121436517333392023993868965138761023812288,12266266089214171768268863629509578343558865043⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases splitGap53 h.modT (by decide) (0) with d0x0|d0x0
   ·linarith only[z0x0,ue,h.q.hi,erz,h.q.hc,h.pay.pole.1,ezr,h.pay.pos,d0x0,z0x1,z0x2,z0x3,bzero]
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,z0x3,d0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d0x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
   ·linarith only[d0x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,h.pay.floor,z0x0]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[d0x0,h.limit,ez,ezr,d1x0,h.q.hc,d2x1,un,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hi,bzero,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d3x0,d2x1]
      ·linarith only[d2x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d1x0,un,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,ezr,h.q.hr,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.1,h.q.hc,d1x0,h.limit,d3x1,ezr,un,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
      ·linarith only[d3x0,ut,h.q.hv.1,ezr,d2x2,h.q.hc,erz,h.q.he.1,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,un,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,d1x0,h.q.hL,h.q.hX,z0x1,h.limit,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,d1x0,h.q.hL,h.q.hX,z0x1,ezr,bzero,z0x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d5x0,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,ezr,h.limit,h.q.he.1,h.q.hc,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,bzero,z0x0]
         ·linarith only[h.limit,d6x1,h.q.hr,h.q.hv.2,h.q.hc,ezr,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.hv.2,h.q.hc,ezr,h.limit,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,ezr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d2x3,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d1x0,h.q.hL,h.q.hX,z0x1,d4x1,bzero,z0x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[d2x3,erz,h.q.hi,ezr,h.q.hc,d3x0,d4x0,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
       ·linarith only[d2x3,d4x1,d3x0,un,h.q.hi,h.q.hc,h.q.he.1,ezr,d1x0,h.q.hL,h.q.hX,z0x1,erz,bzero,z0x0]
       ·linarith only[d2x3,d4x0,d3x0,h.q.hi,h.q.hc,un,h.q.hv.1,ezr,d1x0,h.q.hL,h.q.hX,z0x1,erz,bzero,z0x0]
       ·linarith only[d4x0,d3x0,h.q.he.1,ezr,h.q.hi,h.q.hc,d2x3,d1x0,un,h.q.hL,h.q.hX,z0x1,erz,bzero,z0x0]
       ·linarith only[d4x0,d3x0,h.q.hi,h.q.he.1,d2x2,h.q.hc,un,ezr,d1x0,h.q.hL,h.q.hX,z0x1,erz,bzero,z0x0]
     ·linarith only[d2x3,d1x0,ut,d2x2,h.q.hc,erz,ezr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[ezr,ut,h.q.he.1,h.q.hc,d5x0,h.q.hr,d1x0,erz,h.q.hL,h.q.hX,z0x1,d6x0,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ezr,h.q.hr,h.q.hc,h.q.he.1,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x1,h.q.hr,h.limit,h.q.he.1,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
        ·linarith only[d2x3,d5x0,re,d3x0,h.q.hc,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,d3x0,re,h.q.hr,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d1x0,un,h.q.hL,h.q.hX,z0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,ezr,h.q.he.1,h.q.hr,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d1x0,d5x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[h.limit,d1x0,h.q.hi,re,ut,h.q.hc,d3x0,d5x0,h.q.hr,d4x0,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
        ·linarith only[re,d5x1,h.q.he.1,h.limit,h.q.hc,d4x0,h.q.hi,d3x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
        ·linarith only[re,d5x0,h.q.he.1,d4x0,h.q.hc,av,h.q.hi,d3x0,d1x0,un,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hi,d4x0,h.q.hc,h.limit,re,d3x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hi,d4x0,h.q.hc,h.limit,re,d3x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,d0x0,ez,h.q.he.1,h.q.hc,h.q.hi,vr,uv,d1x0,h.q.hL,h.q.hX,z0x1,d3x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[erz,ut,h.q.hr,h.q.hc,d4x0,ezr,d1x0,h.q.he.1,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ezr,h.q.hr,h.q.hc,h.q.he.1,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,h.q.hr,h.limit,h.q.he.1,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d2x3,d4x0,h.q.he.1,ezr,h.q.hc,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d1x0,un,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,re,d3x0,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d1x0,un,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.hv.2,ezr,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,d0x0,ez,h.q.he.1,h.q.hc,h.q.hi,vr,uv,d1x0,h.q.hL,h.q.hX,z0x1,d3x1,bzero,z0x0]
    ·linarith only[d1x2,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.q.hL,h.q.hX,z0x1,ezr,d0x0,z0x0]
  ·linarith only[rb,hz.hw,ez,ut,h.q.hc,uv,h.q.hv.2,erz,bone,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
  ·linarith only[rb,hz.hw,ez,ut,h.q.hc,uv,h.q.hv.2,erz,bone,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
  ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
   try simp only[JSpec72,zSpec72] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d0x1,z0x1,kz,bzero,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exfalso;linarith only[kwz,d3x0,h.q.hv.1,ez,z0x0]
      ·linarith only[d2x0,d3x0,d1x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,ut,h.q.hL,h.q.hX,z0x1,h.q.he.2,bzero,d0x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exfalso;linarith only[kwz,h.q.hv.1,d4x0,ez,z0x0]
       ·linarith only[d3x0,d4x0,d1x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,h.q.he.2,bzero,d0x0]
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[uk,kwz,d2x2,h.q.hc,bone,d1x0,av,bzero,h.q.he.2,h.q.hL,h.q.hX,z0x1,d3x0,d4x1,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[ez,d1x4,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,uv,d2x0,h.q.hL,h.q.hX,z0x1,d1x0,bzero,z0x0]
     ·linarith only[ez,h.q.hi,h.q.hc,kz,d2x1,h.pay.pos,d1x0,d1x4,uv,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,kz,bzero,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases CJet73x55geFarG64Psi73skipzx462a0n0sb more with d1x0|d1x0|d1x0
    ·linarith only[d1x0,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,d0x0,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,h.so,bzero,hg]
    ·linarith only[d1x0,h.so,d0x0,h.q.hi,av,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,hg]
    ·linarith only[d1x0,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,d0x0,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,h.so,bzero,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.q.hL,h.q.hX,z0x1,bzero,hg]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hi,her,gr,h.b0,ie,h.pay.pos,uv,bone,h.q.hL,d0x0,z0x1,h.q.he.1,bzero,cm]
   ·linarith only[z0x0,h.q.hi,gr,ie,h.b0,h.q.he.1,cm,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,h.so,bzero,d0x0]
  ·linarith only[h.pay.pos,h.so,ie,her,gr,h.b0,h.q.he.1,h.q.hi,uv,bone,h.q.hL,h.q.hX,z0x2,h.q.hc,bzero,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,her,gr,bone,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,h.q.he.2,bzero,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,her,gr,uv,cm,h.q.hi,bone,h.q.hL,h.q.hX,z0x1,h.q.he.2,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost cost jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*64≤L ∧ L<4*64) ∨ 6*64≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,xmu,h.q.hr,wax1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      linarith only[hk,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax0,hX,wax1,lmu,h.so,bzero,hg]
     ·have d2x0:=d0x0
      exfalso;linarith only[d1x1,wax0,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax3,lmu,hg,xmu,bzero,h.q.hr]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      linarith only[hk,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax3,wax0,hg,xmu,h.so,bzero,wax1]
     ·have d2x0:=d0x0
      exfalso;linarith only[d1x1,wax0,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hr,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,hg,d0x0,xmu,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[hk,h.q.hi,wax0,h.q.hc,h.b0,ut,ie,h.pay.pos,uv,d3x0,hg,d0x0,xmu,lmu,h.so,bzero,wax3]
      ·rcases step53 k (10) with d4x0|d4x0
       ·linarith only[hk,h.so,d4x0,wax2,lmu,h.b0,uv,ie,h.pay.pos,h.q.hv.1,d1x0,cm,d0x0,xmu,bone,bzero,wax3]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d3x0,d5x0]
        ·linarith only[bone,hk,d3x1,d5x1,ie,wax0,h.q.hc,av,h.q.hi,um,cm,d0x0,xmu,lmu,d4x0,bzero,wax3]
     ·have d2x0:=d0x0
      exfalso;linarith only[d1x1,wax0,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.q.hr,hg,xmu,lmu,bzero,wax2]
    ·have d1x0:=d0x0
     rcases jlz with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[d2x0,wax0]
     ·exfalso;linarith only[d2x1,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hK,hk,h.q.he.1,d4x0,g0x0,h.q.hr,h.q.hi,h.pay.pos,d3x0,wax1,cm,d2x0,ur,bzero,wax2]
       ·have vr:=hv d4x0
        linarith only[h.so,hk,uv,g0x0,h.b0,h.q.hi,ie,h.pay.pos,d4x0,d3x0,wax1,cm,d2x0,rv,bzero,wax2]
      ·linarith only[h.q.hK,hk,h.q.he.1,d3x0,h.q.hi,g0x0,ie,h.pay.pos,bone,ur,wax1,cm,d2x0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,y,hX,xmu3,lmu3,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hr,bone,y,h.q.hi,h.pay.pos,xmu3,av,lmu3,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hi,d0x0,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,ie,xmu3,bone,h.pay.pos,lmu,y,av,xmu,bzero,g0x0]
    ·rcases nearDiv53 nuq3 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[hk,h.q.hi,d0x0,ie,h.b0,h.q.he.1,cm,h.pay.pos,uv,bone,y,d2x0,xmu3,lmu3,h.so,d1x0,bzero,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,d2x0,h.q.hi,xmu3,hk,h.b0,h.q.he.1,ie,h.pay.pos,ur,bone,d2x1,d3x1,rv,y,d1x0,bzero,g0x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.hK,d2x0,h.q.he.1,d5x0,d3x1,xmu3,h.q.hr,uk,h.pay.pos,d4x0,d2x1,hk,ur,y,d1x0,bzero,d3x0]
        ·have vr:=hv d5x0
         linarith only[h.so,d2x0,d3x1,xmu3,h.b0,h.q.hi,ie,h.pay.pos,uv,d4x0,d2x1,hk,rv,y,d5x0,d1x0,bzero,d3x0]
       ·linarith only[h.q.hK,d2x0,d4x0,h.q.hi,d3x1,xmu3,h.q.he.1,ie,h.pay.pos,bone,ur,d2x1,hk,rv,y,d1x0,d3x0]
      ·linarith only[h.so,d2x0,h.q.hi,d3x1,xmu3,h.b0,h.q.he.1,ie,h.pay.pos,ur,bone,d2x1,hk,rv,y,d1x0,bzero,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have jlz : L<0 ∨ (2*64≤L ∧ L<4*64) ∨ 6*64≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with d0x0|d0x0
    ·rcases step53 r (57) with d1x0|d1x0
     ·linarith only[ie,high.eq,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,d1x0,hg,h.pay.pos,av,d0x0,h.q.hL,h.q.hX,wax1,bzero,wax0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (35) with d4x0|d4x0
        ·linarith only[h.pay.pos,h.q.hv.1,h.so,d2x0,d4x0,d1x0,g0x0,h.b0,ie,cm,d0x0,h.q.hL,h.q.hX,wax1,bzero,wax0]
        ·linarith only[cm,d1x0,h.q.hi,d0x0,h.pay.pos,g0x0,d4x0,d3x0,h.q.ha,high.eq,d2x0,h.q.hL,h.q.hX,wax1,bzero,ie]
       ·linarith only[d3x0,h.so,hg,d2x0,h.q.hi,h.pay.pos,h.q.hc,h.b0,d3x1,wax0,high.eq,d0x0,h.q.hL,h.q.hX,wax1,bzero,ie]
      ·rcases step53 r (59) with d3x0|d3x0
       ·linarith only[h.pay.pos,h.so,d3x0,um,ie,h.q.hc,h.b0,wax0,d2x2,hg,high.eq,d0x0,h.q.hL,h.q.hX,wax1,h.q.hv.1,bzero]
       ·linarith only[h.q.he.1,d3x0,d0x0,cm,uv,g0x0,h.b0,wax0,h.so,h.q.hi,d2x1,h.q.hL,h.q.hX,wax1,h.pay.pos,bzero]
    ·rcases step53 r (57) with d1x0|d1x0
     ·linarith only[d0x0,high.eq,bone,h.q.ha,h.so,h.q.hc,h.b0,av,hg,h.pay.pos,h.q.hv.1,ie,h.q.hL,h.q.hX,wax1,d1x0,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (35) with d4x0|d4x0
        ·linarith only[d0x0,bone,h.so,d3x0,d4x0,d1x0,g0x0,h.b0,ie,cm,h.pay.pos,h.q.hL,h.q.hX,wax1,h.q.hv.1,wax0]
        ·linarith only[cm,d1x0,h.q.hi,d3x0,h.pay.pos,d0x0,g0x0,d4x0,d2x0,h.q.ha,high.eq,bone,h.q.hL,h.q.hX,wax1,ie]
       ·linarith only[h.q.hi,h.so,um,d2x0,wax0,h.q.hc,h.b0,d0x0,d3x2,hg,high.eq,h.pay.pos,h.q.hL,h.q.hX,wax1,bone,h.q.he.1]
      ·exfalso;linarith only[d0x0,un,d2x4]
   ·linarith only[ie,high.eq,h.b0,h.so,h.q.he.1,h.q.hi,h.q.hc,av,h.pay.pos,hg,bone,un,wax1,wax2,wax3,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
     ·rcases step53 r (44) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,d2x0,h.q.ha,high.eq,h.b0,hg,wax0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[d2x0,high.eq,h.pay.pos,d4x0,la,h.q.hc,h.b0,d3x0,d1x0,hg,av,d0x0,h.q.hL,wax1,wax2,bzero,wax0]
        ·exfalso;linarith only[h.q.he.2,high.eq,h.so,d4x2,h.q.hv.1,h.b0,hg,d1x0,h.q.hv.2,wax0]
       ·exfalso;linarith only[h.q.he.2,high.eq,d3x1,d3x3,hg,d1x0,wax0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[d1x0,ie,g0x0,cm,h.b0,h.pay.pos,h.q.he.1,h.q.hi,h.so,d0x0,h.q.hL,wax1,wax2,d2x0,bzero,wax0]
      ·rcases step53 r (46) with d3x0|d3x0
       ·exfalso;linarith only[h.b0,high.eq,h.so,d2x2,ie,d3x0,d1x0,h.q.hv.1,hg,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (23) with d4x0|d4x0
        ·linarith only[h.pay.pos,d2x1,h.so,d3x0,g0x0,uv,cm,h.q.hi,h.b0,d0x0,h.q.hL,wax1,wax2,d4x0,bzero,wax0]
        ·linarith only[d4x0,d2x1,uv,cm,g0x0,h.q.hi,h.q.he.1,h.so,h.b0,d0x0,h.q.hL,wax1,wax2,h.pay.pos,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
     ·rcases step53 r (44) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.ha,high.eq,hg,h.b0,d2x0,wax0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[d2x0,high.eq,h.pay.pos,h.q.ha,la,h.q.hc,h.b0,d3x0,d1x0,d0x0,av,bone,h.q.hL,wax1,wax2,hg,wax0]
       ·exfalso;linarith only[d0x0,d3x4,un]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[d1x0,wax0,d0x0,g0x0,bone,h.b0,h.pay.pos,h.q.he.1,h.q.hi,ie,h.q.hL,wax1,wax2,d2x0,cm,h.so]
      ·linarith only[h.b0,high.eq,h.so,d2x2,h.q.hi,h.q.hc,h.q.he.1,h.pay.pos,d0x0,d2x0,bone,h.q.hL,wax1,wax2,hg,uv,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.pay.floor,h.q.hi,lm,ie,high.eq,g0x0,h.q.he.1,cm,high.w2,av,bone,h.q.hL,h.q.hX,y7,bzero,wax0]
    ·linarith only[ge8,h.pay.floor,ie,lm,h.q.hi,high.eq,g0x0,h.q.he.1,cm,high.w2,av,bone,h.q.hL,h.q.hX,wax1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,g0x1,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G512Psi73psiex403a0n0R:JRulesB72 .e .psi 512 ⟨394833052804360029651689097216,394833052804360029651689097216,-538941160509266080580027356160,84929358016727169092071938040,308131106409259861213709330440,-393060464425987030305781268480,-62723926444924880528081978376,0,14536358492573077281099002985,22188507416060522189134748672,9589078430690866410082779136,-117460410634816291278431859200,-171968182360293047748544261736,0,17007474770887695500600974352,0,1404066517028283625144921696⟩ 11468782060146369256585729506 5622248065652374395080423007:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x3,d1x4]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x3]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[d2x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d2x2,d2x0,un,h.q.hL,z0x1,d0x1,d3x0,d1x1,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,un,erz,h.q.hc,ezr,h.limit,h.q.hv.2,d2x0,h.q.hr,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.1,ezr,d2x2,h.q.hc,erz,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
      ·linarith only[d3x0,d2x0,h.q.hv.1,h.q.hr,h.q.hc,h.q.he.1,erz,ezr,h.q.hv.2,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,d2x0,h.limit,erz,h.q.hv.2,h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d5x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d4x0,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d4x0,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d4x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d4x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d4x0,d1x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,h.q.hv.2,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
       ·linarith only[h.limit,d4x1,erz,h.q.hc,ut,h.q.hv.2,re,h.q.hv.1,d2x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d4x0,erz,d2x3,h.q.hc,ut,h.q.hv.2,re,ezr,d2x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ut,h.limit,h.q.hv.1,d2x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.limit,h.q.he.1,h.q.hc,ut,h.q.hv.2,h.q.hv.1,d2x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
      ·linarith only[d2x3,d3x0,erz,ezr,h.q.hc,h.q.hi,d2x0,un,h.q.he.2,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,d2x2,h.q.hc,erz,ez,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,h.q.he.1,ezr,h.q.hc,hz.hw,d5x0,erz,h.q.hr,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,erz,d5x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.q.hr,hz.hw,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.hv.1,h.q.hv.2,h.q.hc,erz,h.limit,hz.hw,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.limit,h.q.hv.1,h.q.hc,erz,h.q.hv.2,hz.hw,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[vw,vr,h.q.hv.2,d2x2,d3x0,h.q.he.1,d4x0,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,ez,ezr,h.q.hc,vr,d5x0,un,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,ve,ez,h.q.hc,vr,h.q.hi,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,av,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,av,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d2x3,ez,h.q.hc,h.q.hi,av,d3x1,uv,d2x0,h.q.hL,z0x1,d0x1,vr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,h.q.he.1,ezr,h.q.hc,d5x0,erz,h.q.hr,hz.hw,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,hz.hw,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.he.1,d2x3,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[vw,vr,h.q.hv.2,d2x2,d3x0,h.q.he.1,d4x0,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,ve,ezr,h.q.hc,d2x0,d5x0,vr,un,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,ez,vr,h.q.hc,h.q.hi,ve,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,av,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,av,ez,vr,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,ez,d2x3,vr,h.q.hc,h.q.hi,av,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,z0x1,d0x1,d1x2,h.pay.floor,z0x0]
     ·linarith only[h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,rb,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x2,bzero,z0x0]
     ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[ezr,h.q.hv.1,erz,h.q.hc,ez,h.q.he.2,d2x0,un,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[h.q.hv.2,h.q.hv.1,d2x2,h.q.hc,erz,ez,d2x0,ut,d2x3,h.q.hL,z0x1,d0x1,h.q.hr,d1x2,bzero,z0x0]
     ·linarith only[rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,d2x0,ut,d2x3,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,d2x0,un,d2x3,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[hz.hw,ezr,h.q.hc,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,ez,d1x1,bzero,z0x0]
    ·linarith only[hz.hw,ezr,h.q.hc,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,ez,d1x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ezr,h.q.hv.1,erz,h.q.hc,ez,h.q.he.2,d2x0,un,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,d2x2,h.q.hc,erz,ez,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,d2x0,un,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·linarith only[rb,hz.hw,ezr,h.q.hc,h.q.hv.1,h.q.hv.2,um,bone,h.q.hL,z0x1,d0x1,ez,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,kz,d1x1,bzero,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,d1x0,h.q.he.2,h.q.hK,h.q.hc,h.q.hv.2,h.pay.pos,bone,h.q.hL,z0x1,d0x1,uv,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,un,h.pay.pos,av,bone,h.q.hL,z0x1,d0x1,jetCost,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,uv,bone,d0x1,z0x2,d0x2,jetCost,bzero,z0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,av,cm,h.q.hi,uv,bone,h.q.hL,z0x2,d0x1,jetCost,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,bone,cm,uv,h.q.hi,h.q.hL,z0x2,d0x1,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,uv,cm,h.q.hi,bone,h.q.hL,z0x1,d0x1,jetCost,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.2,un,h.pay.pos,av,bone,d1x0,wax1,d0x1,d1x1,lmu,bzero,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,d1x0,wax1,d0x1,d1x1,lmu,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.2,un,h.pay.pos,av,bone,wax3,d1x0,hg,d0x3,d1x3,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,wax3,d1x0,hg,d0x3,d1x3,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.2,un,h.pay.pos,av,bone,hg,d2x0,d0x3,d1x3,lmu,bzero,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,hg,d2x0,d0x3,d1x3,lmu,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,ue,h.pay.pos,av,bone,d1x2,cm,d0x2,re,lmu,bzero,wax2]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d5x0,d2x0,g0x0,h.b0,h.q.he.2,h.pay.pos,bone,d1x2,cm,d0x2,wax0,d6x0,um,bzero,wax2]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
       ·rcases h.fix with d10x0|⟨d10x0,d10x1,d10x2⟩
        ·rcases step53 k (0) with d11x0|d11x0
         ·linarith only[hk,re,d5x0,d11x0,h.b0,g0x0,h.q.hs,h.so,h.pay.pos,ut,d1x2,cm,d0x2,wax0,d10x0,bzero,wax2]
         ·linarith only[hk,d5x0,ue,g0x0,h.q.hi,h.pay.pos,h.q.he.2,d1x2,cm,d0x2,wax0,d11x0,d10x0,bzero,wax2]
        ·rcases h.cash67 with d11x0|⟨d11x0,d11x1⟩
         ·exfalso;linarith only[d11x0,d10x0]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d12x0|d12x0
          ·linarith only[hk,d12x0,h.q.he.2,g0x0,uv,d11x1,d9x0,av,d1x2,cm,d0x2,wax0,d10x0,uk,ur,bzero,wax2]
          ·linarith only[h.so,d5x0,um,d9x0,g0x0,h.b0,hk,h.pay.pos,h.q.he.2,d1x2,cm,d0x2,wax0,h.q.hi,d12x0,bzero,wax2]
       ·rcases step53 k (0) with d10x0|d10x0
        ·linarith only[re,h.q.hi,d5x0,hk,g0x0,h.b0,h.so,h.pay.pos,bone,uk,d1x2,cm,d0x2,wax0,d9x0,d10x0,wax2]
        ·linarith only[hk,re,bone,d5x0,g0x0,h.q.hi,h.pay.pos,d10x0,ue,d1x2,cm,d0x2,wax0,d9x0,h.q.he.2,wax2]
     ·have vr:=hv d5x0
      rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,d5x4,d1x2,cm,d0x2,wax0,d6x0,bzero,wax2]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
       ·exfalso;linarith only[vr,h.q.he.2,d9x0]
       ·linarith only[d9x0,ie,h.q.hi,g0x0,h.b0,h.so,h.pay.pos,uv,d5x4,d1x2,cm,d0x2,wax0,hk,h.q.he.2,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,un,h.b0,h.q.he.2,cm,h.pay.pos,av,bone,y2,re,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.hv.1,d0x0,h.so,h.b0,un,h.q.he.2,h.q.hi,bone,y,h.pay.pos,re,lmu3,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,rv,d0x0,h.so,h.b0,un,h.q.he.2,h.q.hi,bone,y2,h.pay.pos,lmu3,re,y,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,ue,d1x0,d0x0,h.so,h.b0,uv,h.q.he.2,h.q.hi,bone,y2,h.pay.pos,rv,y,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.1,d1x0,h.so,h.b0,un,h.q.he.2,h.q.hi,bone,re,h.pay.pos,lmu2,y,y2,d2x0,av,y3,bzero,g0x0]
     ·linarith only[cm,hk,h.q.hv.1,d1x0,h.so,h.b0,un,h.q.he.2,h.q.hi,bone,y,h.pay.pos,re,lmu2,y2,av,y3,d2x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,rv,d2x0,h.so,h.b0,un,h.q.he.2,h.q.hi,bone,y2,h.pay.pos,lmu,re,y,av,y3,d1x0,bzero,g0x0]
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,cm,h.pay.pos,uv,bone,y2,d3x0,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,g0x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases nearDiv53 nuq2 with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[h.so,d3x0,h.q.hv.2,d5x0,hk,h.b0,h.q.he.2,h.pay.pos,d6x0,bone,d4x1,y2,d7x0,y,d2x0,y3,d1x0,bzero,g0x0]
          ·rcases nearDiv53 nuq with d8x0|⟨d8x0,d8x1⟩
           ·linarith only[h.so,d3x0,h.q.hv.2,d5x0,d7x1,hk,h.b0,h.q.he.2,h.pay.pos,d6x0,bone,d4x1,d8x0,y,d2x0,y3,y2,bzero,g0x0]
           ·rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
            ·rcases step53 k (0) with d10x0|d10x0
             ·linarith only[hk,d3x0,re,d5x0,d10x0,d7x1,h.q.hs,h.so,d6x0,h.pay.pos,d9x0,d4x1,y2,y,h.b0,y3,d8x1,bzero,g0x0]
             ·linarith only[hk,d3x0,d6x0,d5x0,d7x1,d10x0,h.q.hi,h.pay.pos,h.q.he.2,d9x0,d4x1,y2,y,ue,y3,d8x1,bzero,g0x0]
            ·rcases step53 k (0) with d10x0|d10x0
             ·linarith only[d3x0,re,h.b0,h.q.he.1,d7x1,d9x0,hk,h.so,d10x0,h.pay.pos,bone,uk,d4x1,y2,y,ie,y3,d8x1,g0x0]
             ·linarith only[hk,d3x0,re,bone,d5x0,d7x1,d9x0,h.q.hi,h.pay.pos,d10x0,ue,d4x1,y2,y,h.q.he.2,y3,d8x1,g0x0]
         ·rcases nearDiv53 nuq2 with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[h.so,d3x0,h.q.hv.2,bone,hk,h.b0,uv,h.q.he.2,h.pay.pos,d4x1,y2,d7x0,y,d2x0,d6x0,y3,d1x0,bzero,g0x0]
          ·rcases nearDiv53 nuq with d8x0|⟨d8x0,d8x1⟩
           ·linarith only[h.so,d3x0,h.q.hv.2,bone,d7x1,hk,h.b0,uv,h.q.he.2,h.pay.pos,d4x1,d8x0,y,d2x0,d6x0,y3,y2,bzero,g0x0]
           ·rcases h.fix with d9x0|⟨d9x0,d9x1,d9x2⟩
            ·exfalso;linarith only[d6x1,d9x0]
            ·rcases h.cash67 with d10x0|⟨d10x0,d10x1⟩
             ·exfalso;linarith only[d6x1,d10x0]
             ·rcases splitGap53 h.q.hp (by decide) (0) with d11x0|d11x0
              ·linarith only[bone,d3x0,h.q.he.2,d6x4,hk,d7x1,d6x2,uv,d10x1,ut,ur,d11x0,d4x1,y2,y,d6x0,y3,d8x1,g0x0]
              ·linarith only[h.q.hi,d3x0,d11x0,h.q.he.2,bone,d7x1,h.so,h.b0,uv,h.pay.pos,hk,d4x1,y2,y,d6x0,y3,d8x1,bzero,g0x0]
        ·have vr:=hv d5x0
         rcases nearDiv53 nuq2 with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.so,d3x0,h.q.hv.2,hk,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,d5x4,d4x1,y2,d6x0,y,d2x0,y3,d1x0,bzero,g0x0]
         ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[h.so,d3x0,h.q.hv.2,d6x1,hk,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,d5x4,d4x1,d7x0,y,d2x0,y3,y2,bzero,g0x0]
          ·rcases splitGap53 h.q.hp (by decide) (0) with d8x0|d8x0
           ·exfalso;linarith only[vr,h.q.he.2,d8x0]
           ·linarith only[d3x0,d8x0,ie,h.q.hi,d6x1,hk,h.b0,h.so,h.pay.pos,uv,d5x4,d4x1,y2,y,h.q.he.2,y3,d7x1,bzero,g0x0]
       ·linarith only[h.so,d3x0,h.q.hi,d4x1,h.b0,h.q.he.2,h.pay.pos,uv,bone,hk,y2,rv,y,d2x0,ue,y3,d1x0,bzero,d4x0]
       ·linarith only[h.so,d3x0,h.q.hi,d4x1,h.b0,h.q.he.2,h.pay.pos,uv,bone,hk,y2,rv,y,d2x0,ue,y3,d1x0,bzero,d4x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    linarith only[h.so,bone,av,la,h.q.he.2,h.q.hc,h.b0,h.q.hv.2,hg,high.eq,h.pay.pos,wax1,wax2,d0x2,d1x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (229) with d5x0|d5x0
       ·exfalso;linarith only[d5x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
       ·linarith only[h.pay.pos,la,high.eq,d5x0,d4x0,wax0,h.q.hc,h.b0,d2x0,h.q.he.2,hg,av,d3x0,h.q.hL,wax1,d0x1,d1x1,bzero]
      ·rcases step53 r (462) with d5x0|d5x0
       ·linarith only[h.q.he.2,high.eq,h.so,d4x2,h.q.hv.2,h.q.hc,d5x0,h.pay.pos,hg,h.b0,um,d3x0,h.q.hL,wax1,d0x1,d1x1,bzero,wax0]
       ·linarith only[d5x0,h.q.hi,h.q.hv.1,wax0,g0x0,h.b0,uv,h.so,cm,d3x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero,h.q.he.2]
     ·rcases splitGap53 h.q.hp (by decide) (229) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.q.he.2,h.q.ha,h.so,h.b0,hg,h.q.hv.2,d4x0,h.q.hv.1,wax0]
      ·linarith only[d3x0,la,high.eq,d4x0,h.q.ha,wax0,h.q.hc,h.b0,d2x0,h.q.he.2,hg,av,h.pay.pos,h.q.hL,wax1,d0x1,d1x1,bone]
    ·rcases splitGap53 h.q.hp (by decide) (230) with d3x0|d3x0
     ·exfalso;linarith only[high.eq,d3x0,d2x1,d2x3,h.q.he.2,hg,wax0]
     ·linarith only[d2x0,high.eq,h.q.hi,ie,wax0,g0x0,d3x0,h.pay.pos,uv,d2x4,h.q.hL,wax1,d0x1,d2x1,d1x1,bzero,cm]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[h.b0,high.eq,la,d4x0,h.q.hv.2,h.q.hc,h.q.he.2,h.pay.pos,hg,av,d3x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
      ·rcases step53 r (411) with d5x0|d5x0
       ·linarith only[h.q.he.2,high.eq,uv,h.so,d4x2,d5x0,h.q.hc,h.pay.pos,hg,um,d3x0,wax1,wax3,d0x3,h.b0,d1x3,bzero,wax0]
       ·linarith only[d5x0,h.pay.pos,um,h.so,g0x0,h.b0,d2x0,h.q.hi,cm,d3x0,wax1,wax3,d0x3,h.q.he.2,d1x3,bzero,wax0]
     ·linarith only[h.b0,high.eq,la,h.q.ha,h.q.hv.2,h.q.hc,d3x0,h.pay.pos,hg,d2x0,av,bone,wax1,wax3,d0x3,d1x3,h.q.he.2,wax0]
    ·linarith only[ut,high.eq,h.so,d2x1,h.q.hi,h.q.hc,h.pay.pos,h.b0,hg,h.q.he.2,uv,d2x4,wax1,wax3,d0x3,d1x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (178) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d5x0,wax0]
       ·linarith only[cm,high.eq,d5x0,la,d4x0,d2x0,g0x0,h.q.hi,h.b0,h.pay.pos,h.q.he.2,d3x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (179) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.1,h.so,h.q.hv.2,d4x2,high.eq,d5x0,hg,h.q.he.2,h.b0,wax0]
       ·linarith only[h.pay.pos,d5x0,h.q.he.2,h.b0,g0x0,h.so,d3x0,h.q.hi,um,d2x0,h.q.hL,wax2,d0x2,cm,d1x2,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (178) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.2,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d4x0,h.q.hv.1,wax0]
      ·linarith only[cm,high.eq,d4x0,bone,h.q.he.2,d2x0,g0x0,h.q.hi,h.b0,d3x0,av,h.pay.pos,h.q.hL,wax2,d0x2,d1x2,la,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
     ·exfalso;linarith only[d2x1,high.eq,d2x3,h.q.he.2,hg,d3x0,wax0]
     ·linarith only[ie,h.pay.floor,cm,g0x0,d3x0,h.q.hi,uv,av,high.eq,d2x4,h.q.hL,wax2,d0x2,d2x1,d1x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[d2x1,av,h.q.hv.2,high.w2,lm,g0x0,h.q.he.2,cm,high.eq,bone,un,wax1,wax2,d0x2,d1x2,h.pay.floor,wax0]
    ·rcases step53 p (1653) with d3x0|d3x0
     ·linarith only[d2x3,d2x2,h.q.he.2,h.q.hv.1,high.eq,g0x0,cm,ie,d2x0,ut,wax1,wax2,d0x2,d3x0,d1x2,bzero,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 i (0) with d5x0|d5x0
       ·linarith only[d2x3,d2x2,d5x0,cm,d4x0,h.q.ha,g0x0,lm,high.eq,d2x0,ut,wax1,wax2,d0x2,d1x2,bzero,wax0]
       ·linarith only[lm,av,d5x0,d4x0,high.eq,g0x0,cm,d3x0,h.q.he.2,d2x0,un,wax1,wax2,d0x2,d1x2,bzero,wax0]
      ·linarith only[d2x3,d4x0,cm,high.eq,high.w2,h.q.hv.2,g0x0,h.q.he.2,uv,d2x0,wax1,wax2,d0x2,d4x1,d1x2,bzero,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[d2x3,cm,h.q.ha,lm,g0x0,h.q.he.2,d2x1,d3x0,d2x0,ut,wax1,wax2,d0x2,high.eq,d1x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
    ·linarith only[d2x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,wax1,wax2,d0x2,ie,d1x2,bzero,wax0]
    ·linarith only[d2x3,h.q.he.2,cm,d2x1,high.eq,g0x0,h.q.hv.1,lm,d2x0,ut,wax1,wax2,d0x2,ie,d1x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.hv.2,high.w2,h.q.he.2,g0x0,lm,cm,high.eq,bone,un,h.q.hL,y7,d0x1,d1x1,h.pay.floor,wax0]
     ·linarith only[d2x3,high.eq,h.q.he.2,h.q.hv.1,d2x2,g0x0,cm,ie,d2x0,ut,h.q.hL,y7,d0x1,high.w2,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.2,cm,high.w5,high.w2,g0x0,h.q.he.2,h.q.hi,d2x0,ut,h.q.hL,y7,d0x1,high.eq,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,cm,d2x1,h.q.he.2,g0x0,high.eq,lm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.hv.2,high.w2,h.q.he.2,g0x0,cm,high.eq,lm,bone,un,h.q.hL,wax1,d0x1,d1x1,h.pay.floor,ge8]
     ·linarith only[d2x3,high.eq,high.w2,d2x1,h.q.he.2,d2x2,g0x0,cm,h.q.hv.1,av,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,ge8]
     ·linarith only[d2x3,h.q.he.2,cm,high.w5,h.q.hv.2,g0x0,high.w2,h.q.hi,d2x0,ut,h.q.hL,wax1,d0x1,high.eq,d1x1,bzero,ge8]
     ·linarith only[d2x3,lm,h.q.he.2,high.eq,d2x1,g0x0,h.q.hv.1,cm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
     ·linarith only[d2x3,h.q.hv.1,cm,d2x1,h.q.he.2,g0x0,high.eq,lm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[un,high.eq,la,g0x1,d0x0,h.b0,h.q.he.2,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,la,h.b0,h.pay.pos,g0x0,h.q.he.2,bone,un,d0x1,y,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hv.2,high.w2,lm,av,h.q.he.2,g0x0,high.eq,bone,un,h.q.hL,y,y2,y3,h.pay.floor,d0x0]
    ·linarith only[d1x3,d1x2,g0x1,h.q.hv.1,high.eq,h.q.he.2,g0x0,ie,d1x0,ut,h.q.hL,y,y2,high.w2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,high.w2,h.q.hv.2,h.q.he.2,h.q.hi,d1x0,ut,h.q.hL,y,y2,high.eq,y3,bzero,d0x0]
    ·linarith only[d1x3,h.q.hv.1,h.q.he.2,high.eq,lm,d1x1,g0x1,g0x0,d1x0,ut,h.q.hL,y,y2,ie,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,d1x1,high.eq,h.q.he.2,h.q.hv.1,lm,d1x0,ut,h.q.hL,y,y2,ie,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[un,g0x1,la,d0x0,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,av,la,high.eq,high.w2,h.b0,h.q.he.2,g0x0,bone,h.so,d0x1,y,y2,y3,bzero,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hv.1,lm,h.q.he.2,bone,h.pay.floor,av,cm,high.w2,high.eq,h.q.hv.2,h.q.hL,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,g0x1,lm,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.q.hL,y,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
