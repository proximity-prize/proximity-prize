import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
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
theorem G512Psi73psidx1153a0n0R:JRulesB72 .d .psi 512 ⟨421072896,421072896,-802616320,123302204,278005956,-401308160,-71578820,0,333092710,802616320,7296512,-91206400,-166546355,9010505,16253618,0,648483⟩ 15949256 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 512≤z ∨ 4*(k-r+w)≤ -3*512 ∨ (4*(k-r+w)= -2*512 ∧ 4*512≤yJ ∧ -4*512≤yW) ∨ (4*(k-r+w)= -512 ∧ 2*512≤yJ) ∨ 0≤4*(k-r+w):=by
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
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d1x0,un,h.cz,z0x1,z0x3,d0x3,bzero]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,h.cz,z0x1,z0x3,d0x3,d1x0]
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x4,bzero,d0x3]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,z0x1,d0x1,h.pay.floor,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,d1x0,h.q.hc,d1x1,uv,h.q.he.1,h.cz,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[d1x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d2x0,bzero,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,ezr,h.q.hr,h.q.he.1,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[h.q.hr,erz,h.q.hv.2,h.q.hc,h.limit,un,d2x1,ezr,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
     ·linarith only[d2x0,ut,ezr,d1x2,h.q.hc,erz,h.q.he.1,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,erz,un,h.q.hc,h.q.he.1,h.q.hv.1,ezr,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,erz,h.limit,h.q.hc,h.q.he.1,h.q.hv.1,un,d1x0,h.cz,h.q.hL,z0x1,d0x1,ezr,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d4x0,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.limit,ezr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x1,erz,h.q.hc,ezr,h.q.hv.2,h.q.he.1,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
       ·linarith only[d1x3,d4x0,erz,h.q.hc,ezr,h.q.hr,h.q.he.1,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[av,h.q.he.1,ezr,h.q.hc,d3x0,d4x0,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
       ·linarith only[re,h.q.he.1,d4x0,d3x0,erz,h.q.hc,d2x0,h.q.hi,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,erz,h.q.he.1,h.q.hc,un,ezr,d1x0,h.q.hr,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,d3x0,erz,h.q.hr,re,h.q.hc,d2x0,d1x3,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,d3x0,re,erz,h.q.hr,h.q.hc,d2x0,d1x2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,d2x1,bzero,z0x0]
    ·linarith only[d1x3,ut,ez,ezr,erz,h.q.hc,d1x2,h.q.he.1,d1x0,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d3x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x0,h.q.he.1,ezr,h.q.hc,hz.hw,d4x0,erz,h.q.hr,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hr,ezr,h.q.hc,h.q.he.1,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,erz,h.q.he.1,h.q.hc,h.q.hr,ezr,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.q.hr,d2x0,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,re,h.q.hr,h.q.hc,erz,h.limit,d2x0,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,erz,h.q.hr,d2x0,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[vw,vr,h.q.hv.2,d1x2,d2x0,h.q.he.1,d3x0,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·linarith only[d1x3,d3x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,z0x1,d0x1,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d3x0,h.q.he.1,erz,ut,h.q.hc,h.q.hr,ezr,d1x0,h.cz,h.q.hL,z0x1,d0x1,d4x0,bzero,z0x0]
       ·linarith only[h.limit,d4x0,h.q.he.1,h.q.hc,h.q.hr,h.q.hv.2,ezr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d3x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d4x0,bzero,z0x0]
       ·linarith only[d4x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
      ·linarith only[d1x3,d3x0,d2x0,h.q.hv.2,h.q.hc,erz,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d3x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d1x3,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d4x0,bzero,z0x0]
       ·linarith only[d4x0,h.q.hr,d2x0,h.q.hv.2,h.q.hc,erz,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,re,bzero,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d3x0,h.q.he.1,d1x3,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,d4x0,bzero,z0x0]
       ·linarith only[d4x0,d2x0,h.limit,h.q.hv.2,h.q.hc,erz,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,erz,ut,vr,h.q.hv.2,h.q.hc,h.q.hi,d1x0,ez,h.cz,h.q.hL,z0x1,d0x1,d2x1,bzero,z0x0]
   ·linarith only[d0x1,ezr,h.q.hc,erz,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,h.q.hv.1,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,z0x1,d0x1,h.pay.floor,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,d1x0,h.q.hc,d1x1,uv,h.q.he.1,h.cz,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.q.hi,d1x0,un,h.q.he.1,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,ut,ez,ezr,erz,h.q.hc,d1x2,h.q.he.1,d1x0,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
    ·linarith only[d1x3,rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,erz,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,ezr,h.q.hc,erz,h.q.hv.2,um,bone,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x2,uk,bzero,z0x0]
   ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,uk,bzero,z0x0]
   ·rcases cashZ with d1x0|d1x0|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exfalso;linarith only[kwz,d4x0,h.q.hv.1,ez,d0x0]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with d5x0|d5x0
        ·linarith only[h.q.he.2,d1x0,ut,h.q.hc,h.q.hi,h.q.hK,h.pay.pos,d3x0,d2x0,kwz,h.q.hL,z0x1,d0x1,bzero,d5x0]
        ·linarith only[d3x0,d1x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,ut,d4x0,h.q.hL,z0x1,d0x1,h.q.he.2,bzero,d5x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,d5x0,ez,d0x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d3x0,d4x0,d6x0]
         ·rcases splitMultiple53 hb0 (by decide) (-3) with d7x0|d7x0
          ·linarith only[d2x0,h.q.he.2,d1x0,uk,h.q.hc,h.q.hi,d6x0,h.pay.pos,bone,kwz,h.q.hL,z0x1,d0x1,h.q.hK,d7x0]
          ·linarith only[d6x0,d4x0,d1x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,bone,d5x0,h.q.hL,z0x1,d0x1,h.q.he.2,d7x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d3x0,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (127) with d6x0|d6x0
         ·exfalso;linarith only[kwz,h.q.hv.1,ez,d6x0,d0x0]
         ·linarith only[h.q.he.2,d5x1,d6x0,d1x0,h.q.hi,h.q.hc,d4x4,bone,av,d2x0,h.q.hL,z0x1,d0x1,um,bzero,d0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,ut,ez,d1x0,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,d2x0,d2x4,h.q.hL,z0x1,d0x1,bzero,d0x0]
      ·rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x1,ve,d4x0,d0x0]
       ·linarith only[ez,ut,d1x0,h.q.hi,h.q.hc,d2x0,h.pay.pos,d2x4,d4x0,h.q.hL,z0x1,d0x1,bzero,kz]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x1,uk,bzero,d1x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d1x2,uk,d0x0,bzero]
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
    ·linarith only[h.q.hi,d1x0,ie,h.q.he.2,h.q.hc,uk,h.pay.pos,bone,h.cz,h.q.hL,z0x1,d0x1,uv,bzero,hg]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,h.pay.pos,av,bone,h.cz,h.q.hL,z0x1,d0x1,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x2,h.q.he.1,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x2,h.q.he.1,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,bone,h.cz,d0x1,z0x2,d0x2,h.q.he.1,bzero,z0x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d1x0,av,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,d2x0,un,h.cz,d0x1,z0x2,d0x2,bzero,d0x0]
     ·linarith only[d2x0,h.so,d1x0,bone,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,un,h.pay.pos,h.cz,d0x1,z0x2,d0x2,av,d0x0]
   ·linarith only[hw,h.pay.floor,ie,her,h.q.hc,av,cm,h.q.hi,uv,bone,h.cz,h.q.hL,z0x2,d0x1,h.q.he.2,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,her,h.q.hc,bone,cm,uv,h.q.hi,h.cz,h.q.hL,z0x2,d0x1,h.q.he.2,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,her,h.q.hc,uv,cm,h.q.hi,bone,h.cz,h.q.hL,z0x1,d0x1,h.q.he.2,bzero,z0x0]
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
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,d0x0,wax1,d0x1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,d0x0,wax1,d0x1,lmu,h.q.he.1,bzero,hg]
     ·have d3x0:=d1x0
      linarith only[h.so,d2x0,h.q.hi,hk,h.q.hc,h.b0,h.pay.pos,uv,bone,h.cz,ie,wax1,d0x1,d0x0,h.q.he.1,d3x0,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,wax3,d0x0,hg,d0x3,d2x0,bzero,wax1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,wax3,lmu,cm,d0x3,h.q.he.1,bzero,d2x0]
     ·have d3x0:=d1x0
      linarith only[h.so,h.q.hi,hk,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,wax3,d0x0,hg,d0x3,d2x0,h.q.he.1,d3x0,bzero]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,hg,d1x0,d0x3,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,cm,d1x0,d0x3,h.q.he.1,lmu,bzero,wax3]
     ·have d3x0:=d1x0
      linarith only[h.so,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,hg,hk,d0x3,d2x0,h.q.he.1,d3x0,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,re,h.so,uk,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,h.q.hr,cm,d0x2,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,ur,d5x0,h.cz,d0x2,wax0,rv,cm,bzero,wax2]
     ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,h.q.hi,h.q.hc,ie,h.pay.pos,bone,ur,h.cz,d0x2,wax0,rv,cm,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,h.cz,y2,y,hL,lmu2,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,h.cz,y,h.pay.pos,lmu2,lmu,y2,av,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,h.cz,y2,h.pay.pos,lmu,h.q.hr,y,av,bzero,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,h.cz,y2,rv,y,lmu2,d1x0,ur,bzero,g0x0]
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
  ·have fresh73:4*(k-r+w)≤2*512 ∨ 4*(k-r+w)=3*512 ∧ -3*512≤yW ∨ 4*512≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,wax2,d0x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases fresh73 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,wax0]
    ·linarith only[ie,high.eq,av,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,h.pay.pos,hg,bone,un,h.cz,h.q.hL,wax1,d1x1,bzero,wax0]
    ·exfalso;linarith only[wax0,d1x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,hg,av,bone,un,h.cz,wax1,wax3,d0x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases step53 r (358) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d3x0,wax0]
      ·exfalso;linarith only[h.q.hv.1,high.eq,d3x0,hg,h.q.ha,h.so,d2x0,ie,h.b0,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with d5x0|d5x0
        ·linarith only[h.q.hi,h.pay.pos,h.so,cm,h.q.hc,h.b0,d4x0,d5x0,d2x0,d3x0,d1x0,h.cz,h.q.hL,wax2,d0x2,bzero,wax0]
        ·rcases step53 k (333) with d6x0|d6x0
         ·linarith only[d6x0,cm,d3x0,h.pay.pos,h.q.hc,h.b0,d5x0,h.so,ie,d1x0,h.cz,h.q.hL,wax2,d0x2,h.q.hv.1,bzero,wax0]
         ·linarith only[cm,d5x0,h.pay.pos,h.q.hi,h.q.hc,d4x0,h.q.he.1,d3x0,d1x0,h.cz,h.q.hL,wax2,d0x2,d6x0,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (179) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,high.eq,d4x1,d5x0,d4x3,hg,wax0]
        ·linarith only[high.eq,h.pay.floor,uv,d5x0,h.q.hi,g0x0,d4x0,ie,cm,d1x0,h.cz,h.q.hL,wax2,d0x2,d4x1,bzero,wax0]
      ·rcases step53 k (333) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,d5x0,h.q.hv.1,d4x0,h.so,h.b0,d3x2,ie,hg,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (179) with d6x0|d6x0
         ·exfalso;linarith only[high.eq,h.q.he.2,h.b0,d6x0,h.q.hv.1,h.so,d3x2,h.q.hv.2,hg,wax0]
         ·linarith only[d4x0,cm,h.q.hv.1,d5x0,h.q.hc,h.so,h.b0,d6x0,uv,h.pay.pos,d1x0,h.cz,h.q.hL,wax2,d0x2,bzero,wax0]
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases step53 r (360) with d6x0|d6x0
         ·exfalso;linarith only[d3x2,d6x0,high.eq,d4x0,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (180) with d7x0|d7x0
          ·linarith only[d5x2,d6x0,d4x0,high.eq,h.q.hi,cm,h.q.hc,d7x0,d5x1,uv,wax0,h.cz,h.q.hL,wax2,d0x2,bone,d1x0]
          ·linarith only[d5x2,h.q.hi,high.eq,d7x0,ie,h.q.hc,d3x0,cm,uv,bone,h.cz,h.q.hL,wax2,d0x2,d4x0,d1x0,wax0]
    ·rcases step53 r (358) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.2,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d3x0,h.q.hv.1,wax0]
      ·exfalso;linarith only[h.q.hv.1,high.eq,d3x0,hg,h.q.ha,d2x0,ie,h.b0,h.so,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with d5x0|d5x0
        ·linarith only[h.q.hi,h.pay.pos,h.so,bone,h.q.hc,h.b0,d3x0,d5x0,d1x0,d4x0,d2x0,h.cz,h.q.hL,wax2,d0x2,cm,wax0]
        ·rcases step53 k (333) with d6x0|d6x0
         ·linarith only[d6x0,bone,d4x0,h.pay.pos,h.q.hc,h.b0,d5x0,h.so,d1x0,ie,h.cz,h.q.hL,wax2,d0x2,h.q.hv.1,cm,wax0]
         ·linarith only[cm,d5x0,d4x0,h.pay.pos,h.q.hi,h.q.hc,d3x0,bone,d1x0,h.q.he.1,h.cz,h.q.hL,wax2,d0x2,d6x0,wax0]
       ·rcases step53 k (333) with d5x0|d5x0
        ·linarith only[high.eq,ie,d1x0,h.b0,h.q.hv.1,d5x0,h.q.hc,h.so,d4x2,um,h.pay.pos,h.cz,h.q.hL,wax2,d0x2,bone,hg,wax0]
        ·linarith only[high.eq,d1x0,d5x0,d4x2,h.q.hc,d3x0,h.q.hi,hg,um,h.pay.pos,h.cz,h.q.hL,wax2,d0x2,bone,h.q.he.1,wax0]
      ·exfalso;linarith only[d1x0,un,d3x4]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,av,h.q.he.1,high.w2,lm,g0x0,ie,cm,high.eq,bone,h.q.hi,h.cz,wax1,wax2,d0x2,h.pay.floor,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·linarith only[d1x3,av,h.q.hv.2,d1x1,lm,h.q.hc,hg,h.q.he.2,d1x0,un,h.cz,wax1,wax2,d0x2,d2x0,bzero,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (1679) with d4x0|d4x0
       ·linarith only[d1x3,ie,d3x0,d4x0,high.eq,g0x0,d1x1,cm,d1x0,ut,h.cz,wax1,wax2,d0x2,d2x0,bzero,wax0]
       ·linarith only[high.eq,h.q.he.1,d3x0,d2x0,g0x0,cm,d4x0,h.q.hi,d1x0,ut,h.cz,wax1,wax2,d0x2,d1x1,bzero,wax0]
      ·linarith only[d1x3,h.q.hi,high.w2,d3x0,high.eq,g0x0,ie,cm,uv,d1x0,h.cz,wax1,wax2,d0x2,d3x1,bzero,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[d1x3,cm,h.q.ha,lm,g0x0,h.q.hi,d1x1,d2x0,d1x0,ut,h.cz,wax1,wax2,d0x2,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,h.cz,wax1,wax2,d0x2,ie,bzero,wax0]
    ·linarith only[d1x3,h.q.he.1,cm,d1x1,high.eq,g0x0,h.q.hi,lm,d1x0,ut,h.cz,wax1,wax2,d0x2,ie,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,h.q.he.1,high.w2,ie,g0x0,lm,cm,high.eq,bone,h.q.hi,h.cz,h.q.hL,y7,d0x1,h.pay.floor,wax0]
     ·linarith only[d1x3,high.eq,h.q.hi,d1x1,h.q.he.1,g0x0,cm,ie,d1x0,ut,h.cz,h.q.hL,y7,d0x1,high.w2,bzero,wax0]
     ·linarith only[d1x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,lm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,high.eq,bzero,wax0]
     ·linarith only[d1x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,ie,bzero,wax0]
     ·linarith only[d1x3,h.q.hi,cm,d1x1,h.q.he.1,g0x0,high.eq,lm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,ie,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[ge8,h.pay.floor,lm,bone,h.q.hi,av,h.q.hc,ie,cm,high.w2,high.eq,h.cz,h.q.hL,wax1,d0x1,uv,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,y,y2,bzero,g0x0]
