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
theorem G128Psi73psidx301a0n0Y1:JRulesB72 .d .psi 128 ⟨257319011253087488,257319011253087488,-377127034153337600,68575634832811364,175014684848645276,-243590319681456640,-40306468573463580,0,6236055000412442,377127034153337600,5664054078596608,-67354108137590848,-105602190146982420,6825355986729767,10185319065043167,1467070342204794,0⟩ 10076617143365895 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ ∧ -4*128≤yW) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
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
    ·linarith only[z0x0,h.q.hi,erz,h.q.hv.1,h.q.hc,ezr,h.pay.pos,d1x0,h.cz,z0x1,z0x2,d0x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,h.cz,z0x1,z0x2,d0x3,d1x0]
   ·linarith only[z0x0,un,h.q.hi,erz,h.q.hc,re,ezr,h.pay.pos,bone,z0x1,z0x2,d0x4,bzero,d0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,d2x1,z0x0]
     ·linarith only[d2x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,d0x1,h.q.hL,h.q.hX,d2x2,z0x0]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.cz,h.q.hL,h.q.hX,d1x1,ezr,d0x0,z0x0]
     ·linarith only[d0x0,h.limit,ez,ezr,d2x0,h.q.hc,d2x1,un,h.q.he.1,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hi,bzero,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d3x0,d2x1]
      ·linarith only[d2x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d2x2,d2x0,un,h.cz,h.q.hL,h.q.hX,d1x1,d3x0,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,bzero,z0x0]
      ·linarith only[d3x0,un,h.q.hv.2,h.q.hc,ezr,h.limit,d3x1,d2x0,erz,h.cz,h.q.hL,h.q.hX,d1x1,h.q.he.1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.q.hv.1,ezr,d2x0,h.q.hc,erz,h.q.he.1,d2x2,ut,h.cz,h.q.hL,h.q.hX,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,un,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,bzero,z0x0]
      ·linarith only[d3x0,d2x0,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,h.q.hv.2,h.cz,h.q.hL,h.q.hX,d1x1,ezr,bzero,z0x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d5x0,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,h.q.he.1,h.q.hr,erz,h.q.hc,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d6x0,bzero,z0x0]
         ·linarith only[h.limit,d6x1,h.q.hr,h.q.hv.2,h.q.hc,h.q.hv.1,erz,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.he.1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.hv.2,h.q.hc,h.q.hv.1,h.limit,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,h.q.hv.1,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d2x3,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,d4x1,bzero,z0x0]
      ·linarith only[d2x3,d3x0,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,d1x1,ezr,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,d2x0,erz,h.q.hc,d2x2,ez,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d2x3,d2x0,ezr,h.q.he.1,h.q.hc,hz.hw,d4x0,h.q.hr,erz,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,erz,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,erz,d4x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d2x3,d4x0,h.q.he.1,h.q.hv.1,h.q.hc,erz,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.he.1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,hz.hw,erz,h.q.hc,h.limit,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.he.1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.he.1,uv,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,d3x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d2x3,d2x0,ezr,hz.hw,h.q.hc,d5x0,d4x0,h.q.hr,h.q.he.1,h.cz,h.q.hL,h.q.hX,d1x1,erz,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,erz,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d2x3,d4x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d2x3,d4x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.he.1,hz.hw,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hr,hz.hw,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.he.1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.he.1,uv,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,d3x1,bzero,z0x0]
    ·linarith only[d1x1,h.q.hr,ez,az,hz.hw,h.q.hc,erz,h.q.hv.2,bone,d0x0,h.q.hL,h.q.hX,d1x2,ezr,bzero,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,d2x1,z0x0]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.cz,h.q.hL,h.q.hX,d1x1,ezr,d0x0,z0x0]
     ·linarith only[d0x0,h.limit,ez,ezr,d2x0,h.q.hc,d2x1,un,h.q.he.1,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hi,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,d2x0,erz,h.q.hc,d2x2,ez,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,bzero,z0x0]
     ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,ezr,d2x0,un,h.q.he.1,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,bzero,z0x0]
     ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,ezr,d2x0,un,h.q.he.1,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,bzero,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,d1x1,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,d2x1,erz,z0x0]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[d0x0,h.q.hr,ez,az,hz.hw,h.q.hc,erz,h.q.hv.2,bone,h.cz,h.q.hL,h.q.hX,d1x1,ezr,bzero,z0x0]
  ·rcases cashZ with d0x0|d0x0|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|d0x0
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d1x1,d1x2,kz,bzero,z0x0]
    ·linarith only[d0x0,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,d1x2,kz,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exfalso;linarith only[kwz,d4x0,h.q.hv.1,ez,d1x0]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with d5x0|d5x0
        ·linarith only[h.q.he.2,d0x0,ut,h.q.hc,h.q.hi,h.q.hK,h.pay.pos,d3x0,d2x0,kwz,h.q.hL,h.q.hX,d1x1,bzero,d5x0]
        ·linarith only[d3x0,d0x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,ut,d4x0,h.q.hL,h.q.hX,d1x1,h.q.he.2,bzero,d5x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,d5x0,ez,d1x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d3x0,d4x0,d6x0]
         ·rcases splitMultiple53 hb0 (by decide) (-3) with d7x0|d7x0
          ·linarith only[d2x0,h.q.he.2,d0x0,h.q.hc,h.q.hi,d6x0,h.pay.pos,bone,kwz,h.q.hL,h.q.hX,d1x1,h.q.hK,un,d7x0]
          ·linarith only[d6x0,un,d0x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,bone,d5x0,h.q.hL,h.q.hX,d1x1,h.q.he.2,d7x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d3x0,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (31) with d6x0|d6x0
         ·exfalso;linarith only[kwz,h.q.hv.1,ez,d6x0,d1x0]
         ·linarith only[h.q.he.2,d5x1,d6x0,d0x0,h.q.hi,h.q.hc,d4x4,bone,av,d2x0,h.q.hL,h.q.hX,d1x1,d4x0,bzero,d1x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,ez,d0x0,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,uv,d2x4,h.q.hL,h.q.hX,d1x1,d2x0,bzero,d1x0]
      ·linarith only[uv,ez,d0x0,h.q.hi,h.q.hc,kz,d3x1,h.pay.pos,d2x0,d2x4,h.q.hL,h.q.hX,d1x1,bzero,d1x0]
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d1x1,kz,bzero,d0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d0x2,kz,d0x0,bzero]
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,d1x1,d1x2,kz,z0x0,bzero]
    ·linarith only[d1x1,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,d1x2,kz,z0x0,bzero]
    ·exfalso;linarith only[d0x0,d1x0]
   ·exfalso;linarith only[d0x0,z0x0]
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
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,d0x0,ie,h.q.he.2,h.q.hc,uk,h.pay.pos,bone,h.cz,h.q.hL,h.q.hX,d1x1,uv,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.hi,h.q.hc,h.b0,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d1x2,h.q.he.1,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,h.q.hi,h.so,h.q.hv.1,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d1x1,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d1x2,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d1x2,h.q.he.1,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d1x2,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,bone,h.cz,d1x1,h.q.hX,d2x2,h.q.he.1,bzero,d1x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,h.q.he.1,bzero,ef]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[h.pay.pos,h.so,d0x0,av,h.q.hv.1,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,d3x0,un,h.cz,d1x1,h.q.hX,d2x2,bzero,d1x0]
      ·linarith only[d3x0,h.so,d0x0,bone,h.q.hv.1,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,un,h.pay.pos,h.cz,d1x1,h.q.hX,d2x2,av,d1x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.floor,d0x0,av,ie,h.q.hi,hw,her,cm,h.q.he.2,un,bone,h.cz,h.q.hL,h.q.hX,d2x1,bzero,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,d0x0,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,h.q.hX,d1x1,bzero,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[h.pay.floor,d0x0,av,ie,her,h.q.he.2,hw,cm,h.q.hi,bone,un,h.cz,h.q.hL,h.q.hX,d1x1,bzero,z0x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,d0x0,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,h.q.hX,d1x1,bzero,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[z0x0,h.pay.floor,ie,un,hw,her,h.q.he.2,av,cm,d0x0,h.q.hi,bone,h.cz,h.q.hL,h.q.hX,d1x1,bzero]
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
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,wax0,hX,d3x1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,wax0,hX,d4x1,lmu,h.q.he.1,bzero,hg]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      exfalso;linarith only[d1x1,wax0,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,wax0,hg,d3x3,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,wax0,hg,d4x3,xmu,h.q.he.1,bzero,wax1]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exfalso;linarith only[d1x1,wax0,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,hg,d0x0,xmu,d3x3,lmu,bzero]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      rcases step53 k (21) with d6x0|d6x0
      ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
       ·linarith only[hk,ie,h.so,g0x0,lmu,h.b0,d1x0,d6x0,h.pay.pos,d7x0,ut,h.cz,d0x0,xmu,d4x3,h.q.hv.1,cm,bzero]
       ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
        ·exfalso;linarith only[d7x0,d8x0]
        ·rcases step53 a (5) with d9x0|d9x0
         ·rcases splitGap53 h.q.hp (by decide) (31) with d10x0|d10x0
          ·linarith only[um,hk,h.q.he.2,d1x0,g0x0,lmu,h.b0,h.q.hv.2,h.so,h.pay.pos,h.cz,d0x0,xmu,d4x3,bone,d10x0,cm,bzero]
          ·linarith only[ie,hk,g0x0,d6x0,wax2,h.b0,h.pay.pos,bone,d10x0,h.cz,uv,wax1,d4x3,h.so,h.q.hv.1,cm,bzero]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
          ·exfalso;linarith only[ay,d9x0,d10x0]
          ·rcases splitGap53 h.q.hp (by decide) (31) with d11x0|d11x0
           ·linarith only[hk,h.q.he.2,d11x0,g0x0,lmu,h.b0,h.q.hv.2,h.pay.pos,d1x0,um,h.cz,d0x0,xmu,d4x3,h.so,bone,cm,bzero]
           ·linarith only[d10x0,hk,g0x0,d6x0,h.q.hv.1,wax2,h.b0,d11x0,d8x1,um,bone,h.cz,ie,wax1,d4x3,ya,h.so,cm,bzero]
      ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
       ·linarith only[d6x0,hk,h.q.he.1,d7x0,wax0,h.q.hc,h.q.hi,h.pay.pos,bone,h.cz,d0x0,xmu,d4x3,lmu,um,hg,bzero]
       ·have vr:=hv d7x0
        linarith only[h.so,hk,ut,wax0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pos,uv,d7x4,h.cz,d0x0,xmu,d4x3,lmu,hg,bzero]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exfalso;linarith only[d1x1,wax0,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,g0x0,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,h.q.hr,cm,d3x2,xmu,lmu,bzero]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·linarith only[hk,h.q.hs,h.q.he.1,d6x0,g0x0,h.q.hr,h.q.hi,h.pay.pos,d5x0,h.cz,wax1,d3x2,wax0,ur,cm,bzero]
      ·have vr:=hv d6x0
       linarith only[h.so,hk,uv,g0x0,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,h.cz,wax1,d3x2,wax0,rv,cm,bzero]
     ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,h.q.hi,g0x0,un,ie,h.pay.pos,bone,h.cz,wax1,d3x2,wax0,rv,cm]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,h.cz,y2,hX,hL,lmu3,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,h.cz,y2,h.pay.pos,h.q.hr,xmu3,av,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,h.cz,xmu3,h.pay.pos,lmu2,y2,av,lmu3,bzero,g0x0]
     ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,h.cz,y2,d1x0,xmu3,lmu3,h.q.he.1,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·linarith only[d1x0,h.q.he.1,lmu2,h.q.ha,d2x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,h.cz,h.so,xmu2,y2,hk,bzero,g0x0]
     ·linarith only[h.so,d1x0,h.q.hi,xmu3,ie,h.b0,h.q.he.1,cm,h.pay.pos,bone,h.cz,d1x1,hk,rv,y2,ur,d2x0,bzero,g0x0]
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
  ·have fresh73:4*(k-r+w)≤2*128 ∨ 4*(k-r+w)=3*128 ∧ -3*128≤yW ∨ 4*128≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,d0x2,bzero,wax0]
   ·rcases fresh73 with d0x0|⟨d0x0,d0x1⟩|d0x0
    ·exfalso;linarith only[d0x0,wax0]
    ·linarith only[h.q.hv.1,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d0x1,bzero,wax0]
    ·exfalso;linarith only[wax0,d0x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,av,bone,un,h.cz,wax1,wax2,d1x3,hg,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases step53 r (89) with d2x0|d2x0
     ·linarith only[h.q.hv.1,h.so,d2x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,d1x0,h.cz,h.q.hL,wax1,d0x2,bzero,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 k (83) with d5x0|d5x0
        ·linarith only[ie,h.pay.pos,h.q.hv.1,d5x0,g0x0,h.b0,cm,d2x0,h.so,d3x0,d1x0,h.cz,h.q.hL,wax1,d0x2,bzero,wax0]
        ·linarith only[h.q.he.1,h.q.hi,d2x0,d3x0,g0x0,d4x0,cm,h.pay.pos,d5x0,d1x0,h.cz,h.q.hL,wax1,d0x2,bzero,wax0]
       ·linarith only[ie,high.eq,h.q.hi,h.so,d4x1,h.pay.pos,h.q.hc,d4x0,h.b0,hg,d3x0,d1x0,h.cz,h.q.hL,wax1,d0x2,bzero,wax0]
      ·rcases step53 r (91) with d4x0|d4x0
       ·linarith only[high.eq,h.so,d3x2,h.q.hv.1,h.q.hc,d4x0,ie,hg,h.b0,um,d1x0,h.cz,h.q.hL,wax1,d0x2,h.pay.pos,bzero,wax0]
       ·linarith only[d4x0,h.q.hv.1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.b0,d1x0,h.cz,h.q.hL,wax1,d0x2,h.pay.pos,bzero,wax0]
    ·rcases step53 r (89) with d2x0|d2x0
     ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d1x0,un,ie,h.cz,h.q.hL,wax1,d0x2,d2x0,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (83) with d4x0|d4x0
       ·linarith only[ie,d1x0,bone,d4x0,g0x0,h.b0,cm,d2x0,h.so,un,h.pay.pos,h.cz,h.q.hL,wax1,d0x2,h.q.hv.1,wax0]
       ·linarith only[bone,h.q.hi,d2x0,d4x0,g0x0,d3x0,cm,d1x0,un,h.pay.pos,h.cz,h.q.hL,wax1,d0x2,h.q.he.1,wax0]
      ·exfalso;linarith only[d1x0,un,d3x4]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      linarith only[d0x1,cm,high.eq,ie,bone,g0x0,lm,d1x1,high.w2,h.q.he.1,av,h.cz,wax1,h.q.hX,d2x2,h.q.hi,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exfalso;linarith only[d0x3,h.q.hv.1,h.q.hv.2,d0x1,d3x0,high.eq,g0x0,h.q.he.2,d2x0,wax0]
      ·linarith only[av,d0x2,d2x0,h.q.ha,high.eq,h.q.hc,hg,d3x0,h.q.hv.2,d0x0,h.q.hv.1,h.cz,wax1,h.q.hX,d1x2,bzero,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (399) with d4x0|d4x0
       ·linarith only[d0x3,high.eq,d3x0,d4x0,ie,g0x0,d0x1,cm,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,d2x0,bzero,wax0]
       ·linarith only[high.eq,h.q.he.1,d3x0,d2x0,g0x0,cm,d4x0,h.q.hi,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,d0x1,bzero,wax0]
      ·linarith only[d0x3,high.eq,high.w2,d3x0,h.q.hi,g0x0,ie,cm,uv,d0x0,h.cz,wax1,h.q.hX,d1x2,d3x1,bzero,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.cz,wax1,h.q.hX,d2x2,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.q.he.1,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,ie,bzero,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[d0x3,h.q.he.1,h.q.hv.1,d0x1,high.eq,g0x0,cm,lm,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,ie,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x1,cm,high.eq,ie,bone,g0x0,lm,d1x1,high.w2,h.q.he.1,av,h.cz,h.q.hL,h.q.hX,d2x1,h.q.hi,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,high.eq,h.q.hi,d0x1,h.q.he.1,g0x0,cm,h.q.hv.1,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,high.w2,bzero,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,high.eq,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,bzero,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,bzero,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x1,cm,h.q.he.1,ie,high.eq,g0x0,bone,d1x1,high.w2,lm,av,h.cz,h.q.hL,h.q.hX,d2x1,h.q.hi,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,high.eq,h.q.hv.1,d0x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,bzero,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x3,h.q.hi,cm,h.q.ha,g0x0,lm,d0x1,d1x0,d0x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,high.eq,bzero,ge8]
      ·exfalso;linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.q.hv.1,cm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,bzero,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hv.1,d0x0,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,bone,un,h.cz,d0x1,h.q.hX,y2,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hi,h.pay.floor,h.q.he.1,lm,high.w2,ie,g0x0,bone,av,h.cz,h.q.hL,h.q.hX,y2,high.eq,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d3x0,lm,d1x1,g0x0,high.eq,h.q.ha]
      ·linarith only[d1x3,high.eq,d3x0,g0x1,ie,g0x0,d1x2,high.w2,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,d2x0,bzero,d0x0]
     ·linarith only[d1x3,d1x1,h.q.hi,g0x1,d2x0,d1x2,g0x0,high.eq,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,ie,bzero,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[d1x3,g0x1,g0x0,h.q.ha,lm,h.q.hi,d1x1,d2x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,high.eq,bzero,d0x0]
     ·exfalso;linarith only[d2x0,d1x2,h.q.hi,h.q.he.2,high.w2,d2x1]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,d1x1,g0x0,g0x1,ie,h.q.he.1,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.he.1,d1x1,ie,high.eq,g0x0,h.q.hv.1,lm,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.he.1,d0x0,h.q.hv.1,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.ha,high.eq,h.q.he.1,h.b0,ie,g0x0,d1x0,h.so,h.cz,d0x1,d0x2,y2,bzero,d0x0]
    ·linarith only[d1x0,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,bone,h.so,un,h.pay.pos,h.cz,d0x1,d0x2,y2,h.q.hv.1,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,ie,high.eq,h.pay.floor,h.q.he.1,cm,high.w2,av,bone,h.cz,h.q.hL,h.q.hX,y2,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,g0x0]
