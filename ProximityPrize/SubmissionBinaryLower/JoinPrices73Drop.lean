import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payDrop72x259a0r0:MixRules62 .psi 256 ⟨2993590707,2607051856,-3263948999,561219163,2078092411,-2639311174,-453459138,0,40000000000,5278622468,65367833,97300588,-1127224950,40000000010,110189974,2092183,0⟩ 113364785:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=rootZero73 (by decide) z0x0 mix (by decide)
   obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixZ
   linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,un,yn,ezr,erz,z0x0,z0x1,z0x2,d0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,re,av,ezr,erz,hz.hw,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
      try simp only[TSpec62,psiSpec] at mixZ
      obtain ⟨d3x0,d3x1⟩:=mixZ
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x2,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
      ·exfalso;linarith only[d1x0,d4x0]
      ·exfalso;linarith only[d1x1,d4x0]
      ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
       ·exfalso;linarith only[d1x0,d5x0]
       ·exfalso;linarith only[d1x1,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,d1x0,d1x3,d2x1,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1,d3x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,d1x0,d2x1,d3x0,d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,hz.hw,z0x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,z0x0,d1x3,d2x1,d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,hz.hw,z0x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,re,av,ezr,erz,hz.hw,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,h.oddLimit,un,ay,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,h.oddLimit,un,ay,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,av,uk,cm,hg,ie,d0x0,d1x1]
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,d0x0,d1x1]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d2x0,d2x1,d3x2]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,d0x0,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,d0x0,d1x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,z0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,z0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hs,hL,hX,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hs,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax2,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hs,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ie,hs,g0x0,wax1,wax2,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,ie,hs,lmu,xmu,g0x0,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hs,rv,g0x0,wax0,wax1,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hk,hs,hL,hX,lmu2,g0x0,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,ur,cm,ie,hk,rv,lmu2,xmu2,g0x0,y2,d0x0]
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases step53 r (230) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,d3x0,d4x0]
       ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d3x0,d4x1,d4x3]
      ·rcases step53 k (141) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x1,d2x0,d3x0,d4x0]
     ·rcases step53 k (141) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d2x2,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,d0x1,d2x1,d2x2,d3x0,d4x0]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases step53 r (232) with d6x0|d6x0
         ·exfalso;linarith only[hg,high.eq,wax0,d2x2,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,d0x1,d3x0,d4x1,d5x1,d6x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,d0x2,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,d0x2,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,d0x2,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,d0x2,d2x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,d0x2,d2x1,d2x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
       ·rcases step53 r (170) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d6x0]
         ·exfalso;linarith only[d0x0,d6x4]
       ·rcases step53 r (170) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d5x0,d6x0,d7x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x0,d7x2]
         ·exfalso;linarith only[un,d4x0,d6x4]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 p (304) with d5x0|d5x0
        ·rcases step53 T (340) with d6x0|d6x0
         ·rcases step53 k (213) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d7x0]
         ·rcases step53 k (213) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0]
        ·rcases step53 k (213) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d6x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ay,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d7x0]
          ·rcases step53 T (347) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ya,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ya,ie,g0x0,wax0,wax1,d2x2,d3x0,d4x0,d6x0,d7x0,d8x0]
       ·rcases step53 k (213) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d3x0,d5x0,d6x0]
         ·rcases step53 r (172) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d3x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d5x0,d7x0]
        ·rcases step53 r (172) with d6x0|d6x0
         ·exfalso;linarith only[hg,high.eq,wax0,d4x2,d5x0,d6x0]
         ·rcases splitGap53 h.q.hp (by decide) (86) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d7x0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x2,d2x0,d3x0]
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x2,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[ay,d3x1,d4x0]
       ·rcases step53 p (829) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x2,d2x0,d3x3,d5x0,d6x0]
         ·exfalso;linarith only[d3x1,d6x1]
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x2,d2x0,d3x1,d5x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d1x2,d2x0,d3x3]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (213) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d1x2,d2x0,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y2]
theorem payDrop72x267a0r0:MixRules62 .psi 256 ⟨22612220772,15328357610,-25384923409,4273743919,15726256481,-20000000000,-3467910830,0,564735959,40000000120,494463057,736011295,-8507957519,10,826522849,0,0⟩ 866977721:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=rootZero73 (by decide) z0x0 mix (by decide)
   obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixZ
   linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,d0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
      try simp only[TSpec62,psiSpec] at mixZ
      obtain ⟨d3x0,d3x1⟩:=mixZ
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x2,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d2x1,d3x0,d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0,d4x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,d1x3,d2x1,d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,av,uk,cm,hg,ie,d0x0,d1x1]
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x0,d0x0,d1x1]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d2x0,d2x1,d3x2]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,d0x0,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,hg,ie,gr,hw,d0x0,d1x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,hg,ie,gr,hw,z0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,hg,ie,gr,hw,z0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,hs,g0x0,wax1,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ie,hs,lmu,g0x0,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ie,hs,g0x0,wax0,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hs,rv,lmu2,g0x0,y2,d0x0]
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases step53 r (230) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,d3x0,d4x0]
       ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d3x0,d4x1,d4x3]
      ·rcases step53 k (141) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x1,d2x0,d3x0,d4x0]
     ·rcases step53 k (141) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d2x2,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,d0x1,d2x1,d2x2,d3x0,d4x0]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases step53 r (232) with d6x0|d6x0
         ·exfalso;linarith only[hg,high.eq,wax0,d2x2,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,d0x1,d3x0,d4x1,d5x1,d6x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,d0x2,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,d0x2,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,d0x2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,d0x2,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,ie,high.eq,wax0,d0x2,d2x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,d0x2,d2x1,d2x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
       ·rcases step53 r (170) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d6x0]
         ·exfalso;linarith only[d0x0,d6x4]
       ·rcases step53 r (170) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 T (355) with d8x0|d8x0
           ·rcases splitGap53 h.modT (by decide) (88) with d9x0|d9x0
            ·rcases step53 p (286) with d10x0|d10x0
             ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d5x0,d6x0,d7x0,d9x0,d10x0]
             ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d2x2,d3x0,d4x0,d5x0,d6x0,d7x0,d10x0]
            ·exfalso;linarith only[un,d8x0,d9x0]
           ·rcases step53 k (212) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d9x0]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d2x2,d3x0,d5x0,d6x0,d7x0,d8x0,d9x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x0,d7x2]
         ·exfalso;linarith only[un,d4x0,d6x4]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 p (304) with d5x0|d5x0
        ·rcases step53 T (340) with d6x0|d6x0
         ·rcases step53 k (213) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d7x0]
         ·rcases step53 k (213) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d7x0]
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0]
        ·rcases step53 k (213) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d6x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ay,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d7x0]
          ·rcases step53 T (347) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ya,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.floor,ya,ie,high.eq,g0x0,wax0,wax1,d2x2,d3x0,d4x0,d6x0,d7x0,d8x0]
       ·rcases step53 k (213) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d3x0,d5x0,d6x0]
         ·rcases step53 r (172) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d3x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d5x0,d7x0]
        ·rcases step53 r (172) with d6x0|d6x0
         ·exfalso;linarith only[hg,high.eq,wax0,d4x2,d5x0,d6x0]
         ·rcases splitGap53 h.q.hp (by decide) (86) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d7x0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (798) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d2x0,d5x0]
        ·rcases step53 k (213) with d6x0|d6x0
         ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d1x2,d2x0,d3x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,d0x0,d0x3,d1x0,d1x2,d2x0,d3x0,d4x0,d6x0]
       ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d2x0,d4x0,d4x1]
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x2,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[ay,d3x1,d4x0]
       ·rcases step53 p (829) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x2,d2x0,d3x3,d5x0,d6x0]
         ·exfalso;linarith only[d3x1,d6x1]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x2,d2x0,d3x1,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d1x2,d2x0,d3x3]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (213) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d1x2,d2x0,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,d1x1,d2x1,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,d1x1,d2x1,d3x0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,d0x0,d2x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y2,d0x1]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y2]
theorem payDrop72x325a0r0:MixRules62 .psi 512 ⟨16305318312,3000,-20414364601,2831825582,11984154385,-14815979567,-2402696986,0,379959338,40000000120,398770808,596417578,-6492195822,10,656102790,87913236,0⟩ 600674192:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=rootZero73 (by decide) z0x0 mix (by decide)
   obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixZ
   rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,uk,ez,ezr,erz,z0x0,z0x1,z0x2,d0x3,d1x0,d2x0]
    ·rcases step53 r (0) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,ez,ezr,z0x1,z0x2,d0x0,d0x3,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,un,ezr,z0x0,z0x1,z0x2,d0x3,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pos,ez,ezr,erz,z0x0,z0x1,z0x2,d0x3,d2x0,d3x0]
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,ut,ez,z0x1,z0x2,d0x0,d0x3,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,ezr,z0x0,z0x1,z0x2,d0x3,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x2,d0x3,d1x0,d2x0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2,d1x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2,d1x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
      try simp only[TSpec62,psiSpec] at mixZ
      obtain ⟨d3x0,d3x1⟩:=mixZ
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x1,d2x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x2,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0,d4x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x1,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ezr,erz,az,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x1,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uk,cm,hg,ie,d0x0,d1x1]
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,d0x0,d1x1]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,d0x0,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,hw,d0x0,d1x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,hw,z0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,hw,z0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,hL,hX,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,hX,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,wax2,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,hs,g0x0,wax1,wax2,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hs,lmu,xmu,g0x0,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hs,g0x0,wax0,wax1,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hs,hL,hX,lmu2,g0x0,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hs,lmu2,xmu2,g0x0,y2,d0x0]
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,d0x1,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x1,d1x0,d2x0]
     ·rcases step53 r (462) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,uv,ie,g0x0,wax0,d0x1,d2x0,d2x1,d3x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax2,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases step53 r (358) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x2,d1x0,d2x0,d3x0]
      ·rcases step53 w (666) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d0x2,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d0x2,d2x0,d4x0]
     ·rcases step53 k (333) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d2x2,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,wax1,d0x2,d2x1,d2x2,d4x0]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases step53 r (360) with d6x0|d6x0
         ·exfalso;linarith only[hg,high.eq,wax0,d2x2,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax1,d0x2,d3x0,d4x1,d5x1,d6x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d2x2,d3x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d5x0|d5x0
        ·rcases step53 p (658) with d6x0|d6x0
         ·rcases step53 a (1) with d7x0|d7x0
          ·exfalso;linarith only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,d1x1,d3x0,d5x0,d6x0,d7x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·exfalso;linarith only[ay,d7x0,d8x0]
           ·rcases step53 k (426) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d5x0,d6x0,d9x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d9x0]
         ·rcases step53 k (426) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0]
        ·rcases step53 k (426) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d6x0]
         ·rcases step53 T (686) with d7x0|d7x0
          ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d6x0,d8x0]
           ·exfalso;linarith only[un,d7x0,d8x0]
          ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
           ·exfalso;linarith only[d4x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d2x2,d3x0,d4x0,d6x0,d8x0]
       ·rcases splitGap53 h.q.hp (by decide) (171) with d5x0|d5x0
        ·rcases step53 T (692) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,um,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x2,d5x0,d6x0]
         ·rcases step53 r (342) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,hg,ie,lm,d3x0,d4x2,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,uv,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d5x0,d7x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,uv,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d5x0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·rcases step53 p (1653) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hg,ie,lm,high.w2,wax0,wax1,d0x0,d1x2,d2x0,d3x0]
     ·rcases step53 p (1679) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x2,d2x0,d3x0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,g0x0,g0x1,y2,d0x0]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,g0x0,g0x1,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
       ·rcases step53 r (682) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,g0x0,d5x0]
        ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,g0x1,y2,d0x0,d2x1,d3x0,d4x0,d5x0]
       ·rcases step53 r (682) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,g0x0,d5x0]
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·rcases step53 T (355) with d8x0|d8x0
           ·rcases step53 p (271) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,d0x0,d2x1,d3x0,d5x0,d8x0,d9x0]
            ·rcases step53 k (724) with d10x0|d10x0
             ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,d0x0,d10x0]
             ·linarith only[h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,g0x1,y2,d2x1,d3x0,d5x0,d6x0,d7x0,d8x0,d10x0]
           ·rcases step53 k (724) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,d0x0,d9x0]
            ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,g0x1,y2,d2x1,d3x0,d5x0,d6x0,d7x0,d9x0]
          ·exfalso;linarith only[un,d4x0,d7x4]
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,d3x0,d6x2]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 p (304) with d5x0|d5x0
        ·rcases step53 T (340) with d6x0|d6x0
         ·rcases step53 k (725) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,d0x0,d2x1,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,un,ie,high.eq,high.w5,g0x0,g0x1,y2,d2x1,d5x0,d6x0,d7x0]
         ·rcases step53 k (725) with d7x0|d7x0
          ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,g0x1,y2,d0x0,d2x1,d3x0,d4x0,d7x0]
          ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,g0x1,y2,d2x1,d3x0,d4x0,d5x0,d7x0]
        ·rcases step53 k (725) with d6x0|d6x0
         ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,g0x1,y2,d0x0,d2x1,d3x0,d4x0,d5x0,d6x0]
         ·rcases step53 T (345) with d7x0|d7x0
          ·rcases step53 w (1366) with d8x0|d8x0
           ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,g0x1,y2,d2x1,d3x0,d4x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,g0x1,y2,d2x1,d4x0,d6x0,d8x0]
          ·rcases splitGap53 h.modT (by decide) (86) with d8x0|d8x0
           ·exfalso;linarith only[d4x0,d7x0,d8x0]
           ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,g0x1,y2,d3x0,d4x0,d6x0,d8x0]
       ·rcases step53 k (725) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,d0x0,d3x0,d5x0,d6x0]
         ·rcases step53 r (684) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ya,ie,lm,g0x0,d3x0,d6x0,d7x0]
          ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,g0x1,y2,d0x0,d2x1,d5x0,d7x0]
        ·rcases splitGap53 h.modT (by decide) (86) with d6x0|d6x0
         ·rcases step53 p (316) with d7x0|d7x0
          ·rcases step53 r (684) with d8x0|d8x0
           ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d2x1,d4x0,d4x2,d5x0,d6x0,d7x0,d8x0]
           ·rcases splitGap53 h.q.hp (by decide) (342) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hi,high.eq,high.w5,g0x0,d2x1,d4x0,d5x0,d6x0,d7x0,d8x0,d9x0]
            ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,uv,ie,high.eq,high.w5,g0x0,g0x1,y2,d2x1,d4x0,d5x0,d9x0]
          ·rcases step53 T (345) with d8x0|d8x0
           ·rcases step53 p (320) with d9x0|d9x0
            ·rcases splitGap53 h.modT (by decide) (85) with d10x0|d10x0
             ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,high.w5,g0x0,g0x1,y2,d2x1,d4x0,d5x0,d9x0,d10x0]
             ·exfalso;linarith only[d4x0,d8x0,d10x0]
            ·rcases splitGap53 h.modT (by decide) (85) with d10x0|d10x0
             ·rcases step53 p (332) with d11x0|d11x0
              ·rcases step53 r (684) with d12x0|d12x0
               ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d2x1,d4x0,d4x2,d5x0,d10x0,d11x0,d12x0]
               ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,high.w5,g0x0,g0x1,y2,d2x1,d4x0,d5x0,d10x0,d12x0]
              ·rcases step53 T (341) with d12x0|d12x0
               ·rcases step53 p (336) with d13x0|d13x0
                ·rcases splitGap53 h.modT (by decide) (84) with d14x0|d14x0
                 ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,high.w5,g0x0,g0x1,y2,d2x1,d4x0,d5x0,d13x0,d14x0]
                 ·exfalso;linarith only[d4x0,d12x0,d14x0]
                ·rcases splitGap53 h.modT (by decide) (84) with d14x0|d14x0
                 ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,lm,high.eq,g0x0,g0x1,y2,d2x1,d4x0,d4x2,d5x0,d14x0]
                 ·exfalso;linarith only[d4x0,d12x0,d14x0]
               ·rcases step53 r (684) with d13x0|d13x0
                ·exfalso;linarith only[h.q.hv.1,ie,lm,g0x0,d3x0,d4x2,d13x0]
                ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,uv,ie,high.w5,g0x0,g0x1,y2,d4x0,d5x0,d11x0,d12x0,d13x0]
             ·exfalso;linarith only[d4x0,d8x0,d10x0]
           ·rcases step53 r (684) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,ie,lm,g0x0,d3x0,d4x2,d9x0]
            ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,uv,ie,high.w5,g0x0,g0x1,y2,d4x0,d5x0,d7x0,d8x0,d9x0]
         ·rcases step53 p (309) with d7x0|d7x0
          ·rcases step53 r (684) with d8x0|d8x0
           ·exfalso;linarith only[h.q.hv.1,ie,lm,g0x0,d3x0,d4x2,d8x0]
           ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,uv,ie,high.eq,high.w5,g0x0,g0x1,y2,d5x0,d6x0,d8x0]
          ·rcases step53 r (684) with d8x0|d8x0
           ·exfalso;linarith only[h.q.hv.1,ie,lm,g0x0,d3x0,d4x2,d8x0]
           ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,uv,ie,high.w5,g0x0,g0x1,y2,d4x0,d5x0,d6x0,d7x0,d8x0]
    ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
     ·rcases step53 r (682) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d1x1,d3x0]
      ·rcases step53 p (798) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,d0x0,d1x1,d1x3,d2x0,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.hL,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x2,d2x0,d3x0,d4x0,d5x0]
        ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d2x0,d5x0,d5x1]
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d2x0,d3x3]
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x2,d2x0,d3x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,g0x0,g0x1,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y2]
theorem payDrop72x366a0r0:MixRules62 .psi 1024 ⟨34931729869,3000,-39999997000,5946005717,21347465436,-27293470754,-4716598939,0,40000000000,40000000120,637562092,952001954,-11535856625,40000000010,1150103122,0,0⟩ 1155907390:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=rootZero73 (by decide) z0x0 mix (by decide)
   obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixZ
   rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,uk,ez,ezr,erz,z0x0,z0x1,d0x3,d1x0,d2x0]
    ·rcases step53 r (0) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,ez,ezr,z0x1,d0x0,d0x3,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,un,ezr,z0x0,z0x1,d0x3,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ez,ezr,erz,z0x0,z0x1,d0x3,d2x0,d3x0]
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,ut,ez,z0x1,d0x0,d0x3,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,ezr,z0x0,z0x1,d0x3,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,d0x3,d1x0,d2x0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,d0x3,d1x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,d0x3,d1x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,av,ez,erz,z0x0,z0x1,d0x3,d1x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,d0x3,d1x0,d1x1,d1x2,d1x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,d0x3,d1x0,d1x1,d1x2,d1x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases splitGap53 h.modT (by decide) (514) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,un,ez,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,un,ezr,erz,z0x0,d2x1,d3x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
      try simp only[TSpec62,psiSpec] at mixZ
      obtain ⟨d3x0,d3x1⟩:=mixZ
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ez,ezr,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x2,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·rcases alignedPay with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,az,hz.hw,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ez,ezr,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,az,hz.hw,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ez,ezr,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,ie,d0x0,d1x1]
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,d0x0,d1x1]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,ef,gr,z0x0,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,d0x0,d1x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,z0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,z0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hL,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,hk,g0x0,wax1,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,av,ur,ie,hs,rv,lmu,g0x0,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ur,ie,hs,rv,g0x0,wax0,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,hL,lmu2,g0x0,y2,d0x0]
   ·linarith only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,uk,ue,cm,ie,hk,lmu2,g0x0,y2,d0x0]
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases step53 r (921) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,d0x1,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (563) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ie,wax0,d1x0,d4x0,d5x0]
        ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,g0x0,wax0,d0x1,d1x0,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,d0x1,d3x0,d5x0,d6x1]
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d4x0,d6x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,d0x1,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,d0x1,d3x1,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,d0x1,d2x0,d2x1,d2x5]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (358) with d1x0|d1x0
    ·rcases step53 k (665) with d2x0|d2x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,la,high.eq,wax0,d0x2,d2x0,d3x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d1x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,d0x2,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,d0x2,d1x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (340) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (343) with d6x0|d6x0
         ·rcases step53 r (682) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,d3x0,d7x0]
          ·rcases step53 b (0) with d8x0|d8x0
           ·rcases splitGap53 h.q.hp (by decide) (341) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d7x0,d8x0,d9x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d7x0,d8x0]
         ·rcases step53 a (0) with d7x0|d7x0
          ·rcases step53 r (682) with d8x0|d8x0
           ·exfalso;linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,d3x0,d8x0]
           ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases splitGap53 h.modT (by decide) (344) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.he.1,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d2x2,d4x0,d5x0,d6x0,d7x0,d9x0]
            ·rcases step53 p (1307) with d10x0|d10x0
             ·rcases step53 a (1) with d11x0|d11x0
              ·exfalso;linarith only[h.q.hv.1,h.bi,un,ie,high.eq,g0x0,wax0,d1x1,d3x0,d8x0,d9x0,d10x0,d11x0]
              ·linarith only[h.q.hc,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d8x0,d9x0,d11x0]
             ·rcases step53 k (852) with d11x0|d11x0
              ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
              ·linarith only[h.q.hc,h.bi,h.cz,ie,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0,d8x0,d9x0,d11x0]
           ·rcases step53 k (852) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d9x0]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,hg,ie,high.eq,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d7x0,d8x0,d9x0]
        ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d5x2,d6x0]
         ·rcases splitGap53 h.modT (by decide) (341) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,um,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x2,d7x0]
          ·rcases step53 a (3) with d8x0|d8x0
           ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d2x2,d4x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,um,ie,lm,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d6x0,d8x0]
       ·exfalso;linarith only[d0x0,d4x4]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (682) with d4x0|d4x0
       ·exfalso;linarith only[h.q.ha,hg,high.eq,d0x1,d2x0,d4x0]
       ·rcases step53 p (3358) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d1x2,d5x0]
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d1x2,d3x0,d4x0,d5x0,d6x0]
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,d0x3,d1x2,d3x0,d3x1,d3x5]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,d0x0,d0x2,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,ge8,d0x0,d0x2,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.w2,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payDrop72x994a1r0:MixRules62 .psi 256 ⟨8658779960,9789476684,-12777894290,2058638848,5660659798,-7719298246,-1524769892,0,197588616,9194488871,140982461,40000000200,-3040205477,10,299493573,0,49435939⟩ 232884655:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=rootZero73 (by decide) z0x0 mix (by decide)
   obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixZ
   linarith only[payContra73,h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,d0x3]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
    try simp only[TSpec62,psiSpec] at mixZ
    obtain ⟨d1x0,d1x1⟩:=mixZ
    linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,av,ezr,erz,z0x0,z0x1,d0x0,d0x1,d1x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,rb,ez,z0x0,z0x1,d0x1,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x1,d1x0,d1x1,d1x5,ve,vr,d2x1]
   ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
    try simp only[TSpec62,psiSpec] at mixZ
    obtain ⟨d1x0,d1x1⟩:=mixZ
    linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
    try simp only[TSpec62,psiSpec] at mixZ
    obtain ⟨d1x0,d1x1⟩:=mixZ
    rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
    ·linarith only[d0x0,d2x0]
    ·linarith only[d0x1,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
      ·linarith only[d0x0,d4x0]
      ·linarith only[d0x1,d4x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x1,d4x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x1,d2x0,d3x0,d4x1]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3,d1x1,d2x0,d3x0,d4x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x1,d2x0,d3x0,d4x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x1,d3x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x0,z0x1,d0x3,d1x1,d2x0,d3x0,d3x1,d3x5,vr,vw]
    ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·linarith only[d0x0,d3x0]
     ·linarith only[d0x1,d3x0]
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x1,d2x0,d3x0]
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x1,d2x0,d3x1]
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d0x3,d1x1,d3x0]
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x1,d2x0,d3x0]
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x1,d2x0,d3x0]
   ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
    try simp only[TSpec62,psiSpec] at mixZ
    obtain ⟨d1x0,d1x1⟩:=mixZ
    linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,re,ut,ezr,erz,z0x0,z0x1,d0x2,d0x3,d1x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d3x0]
     ·linarith only[d0x0,d3x0]
     ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
      ·linarith only[d0x0,d4x0]
      ·linarith only[d0x1,d4x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,h.oddLimit,re,ut,ay,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3,d1x0,d2x1,d4x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x3,d1x0,d1x1,d1x5,ve,vr,d2x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·linarith only[d0x0,d3x0]
     ·linarith only[d0x1,d3x0]
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x1,d3x0]
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x1]
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3,d1x0,d2x1,d3x0]
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨d2x0,d2x1⟩:=mixZ
     linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x0,z0x1,d0x3,d1x0,d1x1,d1x5,ve,vr,vw,d2x1]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,av,ezr,erz,z0x0,z0x1,d0x0,d0x1,d1x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,rb,ez,z0x0,z0x1,d0x1,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x1,d1x0,d1x1,d1x5,ve,vr,d2x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,re,ut,ezr,erz,z0x0,z0x1,d0x2,d0x3,d1x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,rb,z0x0,z0x1,d0x3,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x3,d1x0,d1x1,d1x5,ve,vr,d2x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,erz,z0x0,z0x1,d0x3,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x0,z0x1,d0x3,d1x0,d1x1,d1x5,ve,vr,vw,d2x1]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,av,ezr,erz,z0x0,z0x1,d0x0,d0x1,d1x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,rb,ez,z0x0,z0x1,d0x1,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x1,d1x0,d1x1,d1x5,ve,vr,d2x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,re,ut,ezr,erz,z0x0,z0x1,d0x2,d0x3,d1x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,rb,z0x0,z0x1,d0x3,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x3,d1x0,d1x1,d1x5,ve,vr,d2x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,erz,z0x0,z0x1,d0x3,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x0,z0x1,d0x3,d1x0,d1x1,d1x5,ve,vr,vw,d2x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x1,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    by_cases neg:k-r+w<0
    ·rcases more.2 neg with aa|aa <;> linarith only[payContra73,h.bi,h.q.hK,h.q.ha,h.q.hc,h.q.hv.1,h.q.he.1,h.q.he.2,h.q.hr,h.so,h.q.hs,hw,un,um,uv,ur,ue,gr,re,her,ef,lf,rb,z0x0,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,z0x1,d0x0,d1x1,neg,aa]
    ·linarith only[payContra73,h.bi,h.q.hK,h.q.ha,h.q.hc,h.q.hv.1,h.q.he.1,h.q.he.2,h.q.hr,h.so,h.q.hs,hw,un,um,uv,ur,ue,gr,re,her,ef,lf,rb,z0x0,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,z0x1,d0x0,d1x1,neg]
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x0,z0x1,d0x0,d1x1]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[payContra73,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[payContra73,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[payContra73,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[payContra73,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[payContra73,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,her,z0x0,z0x2,d0x1,d1x2]
    ·linarith only[d0x0,d1x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[payContra73,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x2,d0x0,d1x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[payContra73,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[payContra73,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[payContra73,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hs,hL,wax1,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[payContra73,h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,hL,wax1,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[payContra73,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[payContra73,h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[payContra73,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[payContra73,h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,hs,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[payContra73,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ur,ie,hs,rv,lmu,g0x0,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[payContra73,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ie,hs,rv,g0x0,wax0,wax2,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[payContra73,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[payContra73,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,hs,lmu2,lmu,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[payContra73,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,cm,ie,hs,lmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[payContra73,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[payContra73,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,hs,rv,lmu,g0x0,y2,y,d0x0,d1x1,d2x0]
     ·linarith only[payContra73,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hs,rv,g0x0,y2,y,d0x0,d1x0,d2x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[payContra73,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases step53 r (230) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,d0x1,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d0x1,d2x0,d2x1,d2x5,d3x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[payContra73,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
    ·rcases step53 k (165) with d2x0|d2x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·rcases step53 i (0) with d3x0|d3x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0,d3x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,un,ut,hg,ie,high.eq,wax0,wax2,d0x2,d2x0,d3x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,high.eq,wax0,wax2,d0x2,d2x0,d3x1]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ut,hg,high.eq,wax0,wax2,d0x2,d3x2]
     ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d2x1,d2x5]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[payContra73,h.q.hc,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (834) with d5x0|d5x0
        ·rcases step53 k (213) with d6x0|d6x0
         ·rcases step53 p (798) with d7x0|d7x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d2x0,d7x0]
          ·linarith only[payContra73,h.q.hc,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x2,d2x0,d3x0,d4x0,d6x0,d7x0]
         ·linarith only[payContra73,h.q.hc,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,g0x0,wax1,wax2,d0x3,d1x0,d1x2,d2x0,d4x0,d5x0,d6x0]
        ·linarith only[payContra73,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d2x0,d4x0,d4x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[payContra73,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x2,d2x0,d3x0]
      ·linarith only[payContra73,h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x3,d1x2,d2x0,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases step53 k (213) with d3x0|d3x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d3x0]
      ·rcases step53 p (834) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d0x2,d0x3,d1x0,d3x0,d4x0,d5x0]
        ·linarith only[payContra73,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x2,d3x0,d5x0]
       ·linarith only[payContra73,h.q.hc,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d0x2,d1x0,d2x2,d3x0,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[payContra73,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[payContra73,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,g0x0,wax0,y7,d0x3,d1x1,d2x0]
      ·linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,y7,d0x1,d0x2,d0x3,d1x1,d2x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3,d1x0,d2x1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x1,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[payContra73,h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3,d1x0,d2x1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[payContra73,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[payContra73,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[payContra73,h.q.hL,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1]
    ·linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x1,d1x3]
    ·linarith only[payContra73,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,g0x1,y,y2,d0x0,d1x3]
    ·linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x1,d1x3]
    ·linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[payContra73,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,lm,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[payContra73,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payDrop72x1011a0r1:Rules53 .g 256 ⟨6794611849,6443015013,-25783764946,3761771677,9130112696,-12891883973,-2568561144,0,400256246,120,234397895,40000000200,-4957413028,10,499039076,344945356,214046762⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ez,ezr,erz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,rb,ez,ezr,z0x0,z0x1,d0x1]
   ·rcases h.zero67plus with d1x0|d1x0|d1x0|d1x0|⟨d1x0,d1x1⟩|d1x0|d1x0|d1x0
    ·exfalso;linarith only[d0x0,d1x0]
    ·exfalso;linarith only[d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d0x3,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ez,erz,hz.hw,z0x0,z0x1,d0x2,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x0]
   ·rcases h.zero67plus with d1x0|d1x0|d1x0|d1x0|⟨d1x0,d1x1⟩|d1x0|d1x0|d1x0
    ·exfalso;linarith only[d0x0,d1x0]
    ·exfalso;linarith only[d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x3,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,d0x3,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d0x2,d0x3]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d2x0]
     ·exfalso;linarith only[d0x0,d2x0]
     ·rcases h.alignedZero73 d0x0 d0x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d0x3,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,hz.hw,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d0x3,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d1x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d0x3,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d0x3,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d4x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x3,d1x0,d1x1,d1x5,ve,vr]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.alignedZero73 d0x0 d0x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ez,erz,z0x0,z0x1,d0x3,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ez,erz,z0x0,z0x1,d0x3,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d1x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ez,erz,z0x0,z0x1,d0x3,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d0x3,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d3x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,d0x3,d1x0,d1x1,d1x5,ve,vr,vw]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,uk,ue,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 i (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hs,g0x0,wax0,wax1,wax2,d1x0,d2x0]
      ·rcases step53 k (-1) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,re,ie,hk,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·rcases step53 k (2) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hi,ie,hk,d0x0,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0,d2x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (115) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,d1x0,d2x0]
     ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (180) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases step53 w (333) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,high.eq,wax0,wax1,wax2,d1x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,wax2,d3x0]
     ·exfalso;linarith only[hg,high.eq,wax0,d0x0,d1x1,d1x3]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1]
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (798) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d3x0]
       ·rcases step53 a (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x0,d3x0]
       ·exfalso;linarith only[h.q.he.2,d0x1,d1x0,d3x0]
      ·exfalso;linarith only[h.q.he.2,h.bi,d0x1,d1x0,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1]
    ·rcases step53 p (373) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,d0x0,d1x1,d1x2,d1x3,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x2,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x3,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x1,d1x3,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,g0x0,g0x1,y]

theorem payDrop72x1096a1r2 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨40000003000,40000003000,-39999997000,9235263965,23390127647,-32625391211,-6404134844,0,1026778506,120,593820515,889040446,-12742277757,10,1297227350,916755808,533677904⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases splitGap53 h.modT (by decide) (1024) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,ur,hmin,erz,az,z0x0,z0x1,d1x1,d2x0]
     ·rcases step53 p (4064) with d3x0|d3x0
      ·rcases splitMultiple53 h.hd (by decide) (128) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,ezr,erz,az,z0x0,z0x1,d1x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1,d3x0,d4x0]
      ·rcases step53 T (4100) with d4x0|d4x0
       ·rcases splitMultiple53 h.hd (by decide) (128) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ezr,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.cz,ezr,erz,hz.hw,z0x0,z0x1,d1x1,d2x0,d4x0,d5x0]
       ·rcases step53 p (4065) with d5x0|d5x0
        ·rcases splitMultiple53 h.hd (by decide) (128) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.cz,un,ue,ezr,erz,z0x0,z0x1,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1,d5x0,d6x0]
        ·rcases splitGap53 h.modT (by decide) (1025) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ezr,erz,az,z0x0,z0x1,d1x1,d4x0,d5x0,d6x0]
         ·rcases splitMultiple53 hwke (by decide) (256) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.oddLimit,un,ue,yn,ezr,erz,z0x0,z0x1,d5x0,d6x0,d7x0]
          ·rcases splitMultiple53 h4 (by decide) (128) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,um,ezr,erz,z0x0,z0x1,d5x0,d6x0,d7x0,d8x0]
           ·rcases splitGap53 h.modT (by decide) (1032) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,ur,erz,az,z0x0,z0x1,d1x1,d8x0,d9x0]
            ·rcases step53 p (4096) with d10x0|d10x0
             ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,ezr,erz,z0x0,z0x1,d1x1,d9x0,d11x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1,d10x0,d11x0]
             ·rcases step53 T (4132) with d11x0|d11x0
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.cz,un,ezr,erz,hz.hw,z0x0,z0x1,d1x1,d10x0,d11x0]
              ·rcases step53 p (4097) with d12x0|d12x0
               ·rcases splitMultiple53 h.hd (by decide) (129) with d13x0|d13x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.cz,un,ue,ezr,erz,z0x0,z0x1,d10x0,d11x0,d13x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1,d12x0,d13x0]
               ·rcases splitGap53 h.modT (by decide) (1033) with d13x0|d13x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ezr,erz,az,z0x0,z0x1,d1x1,d11x0,d12x0,d13x0]
                ·rcases splitMultiple53 hwke (by decide) (258) with d14x0|d14x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.oddLimit,un,ue,yn,ezr,erz,z0x0,z0x1,d12x0,d13x0,d14x0]
                 ·rcases splitMultiple53 h4 (by decide) (129) with d15x0|d15x0
                  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,um,ezr,erz,z0x0,z0x1,d12x0,d13x0,d14x0,d15x0]
                  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,av,ur,erz,z0x0,z0x1,d1x1,d15x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,av,ur,hmin,ezr,erz,z0x0,z0x1,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,h.oddLimit,ut,yn,hmin,ezr,erz,z0x0,z0x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,ut,hmin,ezr,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d2x0,d3x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,hmin,ezr,erz,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,hmin,ezr,erz,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.oddLimit,re,ut,ue,yn,hmin,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ue,hmin,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ue,hmin,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,hmin,ez,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,av,hmin,ez,ezr,erz,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,rb,hmin,ez,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·by_cases neg:k-r+w<0
    ·rcases more.2 neg with aa|aa <;> linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,hmin,hg,z0x1,d0x0,h.q.hK,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hr,h.bi,h.q.hs,h.pay.floor,hw,un,um,ur,ue,ut,gr,re,her,ef,lf,rb,z0x0,neg,aa]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,hmin,hg,z0x1,d0x0,h.q.hK,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hr,h.bi,h.q.hs,h.pay.floor,hw,un,um,ur,ue,ut,gr,re,her,ef,lf,rb,z0x0,neg]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hmin,hg,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hmin,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,hX,lmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hs,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,ie,hs,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hs,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ue,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hs,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,ur,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d2x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hmin,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hgre (by decide) (-716) with d1x0|d1x0
     ·rcases splitMultiple53 hkpe (by decide) (282) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,d0x0,d1x0,d2x0]
      ·rcases splitMultiple53 htri (by decide) (718) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0,d3x0]
       ·rcases splitMultiple53 h.hd (by decide) (128) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,g0x0,wax0,wax1,d3x0,d4x0]
        ·rcases splitMultiple53 hgap (by decide) (103) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,high.eq,wax0,wax1,d4x0,d5x0]
         ·rcases splitMultiple53 hkpe (by decide) (285) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,yn,ya,hg,la,high.eq,wax0,wax1,d0x0,d4x0,d7x0]
          ·rcases splitMultiple53 htri (by decide) (726) with d7x0|d7x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d6x0,d7x0]
           ·rcases splitGap53 h.q.hp (by decide) (934) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,wax0,wax1,d0x0,d5x0,d7x0,d8x0]
            ·rcases splitMultiple53 hkpe (by decide) (286) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x0,d7x0,d8x0,d9x0]
             ·rcases splitMultiple53 hgap (by decide) (104) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x0,d9x0,d10x0]
              ·rcases splitMultiple53 hwke (by decide) (1725) with d11x0|d11x0
               ·rcases splitMultiple53 htri (by decide) (731) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d10x0,d12x0]
                ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,wax0,d10x0,d11x0,d12x0]
               ·rcases splitMultiple53 hkpe (by decide) (288) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d11x0,d12x0]
                ·rcases splitGap53 h.q.hp (by decide) (943) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x0,d12x0,d13x0]
                 ·rcases splitMultiple53 h4 (by decide) (393) with d14x0|d14x0
                  ·exfalso;linarith only[high.eq,g0x0,wax0,d10x0,d13x0,d14x0]
                  ·rcases splitMultiple53 hgap (by decide) (105) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x0,d14x0,d15x0]
                   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x0,d15x0]
     ·rcases step53 i (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hmin,hg,la,high.eq,wax0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,high.eq,wax0,wax1,d0x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hmin,hg,high.eq,wax0,wax1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hkpe (by decide) (333) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,high.eq,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases splitMultiple53 htri (by decide) (102) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,d0x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hmin,hg,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (1365) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (686) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,av,hmin,hg,lm,high.w2,wax0,wax1,wax2,d1x1,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,hmin,lm,high.w2,g0x0,wax0,wax1,wax2,d3x0,d4x0]
       ·rcases splitMultiple53 hkpe (by decide) (427) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0]
        ·rcases splitMultiple53 hgap (by decide) (342) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d4x0,d5x0]
         ·rcases splitGap53 h.modT (by decide) (686) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d5x0,d6x0]
          ·rcases splitMultiple53 hwke (by decide) (2227) with d7x0|d7x0
           ·rcases splitMultiple53 htri (by decide) (-1) with d8x0|d8x0
            ·rcases splitMultiple53 hwke (by decide) (2224) with d9x0|d9x0
             ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d5x0,d9x0]
             ·rcases splitMultiple53 hkpe (by decide) (428) with d10x0|d10x0
              ·exfalso;linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d5x0,d9x0,d10x0]
              ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d7x0,d8x0,d10x0]
            ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d6x0,d7x0,d8x0,d9x0]
             ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.w5,g0x0,wax0,d5x0,d7x0,d9x2]
           ·rcases splitMultiple53 h4 (by decide) (771) with d8x0|d8x0
            ·exfalso;linarith only[high.eq,g0x0,wax0,d5x0,d7x0,d8x0]
            ·rcases splitMultiple53 hkpe (by decide) (429) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d8x0,d9x0]
             ·rcases splitGap53 h.modT (by decide) (688) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d9x0,d10x0]
              ·rcases splitMultiple53 h4 (by decide) (773) with d11x0|d11x0
               ·rcases h.uCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4⟩
                ·rcases splitMultiple53 htri (by decide) (-1) with d13x0|d13x0
                 ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d9x0,d11x0,d13x0]
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d10x0,d11x0,d12x0,d13x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d10x0,d11x0,d12x2]
               ·rcases splitMultiple53 hrp (by decide) (-345) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (431) with d13x0|d13x0
                 ·rcases step53 i (0) with d14x0|d14x0
                  ·exfalso;linarith only[h.q.he.1,h.q.ha,lm,high.eq,g0x0,wax0,d12x0,d13x0,d14x0]
                  ·rcases splitMultiple53 hwke (by decide) (2237) with d15x0|d15x0
                   ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d12x0,d15x0]
                   ·rcases splitMultiple53 h.hd (by decide) (129) with d16x0|d16x0
                    ·exfalso;linarith only[g0x0,wax0,d12x0,d15x0,d16x0]
                    ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.w5,g0x0,wax0,d13x0,d16x0]
                 ·rcases splitMultiple53 hgap (by decide) (345) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d13x0,d14x0]
                  ·rcases splitMultiple53 hkpe (by decide) (432) with d15x0|d15x0
                   ·rcases splitGap53 h.modT (by decide) (694) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d14x0,d15x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d15x0,d16x0]
                   ·rcases splitMultiple53 hgap (by decide) (346) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d15x0,d16x0]
                    ·rcases splitGap53 h.modT (by decide) (694) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hwke (by decide) (2253) with d18x0|d18x0
                      ·rcases splitMultiple53 htri (by decide) (-1) with d19x0|d19x0
                       ·rcases splitMultiple53 hwke (by decide) (2250) with d20x0|d20x0
                        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d16x0,d20x0]
                        ·rcases splitMultiple53 hkpe (by decide) (433) with d21x0|d21x0
                         ·exfalso;linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d16x0,d20x0,d21x0]
                         ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d18x0,d19x0,d21x0]
                       ·rcases h.uCases with d20x0|⟨d20x0,d20x1,d20x2,d20x3,d20x4⟩
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d17x0,d18x0,d19x0,d20x0]
                        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.w5,g0x0,wax0,d16x0,d18x0,d20x2]
                      ·rcases splitMultiple53 h4 (by decide) (780) with d19x0|d19x0
                       ·exfalso;linarith only[high.eq,g0x0,wax0,d16x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hkpe (by decide) (434) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d19x0,d20x0]
                        ·rcases splitGap53 h.modT (by decide) (696) with d21x0|d21x0
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d20x0,d21x0]
                         ·rcases splitMultiple53 h4 (by decide) (782) with d22x0|d22x0
                          ·rcases h.uCases with d23x0|⟨d23x0,d23x1,d23x2,d23x3,d23x4⟩
                           ·rcases splitMultiple53 hgre (by decide) (1) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d21x0,d22x0,d23x0,d24x0]
                            ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d20x0,d22x0,d24x0]
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d21x0,d22x0,d23x2]
                          ·rcases splitMultiple53 hrp (by decide) (-349) with d23x0|d23x0
                           ·rcases splitMultiple53 hkpe (by decide) (436) with d24x0|d24x0
                            ·rcases step53 i (0) with d25x0|d25x0
                             ·exfalso;linarith only[h.q.he.1,h.q.ha,lm,high.eq,g0x0,wax0,d23x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hwke (by decide) (2263) with d26x0|d26x0
                              ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d23x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (130) with d27x0|d27x0
                               ·exfalso;linarith only[g0x0,wax0,d23x0,d26x0,d27x0]
                               ·exfalso;linarith only[h.q.hv.1,h.q.ha,ie,lm,high.w5,g0x0,wax0,d24x0,d25x0,d27x0]
                            ·rcases splitMultiple53 hrp (by decide) (-350) with d25x0|d25x0
                             ·rcases splitMultiple53 hkpe (by decide) (437) with d26x0|d26x0
                              ·rcases splitGap53 h.modT (by decide) (702) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,av,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d25x0,d26x0,d27x0]
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,high.eq,high.w2,g0x0,wax0,wax1,wax2,d25x0,d26x0,d27x0]
                              ·rcases splitMultiple53 hgap (by decide) (350) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hwke (by decide) (2278) with d28x0|d28x0
                                ·rcases splitMultiple53 htri (by decide) (-1) with d29x0|d29x0
                                 ·rcases splitMultiple53 hwke (by decide) (2276) with d30x0|d30x0
                                  ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d27x0,d30x0]
                                  ·rcases splitMultiple53 hkpe (by decide) (438) with d31x0|d31x0
                                   ·exfalso;linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d27x0,d30x0,d31x0]
                                   ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d28x0,d29x0,d31x0]
                                 ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,wax0,d27x0,d28x0,d29x0]
                                ·rcases splitMultiple53 htri (by decide) (-1) with d29x0|d29x0
                                 ·rcases splitMultiple53 hgap (by decide) (351) with d30x0|d30x0
                                  ·exfalso;linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,high.eq,wax0,d28x0,d29x0,d30x0]
                                  ·rcases splitMultiple53 hkpe (by decide) (439) with d31x0|d31x0
                                   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d30x0,d31x0]
                                   ·rcases splitMultiple53 hrp (by decide) (-353) with d32x0|d32x0
                                    ·rcases splitMultiple53 hwke (by decide) (2289) with d33x0|d33x0
                                     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d32x0,d33x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (132) with d34x0|d34x0
                                      ·exfalso;linarith only[g0x0,wax0,d32x0,d33x0,d34x0]
                                      ·rcases splitMultiple53 hgap (by decide) (355) with d35x0|d35x0
                                       ·exfalso;linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,high.eq,d29x0,d34x0,d35x0]
                                       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d29x0,d35x0]
                                    ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d29x0,d31x0,d32x0]
                                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d28x0,d29x0]
                             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d24x0,d25x0]
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d22x0,d23x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d11x0,d12x0]
      ·exfalso;linarith only[d0x0,d2x4]
    ·rcases step53 p (6773) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d0x3,d1x0]
     ·rcases splitMultiple53 h.hd (by decide) (128) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitMultiple53 hgre (by decide) (1) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,ut,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d3x0,d3x1,d3x5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d2x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (1365) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,d0x1,d1x0,d2x0]
      ·rcases splitMultiple53 hkpe (by decide) (427) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,g0x0,wax0,d0x1,d2x0,d3x0]
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d3x0,d4x0]
        ·rcases splitMultiple53 hwke (by decide) (2226) with d5x0|d5x0
         ·rcases splitMultiple53 htri (by decide) (-1) with d6x0|d6x0
          ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,d0x1,d1x0,d6x0]
          ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,wax0,d4x0,d5x0,d6x0]
         ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d5x0,d6x0]
          ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d6x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,uv,hmin,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,uv,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.floor,av,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d2x1,d3x0]
      ·exfalso;linarith only[d1x0,d3x4]
    ·rcases splitMultiple53 hkpe (by decide) (725) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.1,h.q.ha,hmin,high.eq,g0x0,d0x0,d1x1,d2x0]
     ·rcases splitMultiple53 hgap (by decide) (683) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d2x0,d3x0]
      ·rcases splitMultiple53 hkpe (by decide) (726) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d3x0,d4x0]
       ·rcases splitMultiple53 hrp (by decide) (-685) with d5x0|d5x0
        ·rcases splitMultiple53 hkpe (by decide) (727) with d6x0|d6x0
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d0x0,d1x1,d5x0,d6x0]
         ·rcases splitMultiple53 hgap (by decide) (685) with d7x0|d7x0
          ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d5x0,d6x0,d7x0]
          ·rcases splitMultiple53 hkpe (by decide) (728) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d7x0,d8x0]
           ·rcases splitMultiple53 hgap (by decide) (686) with d9x0|d9x0
            ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d8x0,d9x0]
            ·rcases splitMultiple53 hkpe (by decide) (729) with d10x0|d10x0
             ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d9x0,d10x0]
             ·rcases splitMultiple53 hrp (by decide) (-688) with d11x0|d11x0
              ·rcases splitMultiple53 hkpe (by decide) (730) with d12x0|d12x0
               ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d0x0,d1x1,d11x0,d12x0]
               ·rcases splitMultiple53 hgap (by decide) (688) with d13x0|d13x0
                ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d11x0,d12x0,d13x0]
                ·rcases splitMultiple53 hkpe (by decide) (731) with d14x0|d14x0
                 ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d13x0,d14x0]
                 ·rcases splitGap53 h.q.hp (by decide) (1376) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,d1x0,d1x3,d13x0,d14x0,d15x0]
                  ·rcases splitMultiple53 hgap (by decide) (689) with d16x0|d16x0
                   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d15x0,d16x0]
                   ·rcases splitMultiple53 hwke (by decide) (4221) with d17x0|d17x0
                    ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d16x0,d17x0]
                    ·rcases step53 G (4136) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,d1x0,d1x2,d1x3,d16x0,d17x0,d18x0]
                     ·rcases splitMultiple53 hwke (by decide) (4222) with d19x0|d19x0
                      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d0x0,d18x0,d19x0]
                      ·rcases splitGap53 h.q.hp (by decide) (1378) with d20x0|d20x0
                       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d18x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (690) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d20x0,d21x0]
                        ·rcases splitMultiple53 hwke (by decide) (4227) with d22x0|d22x0
                         ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d21x0,d22x0]
                         ·rcases step53 k (2933) with d23x0|d23x0
                          ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d22x0,d23x0]
                          ·rcases splitGap53 h.q.hp (by decide) (1380) with d24x0|d24x0
                           ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,lm,high.w2,g0x0,g0x1,y,d1x0,d1x3,d21x0,d23x0,d24x0]
                           ·rcases splitMultiple53 hgap (by decide) (691) with d25x0|d25x0
                            ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d24x0,d25x0]
                            ·rcases step53 k (2937) with d26x0|d26x0
                             ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d25x0,d26x0]
                             ·rcases splitMultiple53 hwke (by decide) (4234) with d27x0|d27x0
                              ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,d1x0,d1x2,d1x3,d25x0,d26x0,d27x0]
                              ·rcases splitGap53 h.q.hp (by decide) (1382) with d28x0|d28x0
                               ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,ut,lm,high.w2,g0x0,g0x1,y,d1x0,d1x3,d27x0,d28x0]
                               ·rcases splitMultiple53 hgap (by decide) (692) with d29x0|d29x0
                                ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d28x0,d29x0]
                                ·rcases step53 p (3408) with d30x0|d30x0
                                 ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,d0x0,d1x1,d1x3,d29x0,d30x0]
                                 ·rcases splitMultiple53 hwke (by decide) (4240) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,un,av,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x2,d1x3,d30x0,d31x0]
                                  ·rcases splitGap53 h.q.hp (by decide) (1384) with d32x0|d32x0
                                   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,ut,lm,high.w2,g0x0,g0x1,y,d1x0,d1x3,d31x0,d32x0]
                                   ·rcases splitMultiple53 hgap (by decide) (693) with d33x0|d33x0
                                    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d32x0,d33x0]
                                    ·rcases step53 p (3413) with d34x0|d34x0
                                     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,d0x0,d1x1,d1x3,d33x0,d34x0]
                                     ·rcases splitMultiple53 hwke (by decide) (4246) with d35x0|d35x0
                                      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d33x0,d34x0,d35x0]
                                      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d35x0]
              ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d10x0,d11x0]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d4x0,d5x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d3x0|d3x0
      ·rcases step53 k (2901) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d4x0]
       ·rcases splitMultiple53 hwke (by decide) (4181) with d5x0|d5x0
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hmin,high.eq,g0x0,g0x1,y,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·rcases splitMultiple53 h.hd (by decide) (128) with d6x0|d6x0
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,g0x1,y,d1x0,d1x3,d2x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x3,d2x0,d3x0,d6x0]
      ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d1x1,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,lm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,lm,high.eq,high.w2,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
