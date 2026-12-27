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
theorem G64Pay73psix265a0n0SB:MixRules62 .psi 64 ⟨891575183270400607817425088096504192,801507020652861986981519752392226944,-773298843841250628586720343577727744,138134837536962151191379188402163080,563240423855310648747056998315955800,-701375261392272799938436186718118880,-123988666790143485335893869835831096,0,26872192284799433427207208519228242,773298843841250628586720343577727744,18671192203362466189302687700059584,26084753813521092470349343110377360,-299260169724106443339440744338840364,0,27745244165088214307818377498573515,0,14311737676920094346154774254083968⟩ 9912258995245456165462377676298432:=by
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
   linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x3,d0x3]
  ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨d0x0,d0x1⟩:=mixZ
   rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
   ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,h.bi,d2x0,h.q.hv.2,h.pay.pos,d1x0,ut,h.q.hL,z0x1,d0x1,z0x0]
    ·exfalso;linarith only[d2x0,d1x0]
    ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exfalso;linarith only[d3x0,d1x0]
     ·linarith only[d2x0,h.limit,ez,ezr,h.pay.pole.1,h.q.hc,h.bi,d3x1,h.q.he.2,re,h.q.hL,z0x1,d0x1,h.q.hi,z0x0]
     ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
      ·exfalso;linarith only[d4x0,d1x0]
      ·exfalso;linarith only[d4x0,d3x1]
      ·linarith only[d3x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d3x2,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d4x0,z0x0]
      ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.hr,h.q.he.1,d1x0,ut,h.q.hL,z0x1,d0x1,h.limit,z0x0]
      ·linarith only[d4x0,h.q.hr,erz,h.q.hc,h.bi,ezr,h.limit,d4x1,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,h.q.hv.1,z0x0]
      ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,d1x0,h.q.hc,h.bi,erz,h.q.he.1,d3x2,ut,h.q.hL,z0x1,d0x1,z0x0]
      ·linarith only[d4x0,h.q.hv.2,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,ut,h.q.hL,z0x1,d0x1,h.limit,z0x0]
      ·linarith only[d4x0,h.q.hr,h.limit,erz,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,ezr,z0x0]
     ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
      ·exfalso;linarith only[d4x0,d1x0]
      ·exfalso;linarith only[d3x1,d4x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
       ·rcases alignedPay with d6x0|d6x0
        ·linarith only[d3x3,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d5x0,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,z0x0]
        ·linarith only[d6x0,erz,h.q.hr,ez,h.q.hc,h.bi,h.q.he.1,d1x0,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,h.limit,z0x0]
       ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d3x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,z0x0]
        ·linarith only[h.limit,d6x1,d1x0,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,ez,z0x0]
       ·linarith only[d3x3,d5x0,h.q.he.1,h.q.hc,h.bi,d1x0,h.q.hv.2,erz,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,h.q.hr,z0x0]
       ·rcases alignedPay with d6x0|d6x0
        ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,z0x0]
        ·linarith only[d6x0,erz,h.q.hv.2,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,ezr,ut,h.q.hL,z0x1,d0x1,h.q.hr,z0x0]
       ·rcases alignedPay with d6x0|d6x0
        ·linarith only[d5x0,h.q.hr,d3x3,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,z0x0]
        ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,d1x0,h.q.hv.2,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,h.q.hr,z0x0]
      ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
       ·exfalso;linarith only[d5x0,d1x0]
       ·exfalso;linarith only[d3x1,d5x0]
       ·linarith only[d3x3,erz,h.q.he.1,d3x2,h.q.hi,h.q.hc,h.bi,d4x0,d5x0,d1x0,ut,h.q.hL,z0x1,d0x1,z0x0]
       ·linarith only[d3x3,d5x1,d4x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,h.q.he.1,ezr,ut,h.q.hL,z0x1,d0x1,erz,z0x0]
       ·linarith only[d3x3,d5x0,d4x0,h.q.hr,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,ezr,ut,h.q.hL,z0x1,d0x1,erz,z0x0]
       ·linarith only[d5x0,d4x0,ezr,h.q.hv.1,h.q.hc,h.bi,d3x3,h.q.he.1,h.pay.pole.1,re,h.q.hL,z0x1,d0x1,erz,z0x0]
       ·linarith only[d5x0,d4x0,h.q.hi,h.q.hv.1,d3x2,h.q.hc,h.bi,d1x0,h.q.hr,ut,h.q.hL,z0x1,d0x1,erz,z0x0]
     ·linarith only[d3x3,d1x0,ez,h.q.hr,d3x2,h.q.hc,h.bi,erz,h.q.hv.1,h.q.he.1,ut,h.q.hL,z0x1,d0x1,z0x0]
     ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
        ·rcases alignedPay with d7x0|d7x0
         ·linarith only[d3x3,hz.hw,ut,h.q.he.1,h.q.hc,h.bi,d6x0,h.q.hr,d1x0,erz,h.q.hL,z0x1,d0x1,d7x0,z0x0]
         ·linarith only[h.limit,d7x0,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,h.q.hr,d1x0,ut,h.q.hL,z0x1,d0x1,erz,z0x0]
        ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
         ·linarith only[d6x1,h.q.hr,d6x0,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,d7x0,z0x0]
         ·linarith only[d7x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
        ·linarith only[d3x3,d6x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
        ·rcases alignedPay with d7x0|d7x0
         ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,d7x0,z0x0]
         ·linarith only[d7x0,hz.hw,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
        ·rcases alignedPay with d7x0|d7x0
         ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,d7x0,z0x0]
         ·linarith only[d7x0,hz.hw,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
        linarith only[d3x3,ez,h.q.hi,h.q.hc,h.bi,av,vr,d4x0,d1x0,ut,h.q.hL,z0x1,d0x1,d5x1,z0x0]
      ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
       ·exfalso;linarith only[d1x0,d5x0]
       ·exfalso;linarith only[d5x0,d3x1]
       ·linarith only[ezr,h.pay.pole.1,h.q.hi,h.q.hr,h.q.he.1,h.q.hc,h.bi,d5x0,un,d4x0,h.limit,h.q.hL,z0x1,d0x1,z0x0]
       ·linarith only[re,d5x1,ezr,h.limit,h.q.hc,h.bi,d4x0,h.q.hi,h.q.he.1,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,z0x0]
       ·linarith only[h.q.hr,d5x0,h.q.he.1,d4x0,h.q.hc,h.bi,av,h.q.hi,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,z0x0]
       ·linarith only[d5x0,ezr,h.q.hi,d4x0,h.q.hc,h.bi,h.limit,re,h.q.he.1,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,z0x0]
       ·linarith only[d5x0,ezr,h.q.hi,d4x0,h.q.hc,h.bi,h.limit,re,h.q.he.1,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,z0x0]
     ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
      ·rcases alignedPay with d5x0|d5x0
       ·linarith only[d3x3,ut,h.q.he.1,h.q.hc,h.bi,h.q.hr,d4x0,hz.hw,d1x0,erz,h.q.hL,z0x1,d0x1,d5x0,z0x0]
       ·linarith only[h.limit,d5x0,erz,ez,h.q.hc,h.bi,h.q.hv.1,h.q.hr,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,z0x0]
      ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d3x3,d4x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,z0x0]
       ·linarith only[d5x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
      ·linarith only[d3x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
      ·rcases alignedPay with d5x0|d5x0
       ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d3x3,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,z0x0]
       ·linarith only[d5x0,h.q.hr,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
      ·rcases alignedPay with d5x0|d5x0
       ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d3x3,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,z0x0]
       ·linarith only[d5x0,h.q.hr,h.q.hv.2,hz.hw,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,z0x0]
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exfalso;linarith only[d1x0,d2x0]
    ·rcases splitGap53 h.modT (by decide) (34) with d3x0|d3x0
     ·rcases step53 k (15) with d4x0|d4x0
      ·linarith only[h.q.hv.1,d3x0,ezr,h.q.hc,h.bi,erz,d2x1,d4x0,av,hz.hw,h.q.hL,z0x1,d0x1,h.q.hr,z0x0]
      ·linarith only[h.pay.floor,d4x0,h.q.hv.1,ezr,h.q.hc,h.bi,av,d2x1,erz,hz.hw,un,h.q.hL,z0x1,d0x1,z0x0]
     ·linarith only[un,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,h.q.ha,z0x0,erz,h.pay.floor,h.q.hL,z0x1,d0x1,ezr,d3x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[rb,h.limit,ez,h.q.hr,h.q.hv.2,h.q.hc,h.bi,d2x1,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.hr,d1x0,ut,h.q.hL,z0x1,d0x1,h.limit,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,un,h.pay.pole.1,re,h.q.hL,z0x1,d0x1,h.limit,z0x0]
     ·linarith only[d2x3,d1x0,ez,h.q.hr,d2x2,h.q.hc,h.bi,erz,h.q.hv.1,h.q.he.1,ut,h.q.hL,z0x1,d0x1,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,h.q.he.2,h.q.hc,h.bi,h.limit,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hi,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,h.q.he.2,h.q.hc,h.bi,h.limit,h.pay.pole.1,ut,h.q.hL,z0x1,d0x1,h.q.hi,z0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.pay.floor,hz.hw,h.q.hr,h.q.hv.2,ezr,h.q.hc,h.bi,erz,d2x1,h.q.hv.1,av,h.q.hL,z0x1,d0x1,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.pay.floor,hz.hw,h.q.hr,h.q.hv.2,ezr,h.q.hc,h.bi,erz,d2x1,h.q.hv.1,av,h.q.hL,z0x1,d0x1,z0x0]
    ·linarith only[d1x0,h.q.hr,ez,az,hz.hw,h.q.hc,h.bi,erz,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,ezr,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,h.q.he.2,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,h.q.he.2,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x1,h.q.he.2,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·obtain ⟨d0x0,d0x1⟩:=jointFarLeft73 mix z0x0
   rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
   ·rcases hf with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
     ·rcases step53 p (2509) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
       ·exfalso;linarith only[h.pay.floor,h.q.he.2,h.q.hK,h.q.ha,h.q.hv.1,d3x0,h.q.hv.2,d4x0,d5x0]
       ·linarith only[h.q.hK,d2x0,h.q.he.2,h.pay.floor,d3x0,h.q.hc,h.bi,av,h.q.hv.2,d5x0,d1x0,ut,h.q.hL,z0x1,d0x1,hg]
      ·rcases step53 w (-646) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
        ·linarith only[lf,h.q.hc,h.q.hv.2,h.q.hK,d3x0,d2x0,h.bi,h.q.hv.1,cm,d1x0,uk,h.q.hL,z0x1,d0x1,d6x0]
        ·linarith only[h.q.hv.1,d2x0,ie,lf,ut,h.q.hv.2,h.q.hc,h.bi,d6x0,hg,d5x0,d1x0,h.q.hL,z0x1,d0x1]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,d3x0,d5x0,h.q.hK,h.q.hv.2,d6x0]
        ·linarith only[h.q.hK,d2x0,h.q.he.2,d6x0,d3x0,h.q.hc,h.bi,h.q.hv.2,hg,d1x0,ut,h.q.hL,z0x1,d0x1,d4x0]
     ·linarith only[av,cm,d1x0,h.q.he.2,ie,d2x0,h.bi,h.pay.floor,h.q.hi,lf,h.q.hK,ut,h.q.hL,z0x1,d0x1,d3x0]
    ·linarith only[z0x0,d2x0,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,hg]
   ·rcases hf with d2x0|d2x0
    ·linarith only[ie,d2x0,d1x1,h.so,h.q.he.2,h.q.hc,h.bi,av,h.pay.pos,h.q.hi,h.q.hK,h.q.hL,z0x1,d0x1,uk,hg]
    ·linarith only[h.q.hv.1,d2x0,h.q.he.1,z0x0,h.so,d1x0,h.q.hc,h.b0,av,h.pay.pos,h.q.hi,un,h.q.hL,z0x1,d0x1,hg]
  ·obtain ⟨d0x0,d0x1,d0x2⟩:=jointFarOne73 mix z0x0 (by decide)
   rcases hf with d1x0|d1x0
   ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.bi,ie,d1x0,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,h.q.he.1,hg]
   ·linarith only[h.so,z0x0,h.q.he.1,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,hg]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pos,h.so,ie,her,gr,h.bi,h.q.he.1,h.q.hi,uv,ut,d0x1,z0x2,d0x2,h.q.hc,z0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,h.bi,av,cm,h.q.hi,uv,ut,h.q.hL,z0x2,d0x1,d0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,ut,cm,uv,h.q.hi,h.q.hL,z0x2,d0x1,z0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,ut,h.q.hL,z0x1,d0x1,z0x0]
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
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,ut,d0x0,wax1,d0x1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.bi,ie,h.pay.pos,uv,ut,d0x0,wax1,d0x1,lmu,h.q.he.1,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,ut,wax3,d0x0,hg,d0x3,wax1]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.bi,ie,h.pay.pos,uv,ut,wax3,d0x0,hg,d0x3,h.q.he.1,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,ut,hg,d1x0,d0x3,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,ut,hg,d1x0,d0x3,lmu,h.q.he.1,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[ur,re,hk,ie,g0x0,h.bi,h.so,h.q.hi,h.pay.pos,ue,ut,cm,d0x2,wax0,wax2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,h.q.hv.1,cm,h.pay.pos,av,ut,y2,hL,y,lmu2,d1x0,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.he.1,d0x0,h.so,h.b0,h.pay.pole.1,un,h.q.hr,h.q.ha,y,h.q.hi,h.pay.pos,lmu2,y2,av,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,h.q.he.1,d1x0,h.so,h.b0,h.pay.pole.1,h.q.hv.1,h.q.hr,h.q.ha,y2,h.q.hi,lmu,h.pay.pos,y,av,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.bi,cm,h.pay.pos,uv,ut,y2,rv,y,lmu2,d1x0,ur,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,ut,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases step53 r (57) with d1x0|d1x0
    ·linarith only[ie,high.eq,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,d1x0,hg,h.pay.pos,av,ut,h.q.hL,wax1,d0x1,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (35) with d4x0|d4x0
       ·linarith only[h.pay.pos,h.q.hv.1,h.so,d3x0,d4x0,d1x0,g0x0,h.b0,ie,cm,ut,h.q.hL,wax1,d0x1,wax0]
       ·linarith only[cm,d1x0,h.q.hi,d3x0,h.pay.pos,g0x0,h.bi,d4x0,d2x0,wax0,ut,h.q.hL,wax1,d0x1,ie]
      ·linarith only[h.q.hi,h.so,d3x1,d2x0,wax0,h.q.hc,h.b0,h.pay.pos,d3x2,hg,high.eq,um,h.q.hL,wax1,d0x1,h.q.he.1]
     ·linarith only[av,h.so,hg,d2x0,h.q.hi,h.pay.pos,h.q.hc,h.b0,d2x1,wax0,high.eq,ut,h.q.hL,wax1,d0x1,ie]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.he.1,high.eq,h.b0,h.so,la,h.q.hi,h.q.hc,av,h.pay.pos,hg,h.q.hv.1,ut,wax1,wax3,d0x3,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,d2x0,h.q.ha,high.eq,h.b0,hg,wax0]
     ·linarith only[la,high.eq,d2x0,d1x0,av,h.q.hc,h.b0,h.q.ha,hg,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.q.hL,wax2,d0x2,wax0]
    ·linarith only[d1x0,high.eq,ie,g0x0,cm,h.b0,h.pay.pos,h.q.he.1,h.q.hi,av,ut,h.q.hL,wax2,d0x2,h.so,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (23) with d4x0|d4x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exfalso;linarith only[ie,hg,h.q.ha,h.q.hv.1,lm,d5x0,h.q.hv.2]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 k (53) with d8x0|d8x0
           ·linarith only[d6x0,cm,d8x0,d5x0,lm,g0x0,h.bi,d4x0,d2x1,high.eq,d3x0,d7x0,wax1,wax2,d0x2,wax0]
           ·linarith only[d4x0,h.q.hi,d3x0,wax0,d6x0,g0x0,h.bi,h.q.ha,d2x1,high.eq,d8x0,av,wax1,wax2,d0x2,cm]
          ·exfalso;linarith only[h.q.hv.2,hg,d3x0,lm,h.q.hv.1,d7x2,h.q.he.2]
         ·exfalso;linarith only[d1x0,d6x4]
       ·rcases step53 p (27) with d5x0|d5x0
        ·rcases step53 r (42) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,h.q.ha,d6x0,hg,lm,h.q.hv.2,ie]
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
           ·rcases step53 T (99) with d9x0|d9x0
            ·rcases splitGap53 h.modT (by decide) (24) with d10x0|d10x0
             ·exfalso;linarith only[d6x0,d10x0,ie,high.eq,lm,g0x0,h.q.hv.1,d2x1,d5x0,un,d3x0,wax0]
             ·exfalso;linarith only[d10x0,d9x0,un]
            ·rcases step53 k (52) with d10x0|d10x0
             ·exfalso;linarith only[h.q.hv.2,ie,lm,g0x0,h.q.hv.1,d10x0,high.eq,wax0]
             ·rcases step53 b (0) with d11x0|d11x0
              ·rcases step53 i (0) with d12x0|d12x0
               ·exfalso;linarith only[d5x0,high.w5,high.eq,g0x0,d12x0,d3x0,h.pay.floor,wax0,d10x0]
               ·linarith only[d12x0,cm,ie,high.eq,d10x0,d7x0,g0x0,d11x0,wax0,d2x1,h.pay.floor,d6x0,wax1,wax2,d0x2,d8x0]
              ·linarith only[h.q.hv.2,cm,ie,high.eq,d10x0,h.bi,g0x0,wax0,d11x0,d2x1,h.pay.floor,d6x0,wax1,wax2,d0x2,d8x0]
           ·exfalso;linarith only[d8x2,hg,h.q.he.2,lm,h.q.hv.2,d3x0,h.q.hv.1]
          ·exfalso;linarith only[d7x4,d4x0,un]
        ·rcases step53 r (42) with d6x0|d6x0
         ·exfalso;linarith only[hg,ie,h.q.hv.2,h.q.ha,lm,d6x0,h.q.hv.1]
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
           ·rcases step53 T (96) with d9x0|d9x0
            ·rcases step53 p (30) with d10x0|d10x0
             ·rcases step53 b (0) with d11x0|d11x0
              ·rcases step53 i (0) with d12x0|d12x0
               ·exfalso;linarith only[d3x0,d12x0,d10x0,lm,g0x0,d6x0,high.eq,h.pay.floor,wax0]
               ·linarith only[d5x0,d4x0,ie,d12x0,g0x0,d11x0,h.q.hv.2,lm,d6x0,cm,d8x0,wax1,wax2,d0x2,high.eq,wax0]
              ·rcases step53 k (52) with d12x0|d12x0
               ·exfalso;linarith only[h.q.hv.2,lm,g0x0,d12x0,h.q.hv.1,high.eq,ie,wax0]
               ·exfalso;linarith only[d10x0,d9x0,d11x0,h.bi,high.eq,g0x0,h.q.he.2,d2x1,d12x0,un,d3x0,wax0]
             ·rcases step53 b (0) with d11x0|d11x0
              ·rcases step53 i (0) with d12x0|d12x0
               ·rcases step53 k (53) with d13x0|d13x0
                ·exfalso;linarith only[high.eq,d3x0,d13x0,d12x0,lm,g0x0,d6x0,wax0]
                ·linarith only[cm,d4x0,high.eq,h.q.hi,d7x0,g0x0,h.bi,d8x0,d6x0,h.pay.floor,d13x0,wax1,wax2,d0x2,d3x0,wax0]
               ·linarith only[d10x0,d4x0,ie,d12x0,g0x0,d11x0,h.q.hv.2,lm,d6x0,high.eq,d8x0,wax1,wax2,d0x2,cm,wax0]
              ·linarith only[d10x0,d4x0,d11x0,h.bi,high.eq,g0x0,ie,h.q.hv.2,lm,d6x0,d8x0,wax1,wax2,d0x2,cm,wax0]
            ·rcases step53 b (0) with d10x0|d10x0
             ·rcases step53 i (0) with d11x0|d11x0
              ·rcases step53 k (53) with d12x0|d12x0
               ·exfalso;linarith only[d12x0,high.eq,lm,g0x0,d3x0,d6x0,d11x0,wax0]
               ·linarith only[cm,d7x0,high.eq,h.q.hi,d8x0,g0x0,h.bi,d12x0,d3x0,h.pay.floor,d6x0,wax1,wax2,d0x2,d9x0,wax0]
              ·linarith only[d5x0,d9x0,high.eq,d7x0,d11x0,g0x0,d10x0,lm,d6x0,d8x0,ie,wax1,wax2,d0x2,cm,wax0]
             ·rcases step53 k (52) with d11x0|d11x0
              ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,ie,lm,g0x0,d11x0,high.eq,wax0]
              ·linarith only[d5x0,high.eq,h.bi,d7x0,cm,g0x0,wax0,d8x0,d2x1,ie,d11x0,d10x0,wax1,wax2,d0x2,d6x0]
           ·exfalso;linarith only[hg,h.q.he.2,lm,h.q.hv.1,d8x2,h.q.hv.2,d3x0]
          ·exfalso;linarith only[d4x0,d7x4,un]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 k (53) with d6x0|d6x0
         ·linarith only[h.q.hv.1,cm,d6x0,ie,high.eq,g0x0,h.bi,d3x0,d2x1,h.pay.floor,d5x0,wax1,wax2,d0x2,lm,wax0]
         ·linarith only[h.pay.floor,h.q.hi,wax0,high.eq,g0x0,h.bi,d4x0,d2x1,h.q.he.1,d6x0,d5x0,wax1,wax2,d0x2,d3x0,cm]
        ·rcases step53 k (53) with d6x0|d6x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,d6x0,lm,high.eq,g0x0,ay,d7x0,d3x0,ie,wax0]
          ·rcases step53 r (44) with d8x0|d8x0
           ·exfalso;linarith only[h.q.hv.1,ie,d7x0,lm,ya,d8x0,hg,d3x0]
           ·linarith only[uv,cm,high.w5,h.pay.floor,high.eq,g0x0,h.bi,d6x0,d2x1,ie,um,wax1,wax2,d0x2,d8x0,wax0]
         ·linarith only[h.pay.floor,h.q.hi,wax0,high.eq,g0x0,h.bi,uv,d2x1,d6x0,av,d5x0,wax1,wax2,d0x2,h.q.he.1,cm]
       ·exfalso;linarith only[d1x0,d4x4]
    ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
     ·rcases step53 r (42) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d1x1,d3x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (158) with d5x0|d5x0
        ·exfalso;linarith only[d1x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d1x1,h.q.he.2,d5x0,d2x0,wax0]
        ·rcases step53 k (53) with d6x0|d6x0
         ·linarith only[high.eq,d2x0,d6x0,h.q.hv.2,d3x0,g0x0,h.bi,cm,d5x0,d1x2,d1x0,ut,wax1,wax2,d0x2,wax0]
         ·linarith only[d1x3,d2x0,h.q.hi,av,h.q.he.2,hg,h.q.hc,h.bi,d6x0,high.eq,h.pay.pole.1,un,wax1,wax2,d0x2,wax0]
       ·exfalso;linarith only[high.eq,d4x0,d2x0,high.w2,hg,h.q.hv.2,d4x1,h.q.he.2]
     ·linarith only[d1x3,d1x1,h.q.hi,d1x2,d2x0,g0x0,h.bi,cm,high.eq,d1x0,ut,wax1,wax2,d0x2,ie,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (53) with d5x0|d5x0
        ·exfalso;linarith only[d4x0,d1x1,g0x0,high.eq,lm,d2x0,d5x0,wax0]
        ·linarith only[d1x3,h.q.hi,high.eq,h.q.ha,d5x0,g0x0,h.bi,d2x0,h.q.he.2,d1x0,ut,wax1,wax2,d0x2,cm,wax0]
       ·exfalso;linarith only[d4x0,h.q.he.2,d1x1,d2x0]
      ·exfalso;linarith only[h.bi,h.q.he.2,d1x1,d2x0,d3x0]
     ·exfalso;linarith only[h.q.hi,d2x0,d1x2,h.q.he.2,high.w2,d2x1]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,d1x1,g0x0,h.bi,cm,ie,h.q.he.1,d1x0,ut,wax1,wax2,d0x2,wax0]
    ·linarith only[d1x3,cm,h.q.he.1,d1x1,ie,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,wax1,wax2,d0x2,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exfalso;linarith only[d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
       ·linarith only[h.pay.floor,cm,av,high.w2,d3x0,g0x0,h.bi,h.q.hv.1,d2x1,lm,high.eq,ie,h.q.hL,y7,d0x1,wax0]
       ·linarith only[h.pay.floor,cm,high.eq,ie,h.q.hi,g0x0,h.bi,d3x0,d2x1,av,uv,h.q.hL,y7,d0x1,lm,wax0]
     ·linarith only[d1x3,high.eq,h.q.hv.1,d1x1,lm,h.q.he.1,g0x0,h.bi,cm,d1x0,ut,h.q.hL,y7,d0x1,high.w2,wax0]
     ·linarith only[d1x3,h.q.hv.2,cm,high.w5,high.w2,g0x0,h.bi,h.q.he.2,d1x0,lm,ut,h.q.hL,y7,d0x1,high.eq,wax0]
     ·linarith only[d1x3,h.q.hv.1,cm,high.eq,d1x1,g0x0,h.bi,h.q.he.1,lm,d1x0,ut,h.q.hL,y7,d0x1,ie,wax0]
     ·linarith only[d1x3,h.q.he.1,cm,d1x1,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,h.q.hL,y7,d0x1,ie,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exfalso;linarith only[d1x0,d2x0]
      ·linarith only[h.pay.floor,cm,high.eq,ie,h.q.hi,g0x0,h.bi,lm,d2x1,high.w2,h.q.he.1,av,h.q.hL,wax1,d0x1,ge8]
     ·linarith only[d1x3,high.eq,high.w2,d1x1,lm,h.q.he.1,g0x0,h.bi,cm,h.q.hv.1,d1x0,ut,h.q.hL,wax1,d0x1,ge8]
     ·linarith only[d1x3,h.q.he.2,cm,high.w5,h.q.hv.2,g0x0,h.bi,high.w2,d1x0,lm,ut,h.q.hL,wax1,d0x1,high.eq,ge8]
     ·linarith only[d1x3,lm,h.q.he.1,high.eq,d1x1,g0x0,h.bi,h.q.hv.1,cm,d1x0,ut,h.q.hL,wax1,d0x1,ie,ge8]
     ·linarith only[d1x3,h.q.hv.1,cm,d1x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d1x0,ut,h.q.hL,wax1,d0x1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,la,g0x1,h.q.hi,d0x0,h.b0,h.q.he.1,h.so,h.pay.pos,h.q.hv.1,ut,h.q.hL,y,y2,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,la,h.b0,h.pay.pos,g0x0,h.q.he.1,h.q.hv.1,ut,d0x1,y,y2,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.pay.floor,g0x1,h.q.he.1,ie,high.eq,g0x0,h.bi,lm,d2x1,h.q.hi,high.w2,av,h.q.hL,y,y2,d0x0]
    ·linarith only[d1x3,h.q.he.1,h.q.hv.1,g0x1,lm,high.eq,d1x1,h.bi,g0x0,d1x0,ut,h.q.hL,y,y2,high.w2,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,h.q.hv.2,h.bi,h.q.he.2,high.w2,lm,d1x0,ut,h.q.hL,y,y2,high.eq,d0x0]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,ie,d1x1,h.bi,g0x1,g0x0,h.q.he.1,d1x0,ut,h.q.hL,y,y2,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,h.q.he.1,high.eq,h.q.hv.1,h.bi,ie,d1x1,lm,d1x0,ut,h.q.hL,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,la,d0x0,h.q.hi,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,h.q.hv.1,ut,h.q.hL,y,y2,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,la,high.eq,h.q.hv.1,h.b0,h.q.he.1,g0x0,h.pay.pole.1,h.so,d0x1,y,y2,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hv.1,lm,ie,high.eq,h.pay.floor,h.bi,h.q.he.2,cm,high.w2,av,ut,h.q.hL,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,lm,h.bi,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,y,y2,g0x0]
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
theorem G32Pay73skipx252a0n0SB:MixRules62 .skip 32 ⟨3297687331909360588969451136,3297687331909360588969451136,-5898310685107628602897352064,598910973725664814630120208,2350244368828149486818555824,-2949155342553814301448676032,-749657815183310835617470384,0,333228165618609309934891216,5898310685107628602897352064,80029327682241932560054272,117900348817588561360794240,-1104317287239461175327752672,0,86191401389950028096441960,2919884197939389348948247,83421336565093654988348899⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[ezr,h.q.hr,h.q.he.1,az,d0x0,h.q.hc,hz.hw,d2x1,erz,h.q.hL,h.q.hX,z0x1,h.pay.pos,z0x0]
    ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d1x1,h.pay.pos,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x0,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x0,d1x1]
     ·linarith only[d1x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d1x2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d2x0,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[h.limit,h.q.hv.2,h.q.hv.1,h.q.hc,ezr,erz,d2x1,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[d2x0,erz,ezr,h.limit,h.q.hc,h.q.he.1,h.pay.pole.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·linarith only[d2x0,erz,ezr,h.limit,h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[d1x3,h.q.hr,h.pay.pole.1,h.q.hc,ezr,erz,un,d0x0,h.q.he.1,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,hz.hw,h.limit,ut,h.q.hc,h.q.hv.2,d1x0,erz,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
       ·linarith only[h.limit,d4x1,h.q.hv.2,h.q.he.1,h.q.hc,ezr,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·linarith only[d4x0,h.q.he.1,d1x3,h.q.hr,h.q.hc,d2x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
       ·linarith only[d4x0,h.q.he.1,erz,h.q.hr,h.q.hc,ezr,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
       ·linarith only[d4x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,ezr,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·linarith only[d1x3,d3x0,ez,d0x0,h.q.hc,h.q.hv.2,d1x2,d2x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exfalso;linarith only[vr,h.q.he.1,d0x0,d1x2,d2x0,h.q.hv.2,vw,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,d3x0,re,d4x0,h.q.hc,ezr,d2x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·linarith only[d4x0,h.q.he.1,h.q.hv.1,h.limit,h.q.hc,d1x0,erz,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d4x0,d0x0,d3x0,h.q.he.1,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,ezr,d4x1,h.q.hr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,ut,z0x0]
      ·linarith only[d1x3,d3x0,h.q.he.1,ezr,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hr,h.q.hc,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,ezr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,d3x0,h.pay.pole.1,un,h.q.hc,h.q.he.1,d0x0,ezr,h.q.hr,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,ezr,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exfalso;linarith only[vw,h.q.he.1,d0x0,d2x0,vr,d1x2,h.q.hv.2,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,erz,d5x0,d2x0,h.q.hc,ut,re,d0x0,ezr,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
        ·linarith only[d5x0,ut,h.limit,h.q.hc,d1x0,erz,h.q.hv.1,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d1x3,erz,h.q.hr,h.q.he.1,h.q.hc,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d5x1,ut,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,h.q.hr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,erz,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[h.limit,d5x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[h.limit,d5x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
      ·linarith only[d1x3,ez,d1x2,d0x0,h.q.hc,d2x0,d3x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exfalso;linarith only[h.q.he.1,d0x0,d2x0,vr,vw,d1x2,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[h.pay.floor,h.q.hr,h.q.he.1,ezr,h.q.hc,hz.hw,d1x1,erz,h.pay.pos,h.q.hL,h.q.hX,z0x1,av,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[d0x0,ezr,h.q.hv.1,az,h.q.hc,hz.hw,d2x1,erz,h.q.hv.2,h.q.hL,h.q.hX,z0x1,av,z0x0]
    ·linarith only[d0x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,h.q.hi,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[d1x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d1x2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d2x0,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,h.pay.pole.1,h.limit,d2x1,ezr,un,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.pay.pole.1,h.q.hc,h.q.he.1,h.q.hv.1,erz,ezr,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d5x0,d1x1]
        ·linarith only[d1x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d5x0,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
        ·linarith only[d1x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
        ·linarith only[d1x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
        ·linarith only[d5x0,h.q.he.1,d1x3,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,h.q.hv.1,h.q.he.1,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
       ·linarith only[h.limit,d4x1,erz,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·linarith only[d4x0,erz,h.q.he.1,d1x3,h.q.hc,ezr,h.q.hv.2,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·linarith only[d4x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·linarith only[d4x0,h.q.he.1,h.limit,erz,h.q.hc,ezr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
      ·linarith only[d1x3,d3x0,h.q.he.2,erz,h.q.hc,d2x0,h.q.hi,d1x0,ut,h.q.hL,h.q.hX,z0x1,re,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,ezr,ut,h.q.he.1,h.q.hc,d3x0,h.q.hr,d1x0,erz,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,h.limit,ez,h.q.he.1,h.q.hc,h.q.hv.1,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,d3x1,h.q.hr,d3x0,erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
       ·linarith only[h.q.hv.2,d4x1,h.limit,erz,h.q.hc,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·linarith only[d1x3,d3x0,h.q.he.1,ezr,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,ezr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,d3x0,h.pay.pole.1,un,h.q.hc,h.q.he.1,erz,ezr,h.q.hr,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,ezr,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,d0x0,ez,h.q.hv.2,h.q.hc,h.q.hi,vr,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,ezr,ut,h.q.he.1,h.q.hc,d3x0,h.q.hr,d1x0,erz,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,h.limit,ez,h.q.he.1,h.q.hc,h.q.hv.1,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d3x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x1,h.limit,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[h.limit,d4x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[h.limit,d4x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,d0x0,ez,h.q.hv.2,h.q.hc,h.q.hi,vr,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d1x0,h.q.hv.2,h.pay.pos,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[d1x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,h.q.hi,z0x0]
     ·linarith only[d2x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d2x3,h.q.hv.2,ez,erz,h.q.hc,d2x2,d0x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·linarith only[d2x3,d1x0,ez,erz,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d2x3,d1x0,ez,h.q.hi,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,h.q.hv.1,h.q.hv.2,ezr,h.q.hc,erz,d1x1,av,hz.hw,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[az,h.q.he.1,d1x0,hz.hw,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[d1x0,h.q.hr,h.q.hv.1,az,ez,h.q.hc,erz,h.q.hv.2,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ezr,h.q.hv.2,h.q.hc,erz,d1x1,h.q.hv.1,av,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[kz,kwz,ez,h.q.hc,h.q.hi,h.pay.pos,uk,ut,h.q.hL,h.q.hX,z0x1,uv,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,ie,uk,h.pay.floor,h.q.hc,av,h.pay.pos,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,h.q.he.2,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,ut,h.q.hL,d0x0,z0x1,h.q.he.1,hg]
    ·rcases splitGap53 h.q.hp (by decide) (17) with d2x0|d2x0
     ·linarith only[h.so,z0x0,ie,h.q.ha,h.q.hv.1,h.q.hc,h.b0,av,d1x0,h.pay.pos,h.pay.pole.1,d2x0,h.q.hL,d0x0,z0x1,hg]
     ·linarith only[cm,z0x0,h.q.hi,ie,d2x0,h.so,h.b0,av,d1x0,h.pay.pos,ut,h.q.hL,d0x0,z0x1,h.q.hc,h.q.he.1]
   ·linarith only[h.so,z0x0,h.q.hi,gr,ie,h.b0,cm,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,ut,d0x1,h.q.hX,z0x2,h.q.he.1,z0x0]
    ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,un,h.pay.pole.1,d0x1,h.q.hX,z0x2,d0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,av,cm,h.q.hi,uv,ut,h.q.hL,h.q.hX,z0x2,d0x0]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,ut,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,uv,cm,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,wax0,hX,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,wax0,hX,wax1,lmu,h.q.he.1,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,wax3,wax0,hg,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,wax3,wax0,hg,xmu,h.q.he.1,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,hg,d0x0,xmu,lmu,h.q.he.1,wax3]
   ·linarith only[ur,re,h.q.hs,ie,g0x0,h.b0,h.so,h.q.hi,h.pay.pos,hk,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,ut,y,hX,hL,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,h.q.he.1,cm,h.pay.pos,ut,y,rv,xmu,lmu,ur,g0x0]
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
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·linarith only[hw,high.eq,ut,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,av,hg,ie,h.pay.pos,wax1,h.q.hX,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,d1x0,h.b0,h.q.hv.2,hg,wax0]
     ·linarith only[hg,h.pay.pos,h.pay.pole.1,av,d1x0,h.q.hc,h.b0,wax0,d0x0,h.q.hv.2,high.eq,un,h.q.hL,h.q.hX,wax1,la]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d0x0,g0x0,h.so,h.q.hi,cm,h.b0,wax0,h.pay.pos,h.q.he.1,ut,h.q.hL,h.q.hX,wax1,d1x0,ie]
     ·rcases step53 r (30) with d2x0|d2x0
      ·exfalso;linarith only[hg,h.so,high.eq,d0x0,d1x2,ie,h.b0,d2x0,h.q.hv.1,wax0]
      ·linarith only[h.q.hi,d2x0,h.q.he.1,d1x0,cm,uv,g0x0,h.b0,wax0,h.so,h.pay.pos,d1x1,h.q.hL,h.q.hX,wax1]
   ·rcases step53 r (25) with d0x0|d0x0
    ·linarith only[d0x0,high.eq,h.b0,h.q.hv.1,h.q.ha,h.q.hc,h.so,h.pay.pos,hg,ie,av,ut,wax1,wax2,wax3,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.he.1,d0x0,h.q.hi,h.so,d2x0,g0x0,h.b0,d1x0,cm,h.pay.pos,ut,wax1,wax2,wax3,wax0]
      ·linarith only[h.q.hi,h.so,wax0,d2x1,d2x2,h.q.hc,h.pay.pos,d1x0,hg,h.b0,high.eq,um,wax1,wax2,wax3,h.q.he.1]
     ·linarith only[ie,h.so,h.q.hi,d1x0,d1x1,h.pay.pos,h.q.hc,av,h.b0,hg,high.eq,ut,wax1,wax2,wax3,wax0]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d1x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
     ·exfalso;linarith only[ie,high.eq,h.q.hv.1,d0x0,h.q.ha,h.so,h.b0,hg,d1x0,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·linarith only[h.q.hi,h.pay.pos,h.so,cm,g0x0,h.b0,d1x0,d3x0,d0x0,d2x0,ut,h.q.hL,wax1,wax2,wax0]
       ·rcases step53 k (21) with d4x0|d4x0
        ·linarith only[cm,d2x0,h.pay.pos,ie,g0x0,h.so,d3x0,h.b0,d4x0,ut,h.q.hL,wax1,wax2,h.q.hv.1,wax0]
        ·linarith only[cm,d3x0,h.pay.pos,h.q.hi,g0x0,d1x0,h.q.he.1,d2x0,ut,h.q.hL,wax1,wax2,d4x0,wax0]
      ·rcases step53 k (21) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exfalso;linarith only[high.eq,d4x0,d3x0,h.q.hv.1,h.so,h.b0,hg,d2x2,ie,wax0]
        ·linarith only[high.eq,d4x0,d3x0,uv,h.pay.pos,h.b0,h.q.hc,h.so,hg,d2x2,d2x1,um,h.q.hL,wax1,wax2,wax0]
       ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d2x1,d4x0]
        ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
         ·exfalso;linarith only[d2x1,d5x0]
         ·rcases step53 r (24) with d6x0|d6x0
          ·exfalso;linarith only[high.eq,d3x0,d2x2,hg,d6x0,wax0]
          ·linarith only[h.pay.pos,d6x0,h.q.he.1,high.eq,d2x0,g0x0,uv,d5x1,d3x0,h.q.hi,h.q.hL,wax1,wax2,cm,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,d1x1,h.q.he.2,d1x3,hg,d2x0,wax0]
      ·linarith only[high.eq,h.pay.floor,d1x0,uv,cm,h.q.hi,g0x0,d2x0,ie,ut,h.q.hL,wax1,wax2,d1x1,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·linarith only[h.q.hv.1,d2x0,h.q.he.2,h.pay.floor,lm,h.q.hc,h.q.ha,d1x1,high.w2,h.q.hv.2,av,h.q.hL,h.q.hX,y7,wax0]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases splitGap53 h.modT (by decide) (26) with d5x0|d5x0
          ·rcases step53 k (34) with d6x0|d6x0
           ·linarith only[h.q.hv.1,cm,high.eq,d6x0,ie,d2x0,g0x0,lm,d1x1,d5x0,d4x0,h.q.hL,h.q.hX,y7,wax0]
           ·linarith only[d5x0,h.q.hi,h.q.he.1,eq7,d2x0,high.eq,g0x0,d3x0,d1x1,d6x0,d4x0,h.q.hL,h.q.hX,y7,cm]
          ·rcases step53 k (34) with d6x0|d6x0
           ·linarith only[lm,d4x0,high.eq,d1x1,g0x0,cm,d6x0,ie,h.pay.floor,d2x0,h.q.hL,h.q.hX,y7,h.q.hv.1,wax0]
           ·rcases step53 T (110) with d7x0|d7x0
            ·rcases splitGap53 h.modT (by decide) (27) with d8x0|d8x0
             ·linarith only[h.q.he.1,d4x0,d6x0,d8x0,d3x0,d1x1,g0x0,cm,h.q.hi,high.eq,d2x0,h.q.hL,h.q.hX,y7,eq7]
             ·exfalso;linarith only[d8x0,un,d7x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (27) with d9x0|d9x0
              ·exfalso;linarith only[d7x0,d9x0,d4x0]
              ·linarith only[d3x0,h.pay.floor,h.q.he.1,cm,high.eq,g0x0,d4x0,d9x0,d2x0,ay,h.q.hi,h.q.hL,h.q.hX,y7,d8x0,wax0]
             ·linarith only[d3x0,h.pay.floor,d6x0,d7x0,d8x0,h.q.hc,d4x0,ya,h.q.hi,h.q.he.1,hg,h.q.hL,h.q.hX,y7,high.eq,eq7]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
          ·linarith only[high.eq,cm,ie,d5x0,lm,g0x0,d4x2,d1x1,h.pay.floor,um,h.q.hL,h.q.hX,y7,d3x0,wax0]
          ·linarith only[h.pay.floor,cm,high.eq,high.w5,h.q.hi,ie,g0x0,d1x1,h.q.he.1,um,h.q.hL,h.q.hX,y7,d5x0,wax0]
        ·exfalso;linarith only[d0x0,d3x4]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
      ·linarith only[d0x3,av,h.q.hv.2,lm,d0x1,h.q.hc,hg,h.q.he.2,h.pay.pole.1,un,h.q.hL,h.q.hX,y7,d1x0,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (239) with d3x0|d3x0
        ·linarith only[d0x3,d3x0,d2x0,high.eq,ie,g0x0,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,d1x0,wax0]
        ·linarith only[high.eq,h.q.he.1,d2x0,d1x0,g0x0,cm,h.q.hi,wax0,d0x0,ut,h.q.hL,h.q.hX,y7,d0x1,d3x0]
       ·linarith only[d0x3,high.eq,high.w2,h.q.hi,d2x0,g0x0,ie,cm,uv,ut,h.q.hL,h.q.hX,y7,d2x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[d0x3,cm,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.q.hL,h.q.hX,y7,high.eq,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·linarith only[d0x3,h.q.hi,cm,high.eq,ie,d0x1,g0x0,h.q.he.1,lm,d0x0,ut,h.q.hL,h.q.hX,y7,wax0]
     ·linarith only[d0x3,cm,h.q.he.1,d0x1,high.eq,g0x0,h.q.hi,lm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,high.eq,ie,h.q.hi,g0x0,lm,d1x1,high.w2,h.q.he.1,av,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,high.eq,ie,d0x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d0x0,ut,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,d0x0,uv,ut,h.q.hL,h.q.hX,wax1,high.eq,ge8]
     ·linarith only[d0x3,lm,h.q.he.1,high.eq,ie,d0x1,g0x0,h.q.hi,cm,d0x0,ut,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,g0x1,high.w2,ie,h.b0,h.q.hi,h.so,h.pay.pos,h.q.ha,ut,h.q.hL,h.q.hX,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.he.1,d0x0,h.q.hi,high.eq,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,g0x0,h.pay.pole.1,h.so,d0x1,d0x2,y,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,ie,high.eq,h.pay.floor,h.q.he.1,cm,high.w2,av,ut,h.q.hL,h.q.hX,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,ie,h.b0,h.q.hi,h.so,h.pay.pos,h.q.ha,ut,h.q.hL,h.q.hX,y,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
