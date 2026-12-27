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
theorem G128Boost73psiex301a0n0A:JRulesB72 .e .psi 128 ⟨460243698796677891797356032,401659211230596238787586048,-488169554507109085612280320,93889029897730847827130032,301719619306241613754181968,-395608649203972461581312000,-63306924998111206419882320,0,14419069405871779357761473,0,9557110079854927063654400,3025281013311888603137024,-170857105445011305902343058,0,16989184748563437097989398,0,1593790350071462440159182⟩ 11045360199313414284493034 5571023026058477460498656:=by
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
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x3,d0x3,d1x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x3,d0x3,d1x4,bzero]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x3,d0x4,d1x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x3,d0x4,d1x4,bzero]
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
      ·linarith only[d0x0,h.limit,ez,ezr,h.pay.pole.1,h.q.hc,h.bi,d2x1,un,re,h.q.hL,z0x1,d1x1,h.q.hi,d3x1,bzero,z0x0]
      ·linarith only[h.limit,ez,ezr,h.pay.pole.1,h.q.hc,h.bi,d2x1,un,re,d0x0,h.q.hL,z0x1,d1x1,h.q.hi,d3x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d2x1]
       ·linarith only[d2x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d2x2,h.pay.pole.1,un,h.q.hL,z0x1,d1x1,d4x0,d3x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.pay.pole.1,erz,h.q.hc,h.bi,ezr,h.limit,h.q.hv.2,h.q.hr,un,h.q.hL,z0x1,d1x1,h.q.hv.1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,d2x0,h.q.hc,h.bi,erz,h.q.he.1,d2x2,ut,h.q.hL,z0x1,d1x1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.pay.pole.1,ezr,h.q.hv.1,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,h.pay.pole.1,h.q.hr,h.q.hL,z0x1,d1x1,ezr,d3x1,bzero,z0x0]
      ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.q.hr,d3x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d6x0,d2x1]
         ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d6x0,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
         ·linarith only[d2x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
         ·linarith only[d2x3,d6x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d2x3,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x0,erz,ez,h.q.hr,h.q.he.1,h.q.hc,h.bi,d2x0,h.q.hv.1,ut,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
        ·linarith only[h.limit,d5x1,d2x0,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ut,h.q.hL,z0x1,d1x1,ez,d3x1,bzero,z0x0]
        ·linarith only[d5x0,re,d2x3,h.q.hc,h.bi,d2x0,h.q.hv.2,erz,h.q.hv.1,ut,h.q.hL,z0x1,d1x1,h.q.hr,d3x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.hv.2,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,ezr,ut,h.q.hL,z0x1,d1x1,h.q.hr,d3x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,d2x0,h.q.hv.2,h.q.hv.1,ut,h.q.hL,z0x1,d1x1,h.q.hr,d3x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,ez,erz,h.q.hc,h.bi,h.q.hi,h.pay.pole.1,un,re,h.q.hL,z0x1,d1x1,ezr,d3x1,bzero,z0x0]
      ·linarith only[ezr,ez,erz,h.q.hc,h.bi,h.q.hi,h.pay.pole.1,un,re,d2x3,h.q.hL,z0x1,d1x1,h.limit,d3x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d2x3,d2x0,h.q.he.1,d2x2,h.q.hc,h.bi,erz,ez,h.q.hv.1,ut,h.q.hL,z0x1,d1x1,h.q.hr,d3x1,bzero,z0x0]
      ·linarith only[d2x0,h.q.he.1,d2x2,h.q.hc,h.bi,erz,ez,h.q.hv.1,ut,d2x3,h.q.hL,z0x1,d1x1,h.q.hr,d3x2,bzero,z0x0]
     ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,h.q.hr,ezr,h.q.he.1,h.q.hc,h.bi,hz.hw,d3x0,ut,erz,h.q.hL,z0x1,d1x1,d6x0,d5x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.he.1,h.q.hc,h.bi,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,erz,d5x1,bzero,z0x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,h.q.hr,d3x0,h.q.he.1,d2x0,ut,h.limit,h.q.hL,z0x1,d1x1,erz,d5x2,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·linarith only[d2x3,h.q.hi,ez,ezr,h.q.hc,h.bi,vr,d3x0,un,h.pay.pole.1,h.q.hL,z0x1,d1x1,d4x1,d5x1,bzero,z0x0]
        ·linarith only[h.q.hi,ez,ezr,h.q.hc,h.bi,vr,d3x0,un,h.pay.pole.1,d2x3,h.q.hL,z0x1,d1x1,d4x1,d5x2,bzero,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d3x1,erz,d3x0,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d4x1,bzero,z0x0]
        ·linarith only[d5x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
       ·linarith only[d3x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x2,bzero,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x3,d3x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
       ·linarith only[d3x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x2,bzero,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d2x3,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d4x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d4x1,bzero,z0x0]
       ·linarith only[h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,d2x0,ut,d3x0,h.q.hL,z0x1,d1x1,h.q.hv.1,d4x2,bzero,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d2x3,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d4x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d4x1,bzero,z0x0]
       ·linarith only[h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,d2x0,ut,d3x0,h.q.hL,z0x1,d1x1,h.q.hv.1,d4x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d2x3,h.q.hr,ezr,h.q.he.1,h.q.hc,h.bi,hz.hw,d4x0,ut,erz,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d2x3,d4x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d3x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d2x3,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d2x3,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.hv.2,hz.hw,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d3x1,bzero,z0x0]
      ·linarith only[d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pole.1,un,re,d2x3,h.q.hL,z0x1,d1x1,h.limit,d3x2,bzero,z0x0]
    ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hr,ez,az,hz.hw,h.q.hc,h.bi,erz,h.q.hv.1,ut,d0x0,h.q.hL,z0x1,d1x2,ezr,d2x1,bzero,z0x0]
     ·linarith only[h.q.hr,ez,az,hz.hw,h.q.hc,h.bi,erz,h.q.hv.1,ut,d0x0,h.q.hL,z0x1,d1x2,ezr,d2x2,bzero,z0x0]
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
      ·linarith only[d0x0,h.limit,ez,ezr,h.pay.pole.1,h.q.hc,h.bi,d1x1,un,re,h.q.hL,z0x1,d2x1,h.q.hi,d3x1,bzero,z0x0]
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
      ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,h.pay.pole.1,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d1x0,h.q.he.1,d1x2,h.q.hc,h.bi,erz,ez,h.q.hv.1,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pole.1,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pole.1,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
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
      ·linarith only[d0x0,h.limit,ez,ezr,h.pay.pole.1,h.q.hc,h.bi,d1x1,un,re,h.q.hL,z0x1,d2x1,h.q.hi,d3x1,bzero,z0x0]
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
      ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,h.pay.pole.1,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d1x0,h.q.he.1,d1x2,h.q.hc,h.bi,erz,ez,h.q.hv.1,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pole.1,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pole.1,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x1,kz,d1x1,bzero,d0x0]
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
    ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.q.hc,h.bi,h.q.hv.2,h.pay.pos,ut,h.q.hL,z0x1,d1x1,uv,jetCost,bzero,hg]
    ·linarith only[h.so,d1x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.bi,d0x0,h.pay.pos,uv,ut,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d1x1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,d0x0,h.pay.pos,uv,ut,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·linarith only[h.pay.pos,h.so,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,uv,ut,d0x1,z0x2,d1x2,jetCost,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x1,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,h.bi,av,cm,h.q.hi,uv,ut,h.q.hL,z0x2,d1x1,jetCost,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,ut,cm,uv,h.q.hi,h.q.hL,z0x2,d0x1,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,ut,h.q.hL,z0x1,d0x1,jetCost,bzero,z0x0]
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
     linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,h.q.hv.1,wax0,wax1,d3x1,lmu,d4x1,bzero,hg]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,uv,ut,wax0,wax1,d4x1,lmu,d5x1,bzero,hg]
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
     linarith only[hk,h.q.hi,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,h.q.hv.1,wax3,wax0,hg,d3x3,d2x0,d4x3,bzero,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,h.pay.pos,uv,ut,wax3,wax0,hg,d4x3,d3x0,d5x3,bzero,wax1]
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
     linarith only[hk,h.q.hi,h.so,h.q.ha,wax0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,h.q.hv.1,hg,d0x0,d3x3,lmu,d4x3,bzero,wax3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,uv,ut,hg,d0x0,d4x3,lmu,d5x3,bzero,wax3]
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
     linarith only[hk,h.q.hi,h.so,rv,d0x0,g0x0,h.b0,h.q.he.2,av,h.pay.pos,ue,ut,d4x2,cm,d3x2,lmu,re,bzero,wax2]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hi,d5x0,d0x0,g0x0,h.bi,h.q.he.2,h.pay.pos,ut,d4x2,cm,d3x2,wax0,d6x0,um,bzero,wax2]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases step53 k (0) with d9x0|d9x0
       ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
        ·rcases step53 i (0) with d11x0|d11x0
         ·linarith only[re,h.q.hv.1,d11x0,g0x0,hk,h.so,d10x0,h.pay.pos,ut,d4x2,cm,d3x2,wax0,d9x0,h.b0,bzero,wax2]
         ·linarith only[h.so,re,d10x0,ie,g0x0,h.bi,hk,h.pay.pos,ut,d4x2,cm,d3x2,wax0,d11x0,h.q.he.2,bzero,wax2]
        ·linarith only[um,d10x4,d10x1,g0x0,h.bi,h.q.he.2,ie,h.pay.pos,d10x3,d9x0,d4x2,cm,d3x2,wax0,hk,bzero,wax2]
       ·linarith only[hk,re,d5x0,g0x0,h.bi,h.q.hi,h.pay.pos,ut,d4x2,cm,d3x2,wax0,d9x0,h.q.he.2,ue,bzero,wax2]
     ·have vr:=hv d5x0
      rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,g0x0,h.bi,h.q.hi,h.q.he.2,h.pay.pos,uv,ut,d4x2,cm,d3x2,wax0,d6x0,bzero,wax2]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
       ·exfalso;linarith only[vr,h.q.he.2,d9x0]
       ·linarith only[d9x0,ie,h.q.hi,g0x0,h.bi,h.so,h.pay.pos,uv,ut,d4x2,cm,d3x2,wax0,hk,h.q.he.2,bzero,wax2]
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
     ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pos,h.pay.pole.1,h.q.hv.1,y2,hL,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.hv.1,d0x0,h.so,h.b0,h.pay.pole.1,h.q.he.2,h.q.hi,un,y,h.pay.pos,re,lmu3,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,rv,d0x0,h.so,h.b0,h.pay.pole.1,h.q.he.2,h.q.hi,un,y2,h.pay.pos,lmu3,re,y,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,d1x0,rv,d0x0,h.so,h.b0,ue,h.q.he.2,h.q.hi,ut,y2,h.pay.pos,re,y,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.hv.1,d2x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.pay.pos,lmu2,y,y2,d3x0,av,y3,lmu3,bzero,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.hv.1,d2x0,h.so,h.b0,h.pay.pole.1,h.q.he.2,h.q.hi,un,y,h.pay.pos,d1x0,lmu2,y2,av,y3,d3x0,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.hv.2,d3x0,h.so,h.b0,h.pay.pole.1,h.q.he.2,h.q.hi,un,y2,h.pay.pos,lmu,d1x0,y,av,y3,d2x0,bzero,g0x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.bi,cm,h.pay.pos,uv,ut,y2,d1x0,y,lmu3,d3x0,y3,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[d1x0,h.q.hi,lmu2,h.q.ha,d2x0,av,h.b0,h.q.he.2,cm,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.so,y,y2,d3x0,y3,hk,bzero,g0x0]
      ·linarith only[cm,re,d3x0,h.q.hv.1,d2x0,h.so,h.b0,h.pay.pole.1,lmu2,h.q.hi,un,h.q.he.2,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,re,d2x0,rv,d3x0,h.so,h.b0,h.pay.pole.1,lmu,h.q.hi,un,h.q.he.2,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,g0x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases nearDiv53 nuq2 with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.so,d1x0,h.q.hi,d5x0,hk,h.bi,h.q.he.2,h.pay.pos,ut,d4x1,y2,d6x0,y,d3x0,um,y3,d2x0,bzero,g0x0]
         ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[h.so,d1x0,h.q.hi,d5x0,d6x1,hk,h.bi,h.q.he.2,h.pay.pos,ut,d4x1,d7x0,y,d3x0,um,y3,y2,bzero,g0x0]
          ·rcases step53 k (0) with d8x0|d8x0
           ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
            ·rcases step53 i (0) with d10x0|d10x0
             ·linarith only[d1x0,re,d8x0,h.q.hv.1,d6x1,hk,h.so,d9x0,h.pay.pos,h.b0,ut,d4x1,y2,y,d10x0,y3,d7x1,bzero,g0x0]
             ·linarith only[h.so,d1x0,re,d9x0,d6x1,d10x0,h.bi,h.q.he.2,hk,h.pay.pos,ut,d4x1,y2,y,ie,y3,d7x1,bzero,g0x0]
            ·linarith only[um,d1x0,d9x4,d9x1,d6x1,h.bi,h.q.he.2,ie,h.pay.pos,d9x3,d8x0,d4x1,y2,y,hk,y3,d7x1,bzero,g0x0]
           ·linarith only[hk,d1x0,re,d5x0,d6x1,d8x0,h.bi,h.q.hi,h.pay.pos,ue,ut,d4x1,y2,y,h.q.he.2,y3,d7x1,bzero,g0x0]
        ·have vr:=hv d5x0
         rcases nearDiv53 nuq2 with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.so,d1x0,h.q.hv.2,hk,h.bi,h.q.hi,h.q.he.2,h.pay.pos,uv,ut,d4x1,y2,d6x0,y,d3x0,y3,d2x0,bzero,g0x0]
         ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[h.so,d1x0,h.q.hv.2,d6x1,hk,h.bi,h.q.hi,h.q.he.2,h.pay.pos,uv,ut,d4x1,d7x0,y,d3x0,y3,y2,bzero,g0x0]
          ·rcases splitGap53 h.q.hp (by decide) (0) with d8x0|d8x0
           ·exfalso;linarith only[vr,h.q.he.2,d8x0]
           ·linarith only[d1x0,d8x0,ie,h.q.hi,d6x1,hk,h.bi,h.so,h.pay.pos,uv,ut,d4x1,y2,y,h.q.he.2,y3,d7x1,bzero,g0x0]
       ·linarith only[h.so,d1x0,h.q.hi,d4x1,h.bi,h.q.he.2,h.pay.pos,uv,ut,hk,y2,rv,y,d3x0,ue,y3,d2x0,bzero,d4x0]
       ·linarith only[h.so,d1x0,h.q.hi,d4x1,h.bi,h.q.he.2,h.pay.pos,uv,ut,hk,y2,rv,y,d3x0,ue,y3,d2x0,bzero,d4x0]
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
    linarith only[hw,h.q.hv.1,ut,av,la,h.q.he.2,h.q.hc,h.b0,h.so,hg,high.eq,h.pay.pos,wax1,wax2,d0x2,d1x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases step53 r (115) with d3x0|d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.q.hv.1,d4x0,h.q.ha,h.so,h.b0,d3x0,hg,wax0]
      ·rcases step53 r (114) with d5x0|d5x0
       ·exfalso;linarith only[high.eq,h.q.hv.1,h.b0,h.q.ha,h.so,h.q.hv.2,d5x0,hg,wax0]
       ·rcases step53 k (69) with d6x0|d6x0
        ·exfalso;linarith only[h.so,d6x0,d5x0,h.b0,h.q.hv.1,h.q.hv.2,wax0]
        ·linarith only[h.pay.pos,d4x0,d6x0,h.q.hv.2,la,g0x0,d5x0,wax0,d2x0,cm,high.eq,ut,h.q.hL,wax1,d0x1,d1x1,bzero,h.q.he.2]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (57) with d6x0|d6x0
        ·exfalso;linarith only[d6x0,d3x0,h.q.he.2]
        ·linarith only[h.so,h.bi,h.q.he.2,g0x0,d6x0,cm,h.q.hi,h.pay.pos,d2x0,bone,h.q.hL,wax1,d0x1,d5x0,d1x1,d4x0,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (57) with d6x0|d6x0
        ·exfalso;linarith only[d6x0,d3x0,h.q.he.2]
        ·linarith only[h.pay.pos,h.q.hi,d2x0,d6x0,g0x0,h.bi,h.q.he.1,d4x0,wax0,high.eq,ut,h.q.hL,wax1,d0x1,d5x0,d1x1,bzero,cm]
       ·linarith only[h.q.hi,h.q.he.2,h.so,wax0,h.q.hc,h.b0,high.eq,hg,h.pay.pos,d2x0,ut,h.q.hL,wax1,d0x1,d4x0,d1x1,bzero,d5x1]
       ·exfalso;linarith only[h.so,h.q.hv.2,high.eq,h.q.he.2,h.q.hv.1,h.b0,d5x2,hg,hw,wax0]
      ·rcases step53 r (116) with d5x0|d5x0
       ·exfalso;linarith only[d4x3,d5x0,wax0,d4x1,hg,high.eq]
       ·linarith only[cm,d5x0,h.q.hi,uv,h.pay.pos,h.q.he.2,g0x0,h.bi,wax0,high.eq,ut,h.q.hL,wax1,d0x1,d4x1,d1x1,bzero,ie]
    ·linarith only[h.q.he.2,high.eq,h.so,d2x2,h.q.hi,h.q.hc,h.pay.pos,hg,uv,d2x1,h.q.hv.1,h.q.hL,wax1,d0x1,h.b0,d1x1,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases step53 r (102) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (50) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,d4x0,hg,h.q.he.2,wax0]
      ·exfalso;linarith only[d3x0,d4x0,high.eq,h.b0,h.q.ha,h.q.hv.1,h.so,hg,ie,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.q.he.2,d3x0,h.q.hi,h.so,d2x0,g0x0,h.bi,d4x0,cm,h.pay.pos,ut,wax1,wax3,d0x3,d1x3,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (51) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,d4x1,d5x0,d4x3,hg,high.eq,wax0]
       ·linarith only[high.eq,h.pay.floor,d5x0,uv,av,g0x0,h.bi,h.q.hi,ie,cm,ut,wax1,wax3,d0x3,d4x1,d1x3,bzero,wax0]
    ·linarith only[h.q.he.2,high.eq,uv,h.so,d2x2,h.q.hc,h.pay.pos,hg,h.q.hi,d2x1,h.q.hv.1,wax1,wax3,d0x3,h.b0,d1x3,bzero,wax0]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (44) with d3x0|d3x0
     ·linarith only[la,h.q.hv.1,h.q.he.2,h.q.hv.2,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d3x0,av,ut,h.q.hL,wax2,d1x2,d2x2,bzero,wax0]
     ·linarith only[hg,high.eq,d3x0,h.q.he.2,av,la,h.q.hc,h.q.hi,h.b0,h.pay.pos,d0x0,ut,h.q.hL,wax2,d1x2,d2x2,bzero,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2⟩:=jetCell
     linarith only[uv,h.so,h.pay.pos,h.q.hi,d0x2,high.eq,h.q.hc,hg,h.q.he.2,d0x1,h.q.hv.1,h.q.hL,wax2,d1x2,h.b0,d2x2,bzero,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x1,cm,high.eq,h.q.he.2,bone,g0x0,h.bi,lm,d1x1,high.w2,d0x0,wax1,wax2,d2x2,uv,d3x2,av,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     rcases step53 p (373) with d3x0|d3x0
     ·linarith only[d0x3,h.q.hv.1,d0x1,h.q.he.2,high.eq,g0x0,h.bi,cm,ie,d0x0,ut,wax1,wax2,d1x2,d3x0,d2x2,bzero,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (106) with d5x0|d5x0
       ·linarith only[d5x0,lm,high.w2,h.q.hv.2,h.q.he.2,g0x0,h.bi,cm,d3x0,high.eq,av,ut,wax1,wax2,d1x2,d2x2,bzero,wax0]
       ·linarith only[d0x3,d4x0,d0x2,d5x0,h.q.ha,high.eq,g0x0,h.bi,cm,h.q.he.2,d0x0,ut,wax1,wax2,d1x2,d2x2,bzero,wax0]
      ·linarith only[d0x3,d4x0,cm,high.eq,high.w2,h.q.hv.2,g0x0,h.bi,h.q.he.2,uv,ut,wax1,wax2,d1x2,d4x1,d2x2,bzero,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,wax1,wax2,d2x2,high.eq,d3x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.bi,h.q.he.2,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.he.2,h.q.hv.1,d0x1,high.eq,g0x0,h.bi,cm,lm,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,high.eq,h.q.he.2,bone,g0x0,h.bi,lm,d1x1,high.w2,d0x0,h.q.hL,y7,d2x1,uv,d3x1,av,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,d0x1,h.q.he.2,d0x2,g0x0,h.bi,cm,h.q.hv.1,d0x0,ut,h.q.hL,y7,d1x1,high.w2,d2x1,bzero,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,h.q.hL,y7,d2x1,high.eq,d3x1,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,h.bi,d0x1,cm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.2,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,d0x0,h.q.he.2,high.eq,g0x0,h.bi,bone,d1x1,high.w2,lm,h.q.hL,wax1,d2x1,uv,d3x1,av,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,high.w2,d0x1,h.q.he.2,d0x2,g0x0,h.bi,cm,h.q.hv.1,av,ut,h.q.hL,wax1,d1x1,d2x1,bzero,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,h.q.he.2,cm,h.q.ha,g0x0,h.bi,lm,d0x1,d1x0,d0x0,ut,h.q.hL,wax1,d2x1,high.eq,d3x1,bzero,ge8]
      ·exfalso;linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,lm,h.q.he.2,high.eq,d0x1,g0x0,h.bi,h.q.hv.1,cm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.2,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,la,g0x1,ut,d0x0,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,h.q.hv.1,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,la,h.b0,h.pay.pos,g0x0,h.q.he.2,h.q.hv.1,ut,d0x1,y,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hv.2,d1x0,h.q.hv.1,lm,high.w2,h.bi,h.q.he.2,g0x0,bone,av,h.q.hL,y,y2,y3,high.eq,d0x0]
    ·linarith only[d1x3,d1x2,g0x1,h.q.he.2,high.eq,d1x1,h.bi,g0x0,h.q.hv.1,d1x0,ut,h.q.hL,y,y2,high.w2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,high.w2,h.q.hv.2,h.bi,h.q.he.2,d1x0,lm,ut,h.q.hL,y,y2,high.eq,y3,bzero,d0x0]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,d1x1,g0x0,h.bi,g0x1,ie,h.q.he.2,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.he.2,d1x1,ie,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,la,d0x0,ut,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,h.q.hv.1,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,la,high.eq,lm,h.b0,h.q.he.2,g0x0,h.so,ut,d0x1,y,y2,y3,bzero,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hv.1,lm,h.q.he.2,ut,h.pay.floor,h.bi,av,cm,high.w2,high.eq,h.q.hv.2,h.q.hL,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,g0x1,lm,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,ut,h.q.hL,y,y2,y3,bzero,g0x0]
