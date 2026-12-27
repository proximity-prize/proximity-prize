import ProximityPrize.SubmissionBinaryLower.WidePrice73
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
theorem G128Jet73psidx165a0n0P1:JRules72 .d .psi 128 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x3,d0x3,d1x3]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x3,d0x3,d1x4]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x3,d0x4,d1x3]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x3,d0x4,d1x4]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[hz.hw,h.q.he.1,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d1x0,h.limit,ez,ezr,h.q.he.2,h.q.hc,h.bi,d2x1,h.pay.pole.1,un,h.q.hL,z0x1,d3x1,h.q.hi,d4x1,z0x0]
       ·linarith only[h.limit,ez,ezr,h.q.he.2,h.q.hc,h.bi,d2x1,h.pay.pole.1,un,d1x0,h.q.hL,z0x1,d3x1,h.q.hi,d4x2,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[h.limit,ez,ezr,h.q.he.2,h.q.hc,h.bi,d2x1,h.pay.pole.1,un,d1x0,h.q.hL,z0x1,d3x2,h.q.hi,d4x1,z0x0]
       ·linarith only[h.limit,ez,ezr,h.q.he.2,h.q.hc,h.bi,d2x1,h.pay.pole.1,un,d1x0,h.q.hL,z0x1,d3x2,h.q.hi,d4x2,z0x0]
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,hz.hw,h.q.hi,d0x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,z0x0]
       ·linarith only[erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,hz.hw,h.q.hi,d0x0,ut,d2x3,h.q.hL,z0x1,d3x1,h.limit,d4x2,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,hz.hw,h.q.hi,d0x0,ut,d2x3,h.q.hL,z0x1,d3x2,h.limit,d4x1,z0x0]
       ·linarith only[erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,hz.hw,h.q.hi,d0x0,ut,d2x3,h.q.hL,z0x1,d3x2,h.limit,d4x2,z0x0]
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d0x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[h.q.hr,h.limit,d0x0,h.q.he.1,h.q.hc,h.bi,h.q.hi,d6x0,erz,h.q.hv.1,ut,h.q.hL,z0x1,d3x1,d4x1,z0x0]
         ·linarith only[h.limit,d6x1,h.q.hr,erz,h.q.hc,h.bi,d0x0,re,h.q.hi,h.q.hv.1,ut,h.q.hL,z0x1,d3x1,d4x1,z0x0]
         ·linarith only[d2x3,d6x0,h.q.ha,h.q.hi,h.q.hc,h.bi,d0x0,erz,h.q.hv.1,ut,h.q.hL,z0x1,d3x1,h.q.hr,d4x1,z0x0]
         ·linarith only[d6x0,erz,d0x0,re,h.q.hi,h.q.hc,h.bi,h.limit,h.q.hv.1,ut,h.q.hL,z0x1,d3x1,h.q.hr,d4x1,z0x0]
         ·linarith only[d6x0,erz,h.q.hi,h.limit,h.q.he.1,h.q.hc,h.bi,d0x0,h.q.hv.1,ut,h.q.hL,z0x1,d3x1,h.q.hr,d4x1,z0x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d0x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[h.q.hr,erz,h.q.hv.1,h.q.hi,h.q.hc,h.bi,d5x0,d6x0,d0x0,ut,h.q.hL,z0x1,d3x1,h.q.he.1,d4x1,z0x0]
         ·linarith only[h.q.hi,d6x1,d5x0,d0x0,h.q.hv.1,h.q.hc,h.bi,re,h.q.hr,ut,h.q.hL,z0x1,d3x1,erz,d4x1,z0x0]
         ·linarith only[d2x3,d6x0,h.q.hr,h.q.hi,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,ezr,ut,h.q.hL,z0x1,d3x1,erz,d4x1,z0x0]
         ·linarith only[d6x0,h.q.hi,ezr,h.q.hv.1,h.q.hc,h.bi,d5x0,h.q.he.1,h.q.hr,ut,h.q.hL,z0x1,d3x1,erz,d4x1,z0x0]
         ·linarith only[d6x0,d5x0,h.q.hi,h.q.hv.1,h.q.hr,h.q.hc,h.bi,d0x0,d2x2,ut,h.q.hL,z0x1,d3x1,erz,d4x1,z0x0]
       ·linarith only[ezr,h.q.hv.1,erz,h.q.hc,h.bi,h.q.hi,h.q.he.2,h.pay.pole.1,un,d2x3,h.q.hL,z0x1,d3x1,h.limit,d4x2,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[ezr,h.q.hv.1,erz,h.q.hc,h.bi,h.q.hi,h.q.he.2,h.pay.pole.1,un,d2x3,h.q.hL,z0x1,d3x2,h.limit,d4x1,z0x0]
       ·linarith only[ezr,h.q.hv.1,erz,h.q.hc,h.bi,h.q.hi,h.q.he.2,h.pay.pole.1,un,d2x3,h.q.hL,z0x1,d3x2,h.limit,d4x2,z0x0]
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x3,d0x0,h.q.hi,re,erz,h.q.hc,h.bi,d2x2,h.q.hv.1,ut,h.q.hL,z0x1,d3x1,d4x1,z0x0]
       ·linarith only[d0x0,h.q.hi,re,erz,h.q.hc,h.bi,d2x2,h.q.hv.1,ut,d2x3,h.q.hL,z0x1,d3x1,d4x2,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d0x0,h.q.hi,re,erz,h.q.hc,h.bi,d2x2,h.q.hv.1,ut,d2x3,h.q.hL,z0x1,d3x2,d4x1,z0x0]
       ·linarith only[d0x0,h.q.hi,re,erz,h.q.hc,h.bi,d2x2,h.q.hv.1,ut,d2x3,h.q.hL,z0x1,d3x2,d4x2,z0x0]
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d4x0,d2x1]
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·linarith only[h.limit,h.q.hi,h.q.hr,h.q.hv.1,h.q.hc,h.bi,d4x0,erz,d0x0,ut,h.q.hL,z0x1,d3x1,h.q.he.1,d5x1,z0x0]
        ·linarith only[h.q.hi,h.q.hr,h.q.hv.1,h.q.hc,h.bi,d4x0,erz,d0x0,ut,h.limit,h.q.hL,z0x1,d3x1,h.q.he.1,d5x2,z0x0]
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·linarith only[h.limit,d4x1,erz,h.q.hi,h.q.he.1,h.q.hc,h.bi,ut,ezr,h.q.hr,h.q.hv.1,h.q.hL,z0x1,d3x1,d5x1,z0x0]
        ·linarith only[d4x1,erz,h.q.hi,h.q.he.1,h.q.hc,h.bi,ut,ezr,h.q.hr,h.q.hv.1,h.limit,h.q.hL,z0x1,d3x1,d5x2,z0x0]
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·linarith only[d2x3,d4x0,h.q.hv.1,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.q.hi,d0x0,ut,h.q.hL,z0x1,d3x1,d5x1,z0x0]
        ·linarith only[d4x0,h.q.hv.1,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.q.hi,d0x0,ut,d2x3,h.q.hL,z0x1,d3x1,d5x2,z0x0]
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·linarith only[d4x0,re,h.q.hi,h.q.hr,h.q.hc,h.bi,erz,h.limit,d0x0,ut,h.q.hL,z0x1,d3x1,h.q.hv.1,d5x1,z0x0]
        ·linarith only[re,h.q.hi,h.q.hr,h.q.hc,h.bi,erz,h.limit,d0x0,ut,d4x0,h.q.hL,z0x1,d3x1,h.q.hv.1,d5x2,z0x0]
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·linarith only[d4x0,hz.hw,h.q.hi,h.q.hr,h.q.hc,h.bi,erz,h.limit,d0x0,ut,h.q.hL,z0x1,d3x1,h.q.hv.1,d5x1,z0x0]
        ·linarith only[hz.hw,h.q.hi,h.q.hr,h.q.hc,h.bi,erz,h.limit,d0x0,ut,d4x0,h.q.hL,z0x1,d3x1,h.q.hv.1,d5x2,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d1x0,ez,h.q.hi,h.q.hc,h.bi,ezr,h.q.he.2,h.pay.pole.1,un,d2x3,h.q.hL,z0x1,d3x2,h.limit,d4x1,z0x0]
       ·linarith only[d1x0,ez,h.q.hi,h.q.hc,h.bi,ezr,h.q.he.2,h.pay.pole.1,un,d2x3,h.q.hL,z0x1,d3x2,h.limit,d4x2,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2⟩
         ·linarith only[h.limit,h.q.hv.1,h.q.hr,h.q.hi,h.q.hc,h.bi,d5x0,h.q.he.1,d0x0,ut,h.q.hL,z0x1,d4x1,erz,d6x1,z0x0]
         ·linarith only[h.q.hv.1,h.q.hr,h.q.hi,h.q.hc,h.bi,d5x0,h.q.he.1,d0x0,ut,h.limit,h.q.hL,z0x1,d4x1,erz,d6x2,z0x0]
        ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2⟩
         ·linarith only[h.limit,d5x1,ut,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.q.hi,h.q.hr,h.q.hv.1,h.q.hL,z0x1,d4x1,d6x1,z0x0]
         ·linarith only[d5x1,ut,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.q.hi,h.q.hr,h.q.hv.1,h.limit,h.q.hL,z0x1,d4x1,d6x2,z0x0]
        ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2⟩
         ·linarith only[d2x3,d5x0,h.q.hv.1,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.q.hi,d0x0,ut,h.q.hL,z0x1,d4x1,d6x1,z0x0]
         ·linarith only[d5x0,h.q.hv.1,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.q.hi,d0x0,ut,d2x3,h.q.hL,z0x1,d4x1,d6x2,z0x0]
        ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2⟩
         ·linarith only[d5x0,h.q.hi,h.q.hv.1,re,h.q.hr,h.q.hc,h.bi,erz,h.limit,d0x0,ut,h.q.hL,z0x1,d4x1,d6x1,z0x0]
         ·linarith only[h.q.hi,h.q.hv.1,re,h.q.hr,h.q.hc,h.bi,erz,h.limit,d0x0,ut,d5x0,h.q.hL,z0x1,d4x1,d6x2,z0x0]
        ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2⟩
         ·linarith only[d5x0,h.q.hi,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,d0x0,ut,h.q.hL,z0x1,d4x1,h.q.hv.1,d6x1,z0x0]
         ·linarith only[h.q.hi,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,d0x0,ut,d5x0,h.q.hL,z0x1,d4x1,h.q.hv.1,d6x2,z0x0]
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·linarith only[erz,h.q.hi,d3x0,h.q.hc,h.bi,re,h.q.he.2,d0x0,ut,d2x3,h.q.hL,z0x1,d4x2,h.limit,d5x1,z0x0]
        ·linarith only[erz,h.q.hi,d3x0,h.q.hc,h.bi,re,h.q.he.2,d0x0,ut,d2x3,h.q.hL,z0x1,d4x2,h.limit,d5x2,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have mixZ:=pickZero73_1 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·linarith only[d2x3,erz,ez,h.q.hi,h.q.hc,h.bi,vr,av,d0x0,ut,h.q.hL,z0x1,d4x1,d3x1,d5x1,z0x0]
        ·linarith only[erz,ez,h.q.hi,h.q.hc,h.bi,vr,av,d0x0,ut,d2x3,h.q.hL,z0x1,d4x1,d3x1,d5x2,z0x0]
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·linarith only[erz,ez,h.q.hi,h.q.hc,h.bi,vr,av,d0x0,ut,d2x3,h.q.hL,z0x1,d4x2,d3x1,d5x1,z0x0]
        ·linarith only[erz,ez,h.q.hi,h.q.hc,h.bi,vr,av,d0x0,ut,d2x3,h.q.hL,z0x1,d4x2,d3x1,d5x2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.pay.floor,hz.hw,h.q.hr,ur,h.oddLimit,h.q.hc,h.bi,erz,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,yn,d3x1,z0x0]
      ·linarith only[hz.hw,h.q.hr,ur,h.oddLimit,h.q.hc,h.bi,erz,d1x1,h.q.hv.1,av,h.pay.floor,h.q.hL,z0x1,d2x1,yn,d3x2,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[hz.hw,h.q.hr,ur,h.oddLimit,h.q.hc,h.bi,erz,d1x1,h.q.hv.1,av,h.pay.floor,h.q.hL,z0x1,d2x2,yn,d3x1,z0x0]
      ·linarith only[hz.hw,h.q.hr,ur,h.oddLimit,h.q.hc,h.bi,erz,d1x1,h.q.hv.1,av,h.pay.floor,h.q.hL,z0x1,d2x2,yn,d3x2,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.pay.floor,hz.hw,h.q.hr,ur,h.oddLimit,h.q.hc,h.bi,erz,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,yn,d3x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,hz.hw,ur,av,h.q.hc,h.bi,d2x1,erz,ezr,h.q.hr,h.q.hL,z0x1,d3x1,h.q.hv.1,d4x1,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.limit,ez,ezr,h.q.he.2,h.q.hc,h.bi,d1x1,h.pay.pole.1,un,h.q.hL,z0x1,d2x1,h.q.hi,d3x1,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,hz.hw,h.q.hi,d1x0,ut,h.q.hL,z0x1,d2x1,h.limit,d3x1,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.q.hL,z0x1,d2x1,h.limit,d3x1,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d1x0,h.q.hi,re,erz,h.q.hc,h.bi,d1x2,h.q.hv.1,ut,h.q.hL,z0x1,d2x1,d3x1,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,h.q.he.2,h.pay.pole.1,un,h.q.hL,z0x1,d2x1,h.limit,d3x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,erz,h.q.hi,d2x0,h.q.hc,h.bi,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,erz,ez,h.q.hi,h.q.hc,h.bi,vr,av,d1x0,ut,h.q.hL,z0x1,d3x1,d2x1,d4x1,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.pay.floor,hz.hw,h.q.hr,ur,h.oddLimit,h.q.hc,h.bi,erz,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,yn,d3x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,hz.hw,ezr,ur,h.q.hv.1,h.q.hc,h.bi,d2x1,erz,h.q.hr,av,h.q.hL,z0x1,d3x1,d4x1,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.limit,ez,ezr,h.q.he.2,h.q.hc,h.bi,d1x1,h.pay.pole.1,un,h.q.hL,z0x1,d2x1,h.q.hi,d3x1,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,hz.hw,h.q.hi,d1x0,ut,h.q.hL,z0x1,d2x1,h.limit,d3x1,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.q.hL,z0x1,d2x1,h.limit,d3x1,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d1x0,h.q.hi,re,erz,h.q.hc,h.bi,d1x2,h.q.hv.1,ut,h.q.hL,z0x1,d2x1,d3x1,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,h.q.he.2,h.pay.pole.1,un,h.q.hL,z0x1,d2x1,h.limit,d3x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,erz,h.q.hi,d2x0,h.q.hc,h.bi,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,erz,ez,h.q.hi,h.q.hc,h.bi,vr,av,d1x0,ut,h.q.hL,z0x1,d3x1,d2x1,d4x1,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,kz,d1x2,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,kz,d1x2,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,kz,d1x2,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,kz,d1x2,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases cashZ with d2x0|d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exfalso;linarith only[kwz,d3x0,h.q.hv.1,ez,d0x0]
      ·rcases splitMultiple53 hb0 (by decide) (-3) with d4x0|d4x0
       ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1,d5x2⟩|⟨d5x0,d5x1,d5x2⟩|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d5x0,d4x0]
        ·exfalso;linarith only[d5x0,d4x0]
        ·linarith only[h.q.hK,h.q.he.2,kwz,ut,h.q.hc,h.bi,uk,h.pay.pos,d1x0,h.q.hi,h.q.hL,z0x1,d0x1,d5x1,d4x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases h.zeros60 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
          ·exfalso;linarith only[d6x0,d5x0,d7x0]
          ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1⟩
           ·exfalso;linarith only[d8x0,d0x0]
           ·exfalso;linarith only[d8x0,d0x0]
           ·linarith only[d7x0,d5x0,d3x0,d1x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,h.q.hL,z0x1,d0x1,h.q.he.2,d8x1,d4x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1⟩
           ·exfalso;linarith only[d8x0,d0x0]
           ·exfalso;linarith only[d8x0,d0x0]
           ·linarith only[d5x0,ay,d3x0,d1x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,d6x1,ut,h.q.hL,z0x1,d0x1,d7x0,d8x1,d4x0]
          ·rcases step53 k (0) with d8x0|d8x0
           ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
            try simp only[JSpec72,dSpec] at jetCostZ
            rcases jetCostZ with ⟨d9x0,d9x1,d9x2⟩|⟨d9x0,d9x1,d9x2⟩|⟨d9x0,d9x1⟩
            ·exfalso;linarith only[d9x0,d0x0]
            ·exfalso;linarith only[d9x0,d0x0]
            ·linarith only[h.so,d8x0,h.q.hc,h.b0,d3x0,ez,h.pay.pos,d5x0,ut,h.q.hv.1,h.q.hL,z0x1,d0x1,d9x1,d4x0]
           ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
            try simp only[JSpec72,dSpec] at jetCostZ
            rcases jetCostZ with ⟨d9x0,d9x1,d9x2⟩|⟨d9x0,d9x1,d9x2⟩|⟨d9x0,d9x1⟩
            ·exfalso;linarith only[d9x0,d0x0]
            ·exfalso;linarith only[d9x0,d0x0]
            ·linarith only[d1x0,ez,d3x0,h.q.hc,h.bi,d8x0,h.pay.pos,d5x0,ut,h.q.hi,h.q.hL,z0x1,d0x1,d9x1]
         ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1⟩
          ·exfalso;linarith only[d7x0,d0x0]
          ·exfalso;linarith only[d7x0,d0x0]
          ·linarith only[ez,h.q.hi,h.so,d6x1,h.q.hc,h.b0,d6x2,h.pay.floor,d5x0,ut,h.q.he.2,h.q.hL,z0x1,d0x1,d7x1,d0x0]
         ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1⟩
          ·exfalso;linarith only[d7x0,d0x0]
          ·exfalso;linarith only[d7x0,d0x0]
          ·linarith only[d6x3,ez,h.so,d6x1,h.q.hc,h.b0,d6x2,d5x0,ut,h.q.hi,h.q.hL,z0x1,d0x1,h.q.he.2,d7x1,d0x0]
         ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1⟩
          ·exfalso;linarith only[d7x0,d0x0]
          ·exfalso;linarith only[d7x0,d0x0]
          ·linarith only[ez,h.q.hi,h.so,d6x1,h.q.hc,h.b0,d6x2,h.pay.floor,d5x0,ut,h.q.he.2,h.q.hL,z0x1,d0x1,d7x1,d0x0]
         ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1⟩
          ·exfalso;linarith only[d7x0,d0x0]
          ·exfalso;linarith only[d7x0,d0x0]
          ·linarith only[h.q.hi,d1x0,h.so,d6x1,h.q.hc,h.b0,d6x3,d6x2,d5x0,ut,h.q.hL,z0x1,d0x1,h.q.he.2,d7x1,d0x0]
         ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1⟩
          ·exfalso;linarith only[d7x0,d0x0]
          ·exfalso;linarith only[d7x0,d0x0]
          ·linarith only[h.q.he.2,ez,h.so,d6x1,h.q.hc,h.b0,d6x3,d6x2,d5x0,ut,h.q.hL,z0x1,d0x1,h.q.hi,d7x1,d0x0]
        ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
         ·exfalso;linarith only[d5x1,d6x0]
         ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
          ·exfalso;linarith only[d5x1,d7x0]
          ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1⟩
           ·exfalso;linarith only[d8x0,d0x0]
           ·exfalso;linarith only[d8x0,d0x0]
           ·linarith only[h.q.he.2,d7x1,d3x0,h.q.hi,h.q.hc,h.bi,d5x4,h.pay.pos,av,d1x0,um,h.q.hL,z0x1,d0x1,d8x1,d0x0]
     ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d3x0,d2x0]
      ·linarith only[h.q.hK,h.q.he.2,kwz,ut,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,d1x0,h.q.hL,z0x1,d0x1,d3x1,d2x0]
     ·linarith only[h.q.hK,h.q.he.2,kwz,ut,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,d1x0,h.q.hL,z0x1,d0x1,d0x0,d2x1]
     ·exfalso;linarith only[d2x0,d0x0]
     ·exfalso;linarith only[d2x0,d0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[ut,ez,kwz,h.q.hi,h.q.hc,h.bi,kz,h.pay.pos,uv,h.q.hL,z0x1,d0x1,d1x0,d2x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,d0x0,ie,h.q.he.2,h.q.hc,h.bi,uk,h.pay.pos,ut,h.q.hL,z0x1,d1x1,h.q.hK,jetCost,hg]
    ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,d0x0,h.pay.pos,uv,ut,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.q.hv.1,ut,h.q.hL,z0x1,d1x1,jetCost,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,z0x1,d1x2,jetCost,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,ut,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,z0x1,d1x2,jetCost,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,ut,d1x1,z0x2,d2x2,h.q.he.1,jetCost,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,ut,h.q.hL,z0x2,d2x1,h.q.he.1,jetCost,d1x0]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,av,h.q.hv.1,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,h.pay.pole.1,un,d1x1,z0x2,d2x2,jetCost,d1x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.floor,d0x0,av,ie,h.q.hi,hw,h.bi,her,cm,h.q.he.2,h.pay.pole.1,un,h.q.hL,z0x2,d2x1,jetCost,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,h.bi,d0x0,hg,h.q.hv.2,uv,ut,h.q.hL,z0x2,d1x1,jetCost,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[h.pay.floor,d0x0,av,ie,her,h.q.he.2,h.bi,hw,cm,h.q.hi,h.pay.pole.1,un,h.q.hL,z0x2,d1x1,jetCost,z0x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,h.bi,d0x0,hg,h.q.hv.2,uv,ut,h.q.hL,z0x1,d1x1,jetCost,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[z0x0,h.pay.floor,ie,h.pay.pole.1,hw,her,h.q.he.2,h.bi,av,cm,d0x0,h.q.hi,un,h.q.hL,z0x1,d1x1,jetCost]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     obtain ⟨d4x0,d4x1⟩:=jetCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,ut,wax0,wax1,d3x1,lmu,hg,d4x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,wax0,wax1,d4x1,lmu,h.q.he.1,hg,d5x1]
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
     linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,ut,wax3,wax0,d4x3,d3x3,d2x0,hg,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,wax3,wax0,d5x3,d4x3,d3x0,h.q.he.1,hg,wax1]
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
     linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,ut,d4x3,d0x0,d3x3,lmu,hg,wax3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,d5x3,d0x0,d4x3,lmu,h.q.he.1,hg,wax3]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exfalso;linarith only[d1x1,d5x0,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     linarith only[hk,h.q.he.1,h.so,ie,d0x0,g0x0,h.b0,h.pay.pole.1,h.q.hi,h.pay.pos,av,ut,h.q.hr,d4x2,d3x2,lmu,cm,wax2]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     linarith only[h.so,hk,h.q.hi,g0x0,h.b0,h.q.he.1,h.q.hs,h.pay.pos,ur,ut,d4x2,d3x2,wax0,rv,cm,wax2]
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
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,h.q.hv.1,cm,h.pay.pos,av,ut,y2,y,hL,lmu3,d2x0,y3,d1x0,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.he.1,d0x0,h.so,h.b0,h.pay.pole.1,h.q.hv.1,h.q.hi,h.q.ha,y,h.pay.pos,lmu3,lmu,y2,av,y3,d1x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,h.q.he.1,d0x0,h.so,h.b0,h.pay.pole.1,un,h.q.hi,ie,y2,h.pay.pos,lmu3,h.q.hr,y,av,y3,d2x0,g0x0]
     ·linarith only[cm,hk,d1x0,h.q.he.1,d0x0,h.so,h.b0,h.pay.pole.1,ut,h.q.hi,ie,y2,h.pay.pos,h.q.hr,y,d2x0,av,y3,lmu3,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.he.1,d2x0,h.so,h.b0,h.q.hi,h.q.hv.1,h.pay.pole.1,h.q.ha,h.pay.pos,lmu2,y,y2,d3x0,av,y3,lmu3,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.he.1,d2x0,h.so,h.b0,h.pay.pole.1,h.q.hv.1,h.q.hi,h.q.ha,y,h.pay.pos,lmu2,lmu3,y2,av,y3,d3x0,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.he.1,d3x0,h.so,h.b0,h.pay.pole.1,un,h.q.hi,ie,y2,h.pay.pos,lmu,d1x0,y,av,y3,d2x0,g0x0]
      ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,ut,y2,d1x0,y,lmu3,d3x0,h.q.he.1,y3,d2x0,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[d1x0,h.q.he.1,lmu2,h.q.ha,d2x0,h.q.hi,h.b0,h.q.hv.1,cm,h.pay.pos,av,ut,h.so,y,y2,d3x0,y3,hk,g0x0]
      ·linarith only[cm,d1x0,d3x0,h.q.he.1,d2x0,h.so,h.b0,h.pay.pole.1,lmu2,h.q.hi,h.q.ha,h.q.hv.1,h.pay.pos,y,y2,av,y3,hk,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,h.q.hr,d2x0,h.q.he.1,d3x0,h.so,h.b0,h.pay.pole.1,lmu,h.q.hi,ie,un,h.pay.pos,y,y2,av,y3,hk,g0x0]
      ·linarith only[h.so,d1x0,h.q.hi,h.q.hv.1,h.b0,h.q.he.1,cm,h.pay.pos,ut,hk,y2,rv,y,d3x0,ur,y3,d2x0,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    linarith only[hw,h.q.hv.1,ut,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,d0x2,d1x2,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=jetCell
    obtain ⟨d1x0,d1x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with d2x0|d2x0
    ·rcases step53 k (69) with d3x0|d3x0
     ·exfalso;linarith only[d3x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
     ·rcases step53 i (0) with d4x0|d4x0
      ·exfalso;linarith only[d4x0,high.eq,la,h.q.hv.1,h.q.ha,h.b0,h.q.he.2,hg,d2x0,wax0]
      ·linarith only[ie,high.eq,la,h.q.ha,d4x0,h.q.hc,d3x0,h.q.hv.2,hg,h.pay.pos,av,ut,h.q.hL,wax1,d1x1,wax0,d0x1]
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[d4x0,d3x0,d5x0]
       ·rcases step53 k (70) with d6x0|d6x0
        ·linarith only[d3x0,d5x0,d6x0,d2x0,g0x0,cm,h.so,h.q.hv.1,h.pay.pos,h.b0,h.q.hL,wax1,d1x1,ie,wax0,d0x1]
        ·linarith only[d6x0,d2x0,h.so,h.b0,h.q.hi,d3x0,g0x0,d5x0,h.pay.pos,cm,h.q.hL,wax1,d1x1,ie,wax0,d0x1]
      ·linarith only[d2x0,high.eq,h.q.hi,d4x0,g0x0,h.bi,wax0,h.pay.pos,ie,h.q.he.1,ut,h.q.hL,wax1,d1x1,d3x0,cm,d0x1]
      ·linarith only[wax0,d4x1,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,h.q.hi,ut,h.q.hL,wax1,d1x1,h.q.he.1,d3x0,d0x1]
      ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d4x2,hg,h.q.hv.1,wax0]
     ·linarith only[hg,h.so,high.eq,d3x2,uv,h.q.hc,h.b0,wax0,h.q.he.1,h.q.hi,d3x1,h.q.hv.1,h.q.hL,wax1,d1x1,h.pay.pos,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,d0x3,av,h.pay.pole.1,un,wax1,wax3,d1x3,hg,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases step53 r (89) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.so,d2x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (83) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exfalso;linarith only[d6x0,h.b0,ie,d2x0,h.q.hv.1,d5x0,h.so,wax0]
        ·linarith only[d6x0,h.pay.pos,h.q.hv.1,d5x0,g0x0,h.b0,cm,d2x0,h.so,d3x0,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
       ·linarith only[h.q.he.1,h.q.hi,d2x0,d3x0,g0x0,h.bi,d4x0,cm,h.pay.pos,d5x0,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
      ·linarith only[ie,high.eq,h.q.hi,h.so,d4x1,h.pay.pos,h.q.hc,d4x0,h.b0,hg,d3x0,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
     ·linarith only[h.q.hi,high.eq,h.so,d3x2,uv,h.q.hc,h.q.he.1,hg,h.b0,d3x1,h.q.hv.1,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.ha,h.q.he.2,high.w2,lm,h.q.hc,h.bi,h.pay.floor,d1x1,h.q.hv.2,d4x0,av,wax1,wax2,d2x2,d3x2,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases splitGap53 h.modT (by decide) (42) with d7x0|d7x0
         ·rcases step53 k (106) with d8x0|d8x0
          ·linarith only[h.q.hv.1,cm,high.eq,d8x0,ie,d4x0,g0x0,h.bi,lm,d1x1,d7x0,d6x0,wax1,wax2,d2x2,d3x2,wax0]
          ·linarith only[d7x0,h.q.hi,h.q.he.1,wax0,cm,high.eq,g0x0,h.bi,d5x0,d1x1,d8x0,d6x0,wax1,wax2,d2x2,d4x0,d3x2]
         ·rcases step53 k (106) with d8x0|d8x0
          ·linarith only[h.q.hv.1,d4x0,d8x0,cm,lm,g0x0,h.bi,ie,d1x1,d6x0,h.pay.floor,wax1,wax2,d2x2,high.eq,d3x2,wax0]
          ·rcases step53 T (174) with d9x0|d9x0
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·linarith only[d8x0,d10x0,cm,h.q.he.1,d4x0,d5x0,g0x0,h.bi,high.eq,d1x1,d6x0,wax1,wax2,d2x2,h.q.hi,d3x2,wax0]
            ·exfalso;linarith only[d9x0,d10x0,un]
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·exfalso;linarith only[d6x0,d10x0,d9x0]
            ·linarith only[d8x0,d6x0,cm,d4x0,h.q.he.1,h.q.hi,g0x0,h.bi,d5x0,h.pay.floor,d10x0,wax1,wax2,d2x2,high.eq,d3x2,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·rcases step53 T (180) with d8x0|d8x0
          ·rcases splitGap53 h.modT (by decide) (44) with d9x0|d9x0
           ·linarith only[high.eq,cm,d6x2,ie,d7x0,g0x0,h.bi,d9x0,d1x1,lm,um,wax1,wax2,d2x2,d5x0,d3x2,wax0]
           ·exfalso;linarith only[d9x0,d6x0,d8x0]
          ·rcases step53 r (86) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,lm,d6x2,hg,d4x0,d9x0]
           ·linarith only[d9x0,high.eq,cm,d7x0,d8x0,lm,g0x0,h.bi,d1x1,d5x0,h.pay.floor,wax1,wax2,d2x2,uv,d3x2,wax0]
         ·linarith only[h.pay.floor,cm,high.eq,high.w5,h.q.hi,g0x0,h.bi,ie,d1x1,h.q.he.1,um,wax1,wax2,d2x2,d7x0,d3x2,wax0]
       ·exfalso;linarith only[d5x4,d0x0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exfalso;linarith only[d0x3,h.q.hv.1,h.q.hv.2,d0x1,d3x0,high.eq,g0x0,h.q.he.2,d2x0,wax0]
      ·obtain ⟨d4x0,d4x1,d4x2,_⟩:=jetCell
       linarith only[av,d0x2,d2x0,h.q.ha,high.eq,h.q.hc,h.bi,hg,d3x0,h.q.hv.2,h.pay.pole.1,h.q.hv.1,wax1,wax2,d1x2,d4x2,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (399) with d4x0|d4x0
       ·obtain ⟨d5x0,d5x1,d5x2,_⟩:=jetCell
        linarith only[d0x3,high.eq,d3x0,d4x0,ie,g0x0,h.bi,d0x1,cm,d0x0,ut,wax1,wax2,d1x2,d2x0,d5x2,wax0]
       ·obtain ⟨d5x0,d5x1,d5x2,_⟩:=jetCell
        linarith only[high.eq,h.q.he.1,d3x0,d2x0,g0x0,h.bi,cm,d4x0,h.q.hi,d0x0,ut,wax1,wax2,d1x2,d0x1,d5x2,wax0]
      ·obtain ⟨d4x0,d4x1,d4x2,_⟩:=jetCell
       linarith only[d0x3,high.eq,high.w2,d3x0,h.q.hi,g0x0,h.bi,ie,cm,uv,ut,wax1,wax2,d1x2,d3x1,d4x2,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·exfalso;linarith only[hg,lm,d1x0,h.q.he.2,d0x1,h.q.ha,d3x0]
      ·obtain ⟨d4x0,d4x1,d4x2,_⟩:=jetCell
       linarith only[d0x3,high.eq,d3x0,h.q.hi,g0x0,h.bi,cm,d0x1,d1x0,d0x0,ut,wax1,wax2,d2x2,lm,d4x2,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.bi,h.q.he.1,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.he.1,h.q.hv.1,d0x1,high.eq,g0x0,h.bi,cm,lm,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[h.pay.floor,cm,high.eq,ie,h.q.hi,g0x0,h.bi,lm,d1x1,high.w2,h.q.he.1,av,h.q.hL,y7,d2x1,d3x1,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,h.q.hi,h.q.hv.1,lm,h.q.he.1,g0x0,h.bi,cm,d0x0,ut,h.q.hL,y7,d1x1,high.w2,d2x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.hi,d0x1,d1x0,d0x0,ut,h.q.hL,y7,d2x1,high.eq,d3x1,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,h.bi,d0x1,cm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[h.pay.floor,cm,h.q.he.1,ie,high.eq,g0x0,h.bi,h.q.hi,d1x1,high.w2,lm,av,h.q.hL,wax1,d2x1,d3x1,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,h.q.hv.1,lm,h.q.he.1,g0x0,h.bi,cm,h.q.hi,high.w2,d0x0,ut,h.q.hL,wax1,d1x1,d2x1,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,h.q.hi,cm,h.q.ha,g0x0,h.bi,lm,d0x1,d1x0,d0x0,ut,h.q.hL,wax1,d2x1,high.eq,d3x1,ge8]
      ·exfalso;linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.bi,h.q.hv.1,cm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,la,g0x1,h.q.hi,d0x0,h.b0,h.q.he.1,h.so,h.pay.pos,h.q.hv.1,ut,h.q.hL,y,y2,y3,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,h.pay.pole.1,un,d0x1,y,y2,y3,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.pay.floor,g0x1,high.w2,ie,high.eq,g0x0,h.bi,lm,d2x1,h.q.hi,h.q.he.1,av,h.q.hL,y,y2,y3,d0x0]
    ·linarith only[d1x3,h.q.he.1,h.q.hi,g0x1,lm,high.eq,h.q.hv.1,h.bi,g0x0,d1x0,ut,h.q.hL,y,y2,high.w2,y3,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,high.w2,h.q.hi,h.bi,ie,d1x0,uv,ut,h.q.hL,y,y2,high.eq,y3,d0x0]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,d1x1,g0x0,h.bi,g0x1,ie,h.q.he.1,d1x0,ut,h.q.hL,y,y2,y3,d0x0]
    ·linarith only[d1x3,g0x1,h.q.he.1,d1x1,ie,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,h.q.hL,y,y2,y3,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,la,d0x0,h.q.hi,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,h.q.hv.1,ut,h.q.hL,y,y2,y3,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,h.q.ha,h.pay.pole.1,h.so,d0x1,y,y2,y3,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,high.eq,ie,h.pay.floor,h.bi,h.q.he.1,cm,high.w2,av,ut,h.q.hL,y,y2,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,y,y2,y3,g0x0]
