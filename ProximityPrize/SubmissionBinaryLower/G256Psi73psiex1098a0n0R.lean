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
theorem G256Psi73psiex1098a0n0R:JRulesB72 .e .psi 256 ⟨116698754058240,116698754058240,-163014238865408,28474327631156,75488027568844,-103962355200000,-19870122995404,0,3232439136590,114669788238848,1898730650880,-5353716519424,-41753153023874,0,4052732598491,0,1061072330544⟩ 1784313757219 1321672277925:=by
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
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x3,d1x4]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x3]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,d2x0,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,d2x0,h.q.hc,d2x1,uv,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hc,hz.hw,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[h.q.hr,erz,h.q.he.1,h.q.hc,d2x0,d4x0,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
       ·linarith only[h.limit,d4x1,h.q.he.1,erz,h.q.hc,d2x0,ezr,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,h.q.he.1,h.q.hi,h.q.hc,d2x0,erz,ezr,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.he.1,h.q.hc,d2x0,h.limit,ezr,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.limit,h.q.he.1,h.q.hc,d2x0,ezr,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[h.q.hi,d2x0,h.q.he.1,h.q.hv.1,h.q.hc,d3x0,d4x0,h.q.hr,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
       ·linarith only[h.q.hi,d4x1,h.q.he.1,d3x0,h.q.hr,h.q.hc,d2x0,ezr,h.q.hv.1,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,h.q.hi,h.q.hr,h.q.hc,d2x0,h.q.he.1,ezr,h.q.hv.1,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
       ·linarith only[d4x0,d3x0,h.q.he.1,h.q.hr,h.q.hc,d2x0,h.q.hi,ezr,h.q.hv.1,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
       ·linarith only[d4x0,d3x0,h.q.hi,h.q.he.1,d2x2,h.q.hc,d2x0,ezr,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ut,re,erz,h.q.hc,d2x2,ezr,d2x0,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[h.limit,h.q.hv.1,h.q.hr,h.q.hc,d5x0,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·linarith only[d5x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.q.hi,ezr,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.limit,ezr,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,erz,h.q.hc,h.limit,h.q.hr,ezr,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,rb,h.q.he.1,h.q.hi,h.q.hc,d3x0,un,d2x0,ezr,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d2x0,d4x0]
       ·exfalso;linarith only[d4x0,d2x1]
       ·linarith only[d4x0,h.q.he.1,h.q.hc,h.q.hr,h.limit,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
       ·linarith only[d4x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,ezr,h.q.hc,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hr,ezr,h.limit,h.q.hc,erz,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.he.1,h.limit,h.q.hc,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,erz,ez,vr,h.q.hv.2,h.q.hc,h.q.hi,ut,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,z0x1,d0x1,d1x2,d2x0,z0x0]
     ·linarith only[h.limit,ez,ezr,d2x0,h.q.hc,d2x1,uv,h.q.he.1,rb,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[erz,h.q.hv.1,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[ezr,h.q.hv.1,erz,h.q.hc,h.q.hi,h.q.he.2,d2x0,un,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[ut,re,erz,h.q.hc,d2x2,ezr,d2x0,d2x3,h.q.hL,z0x1,d0x1,d1x2,bzero,z0x0]
     ·linarith only[rb,ez,ezr,d2x0,h.q.hc,h.limit,un,h.q.he.1,d2x3,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[erz,ez,ezr,d2x0,h.q.hc,h.limit,un,h.q.he.1,d2x3,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[hz.hw,ez,ezr,h.q.hc,erz,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,d1x1,bzero,z0x0]
    ·linarith only[hz.hw,ez,ezr,h.q.hc,erz,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,d1x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,d2x0,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,d2x0,h.q.hc,d2x1,uv,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hc,hz.hw,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ezr,h.q.hv.1,erz,h.q.hc,h.q.hi,h.q.he.2,d2x0,un,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ut,re,erz,h.q.hc,d2x2,ezr,d2x0,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,d2x0,h.q.hc,h.limit,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,ez,ezr,d2x0,h.q.hc,h.limit,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·linarith only[rb,hz.hw,ezr,h.q.hc,erz,h.q.hv.2,um,bone,h.q.hL,z0x1,d0x1,ez,d1x1,bzero,z0x0]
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
    ·linarith only[h.q.hi,d1x0,ie,h.q.hK,h.q.hc,h.q.hv.2,h.pay.pos,bone,h.q.hL,z0x1,d0x1,uv,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0,h.q.he.1,h.so,h.q.hv.1,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,bone,un,h.q.hL,z0x1,d0x1,jetCost,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,her,gr,h.b0,cm,h.q.hi,uv,bone,d0x1,z0x2,d0x2,h.q.hc,jetCost,bzero,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.hv.1,d2x0,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,bone,un,d1x0,wax1,d0x1,d1x1,lmu,bzero,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,d1x0,wax1,d0x1,d1x1,lmu,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.hv.1,d2x0,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,bone,un,wax3,d1x0,hg,d0x3,d1x3,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax3,d1x0,hg,d0x3,d1x3,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.hv.1,d1x0,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,bone,un,hg,d2x0,d0x3,d1x3,lmu,bzero,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,hg,d2x0,d0x3,d1x3,lmu,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,re,h.so,ie,d2x0,g0x0,h.b0,h.q.hi,av,h.pay.pos,ue,bone,d1x2,cm,d0x2,rv,lmu,bzero,wax2]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
      ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,g0x0,h.q.hr,h.q.hi,h.pay.pos,d6x0,d1x2,cm,d0x2,wax0,ur,bzero,wax2]
      ·linarith only[hk,h.q.hs,h.q.he.1,d6x0,d5x0,g0x0,h.q.hi,h.pay.pos,bone,un,d1x2,cm,d0x2,wax0,h.q.hr,wax2]
     ·have vr:=hv d5x0
      linarith only[h.so,hk,g0x0,h.b0,h.q.hi,ie,h.pay.pos,uv,d5x4,d1x2,cm,d0x2,wax0,rv,d5x0,bzero,wax2]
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
     ·linarith only[hk,h.q.he.1,h.so,h.q.hv.1,d0x0,av,h.b0,h.q.hi,cm,h.pay.pos,bone,un,y2,hL,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,re,d0x0,h.so,h.b0,bone,ie,h.q.hi,un,y,h.pay.pos,rv,lmu3,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,re,d0x0,h.so,h.b0,bone,ie,h.q.hi,un,y2,h.pay.pos,lmu3,rv,y,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,d1x0,ur,d0x0,h.so,h.b0,uk,ie,h.q.hi,bone,y2,h.pay.pos,rv,y,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d0x0,h.q.he.1,d1x0,h.so,h.b0,h.q.hi,h.q.hv.1,bone,un,h.pay.pos,lmu2,y,y2,d2x0,av,y3,lmu3,bzero,g0x0]
     ·linarith only[cm,hk,re,d1x0,h.so,h.b0,bone,ie,h.q.hi,un,y,h.pay.pos,rv,lmu2,y2,av,y3,d2x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,re,d2x0,h.so,h.b0,bone,ie,h.q.hi,un,y2,h.pay.pos,lmu,rv,y,av,y3,d1x0,bzero,g0x0]
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,y2,d3x0,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,g0x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·linarith only[hk,d3x0,h.q.he.1,d5x0,h.q.hs,h.q.hr,h.q.hi,h.pay.pos,d6x0,d4x1,y2,ur,y,d2x0,y3,d1x0,bzero,g0x0]
         ·linarith only[hk,d3x0,h.q.he.1,d6x0,d5x0,h.q.hs,h.q.hi,h.pay.pos,bone,un,d4x1,y2,h.q.hr,y,d2x0,y3,d1x0,g0x0]
        ·have vr:=hv d5x0
         linarith only[h.so,d3x0,hk,h.b0,h.q.hi,ie,h.pay.pos,uv,d5x4,d4x1,y2,rv,y,d2x0,d5x0,y3,d1x0,bzero,g0x0]
       ·linarith only[h.so,d3x0,h.q.hi,d4x1,h.b0,ie,h.pay.pos,uv,bone,hk,y2,rv,y,d2x0,ur,y3,d1x0,bzero,d4x0]
       ·linarith only[h.so,d3x0,h.q.hi,d4x1,h.b0,ie,h.pay.pos,uv,bone,hk,y2,rv,y,d2x0,ur,y3,d1x0,bzero,d4x0]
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
    linarith only[hw,av,h.q.hv.1,bone,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,d0x2,d1x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (230) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d4x0|d4x0
      ·exfalso;linarith only[d4x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
      ·exfalso;linarith only[d4x0,high.eq,h.so,h.q.ha,d3x0,h.b0,wax0,hg,h.q.hv.1,ie]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d6x0|d6x0
        ·linarith only[d6x0,h.pay.pos,d5x0,d3x0,wax0,g0x0,h.b0,d4x0,h.so,cm,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,h.q.hi]
        ·linarith only[d6x0,h.q.he.1,wax0,h.pay.pos,h.q.hi,g0x0,h.b0,d4x0,d5x0,cm,d2x0,h.q.hL,wax1,d0x1,h.so,d1x1,bzero]
       ·linarith only[h.q.hi,h.so,um,d4x0,wax0,h.q.hc,h.b0,h.pay.pos,d5x2,hg,high.eq,d2x0,h.q.hL,wax1,d0x1,h.q.he.1,d1x1,bzero]
      ·rcases splitGap53 h.q.hp (by decide) (115) with d5x0|d5x0
       ·exfalso;linarith only[d5x0,wax0,h.q.he.2,d4x3,d4x1,hg,high.eq]
       ·linarith only[d5x0,h.pay.floor,wax0,uv,d4x0,h.q.hi,g0x0,cm,high.eq,d2x0,h.q.hL,wax1,d0x1,d4x1,d1x1,bzero,ie]
    ·linarith only[d2x0,high.eq,bone,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,h.pay.pos,hg,un,h.q.hv.1,h.q.hL,wax1,d0x1,d1x1,av,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (102) with d3x0|d3x0
     ·rcases step53 r (204) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.1,h.q.ha,d4x0,h.so,hg,h.q.hv.2,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[d4x0,h.pay.pos,av,d6x0,la,h.q.hc,h.b0,d5x0,d3x0,hg,high.eq,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
        ·exfalso;linarith only[h.so,d6x2,d3x0,h.b0,h.q.hv.1,h.q.hv.2,hg,high.eq,h.q.he.2,wax0]
       ·exfalso;linarith only[h.q.he.2,d5x1,d3x0,d5x3,hg,high.eq,wax0]
     ·linarith only[d3x0,high.eq,h.pay.pos,h.q.hc,h.b0,av,hg,uv,h.q.hi,ie,d2x0,wax1,wax3,d0x3,h.so,d1x3,bzero,wax0]
    ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,d2x0,h.pay.pos,hg,bone,un,h.q.hv.1,wax1,wax3,d0x3,d1x3,av,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (89) with d3x0|d3x0
     ·rcases step53 k (165) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.b0,hg,d4x0,wax0]
      ·rcases step53 i (0) with d5x0|d5x0
       ·exfalso;linarith only[la,h.b0,d5x0,h.q.he.2,high.eq,h.q.ha,hg,d3x0,h.q.hv.1,wax0]
       ·linarith only[h.pay.pos,d5x0,ie,high.eq,h.q.hc,d4x0,h.q.ha,hg,h.q.hv.2,av,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
        ·exfalso;linarith only[d6x0,d5x0,d2x0]
        ·linarith only[high.eq,h.q.he.1,h.pay.pos,d3x0,h.q.hi,g0x0,d5x0,cm,d4x0,d2x0,h.q.hL,wax2,d0x2,d6x0,d1x2,bzero,wax0]
        ·linarith only[d2x0,high.eq,h.q.he.1,h.so,h.q.hi,h.q.hc,h.b0,hg,h.pay.pos,d5x0,d6x1,h.q.hL,wax2,d0x2,d4x0,d1x2,bzero,wax0]
        ·linarith only[h.pay.floor,h.q.he.2,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,d6x2,hg,d5x0,d2x0,h.q.hL,wax2,d0x2,h.q.hv.1,d1x2,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (90) with d6x0|d6x0
        ·linarith only[h.b0,high.eq,h.pay.pos,d5x2,h.q.hi,h.q.hc,h.so,d6x0,hg,um,d2x0,h.q.hL,wax2,d0x2,d4x0,d1x2,bzero,wax0]
        ·linarith only[h.pay.pos,h.q.he.1,h.so,d4x0,g0x0,d6x0,um,h.b0,h.q.hi,d2x0,h.q.hL,wax2,d0x2,cm,d1x2,bzero,wax0]
      ·linarith only[cm,high.eq,d3x0,h.pay.pos,ie,g0x0,d4x1,h.q.hi,uv,d2x0,h.q.hL,wax2,d0x2,d4x0,d1x2,bzero,wax0]
    ·linarith only[h.so,h.q.hi,bone,h.q.he.1,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d2x0,un,h.q.hv.1,h.q.hL,wax2,d0x2,d1x2,av,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[d2x1,av,h.q.hi,high.w2,lm,g0x0,ie,cm,high.eq,bone,wax1,wax2,d0x2,uv,d1x2,d2x0,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
     ·rcases step53 r (170) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d2x1,d4x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 p (798) with d6x0|d6x0
        ·exfalso;linarith only[d2x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d2x1,h.q.he.2,d6x0,d3x0,wax0]
        ·rcases step53 k (213) with d7x0|d7x0
         ·linarith only[high.eq,d3x0,d7x0,h.q.hv.2,d4x0,g0x0,cm,d6x0,d2x2,d2x0,ut,wax1,wax2,d0x2,d1x2,bzero,wax0]
         ·rcases step53 p (834) with d8x0|d8x0
          ·linarith only[d2x3,d3x0,d8x0,av,h.q.he.2,hg,h.q.hc,d7x0,high.eq,d2x0,un,wax1,wax2,d0x2,d1x2,bzero,wax0]
          ·linarith only[high.eq,d3x0,av,h.q.ha,d2x2,g0x0,cm,d8x0,d4x0,d2x0,d5x0,wax1,wax2,d0x2,d1x2,bzero,wax0]
       ·exfalso;linarith only[high.eq,d5x0,d5x1,high.w2,hg,h.q.hv.2,d3x0,h.q.he.2]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[d2x3,high.eq,d4x0,h.q.he.1,h.q.hi,g0x0,d2x1,cm,d2x0,ut,wax1,wax2,d0x2,d3x0,d1x2,bzero,wax0]
      ·linarith only[d2x3,ie,d4x0,high.eq,g0x0,h.q.hi,cm,d3x0,uv,d2x0,wax1,wax2,d0x2,d4x1,d1x2,bzero,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 k (213) with d4x0|d4x0
      ·exfalso;linarith only[lm,d3x0,g0x0,h.q.he.2,d2x1,d4x0,high.eq,wax0]
      ·rcases step53 p (834) with d5x0|d5x0
       ·rcases step53 a (0) with d6x0|d6x0
        ·exfalso;linarith only[d2x3,d4x0,high.eq,d6x0,d2x2,g0x0,d3x0,h.q.he.2,wax0,d5x0]
        ·linarith only[d2x3,high.eq,d6x0,cm,g0x0,d4x0,h.q.he.2,d3x0,d2x0,ut,wax1,wax2,d0x2,h.q.hi,d1x2,bzero,wax0]
       ·linarith only[d4x0,hg,d5x0,h.q.hi,d2x2,h.q.hc,av,h.q.ha,high.eq,d2x0,d3x0,wax1,wax2,d0x2,d1x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
    ·linarith only[d2x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,wax1,wax2,d0x2,ie,d1x2,bzero,wax0]
    ·linarith only[d2x3,h.q.he.1,cm,d2x1,high.eq,g0x0,h.q.hi,lm,d2x0,ut,wax1,wax2,d0x2,ie,d1x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.hi,high.w2,ie,g0x0,lm,cm,high.eq,bone,h.q.hL,y7,d0x1,uv,d1x1,d2x0,wax0]
     ·linarith only[d2x3,high.eq,h.q.hi,d2x1,lm,h.q.he.1,g0x0,cm,d2x0,ut,h.q.hL,y7,d0x1,high.w2,d1x1,bzero,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d2x3,cm,h.q.ha,lm,g0x0,h.q.hi,d2x1,d3x0,d2x0,ut,h.q.hL,y7,d0x1,high.eq,d1x1,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
     ·linarith only[d2x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hi,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.hi,high.w2,ie,g0x0,cm,high.eq,lm,bone,h.q.hL,wax1,d0x1,uv,d1x1,d2x0,ge8]
     ·linarith only[d2x3,high.eq,d2x1,lm,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d2x0,ut,h.q.hL,wax1,d0x1,d1x1,bzero,ge8]
     ·linarith only[d2x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,ut,uv,d2x0,h.q.hL,wax1,d0x1,high.eq,d1x1,bzero,ge8]
     ·linarith only[d2x3,lm,h.q.he.1,high.eq,d2x1,g0x0,h.q.hi,cm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
     ·linarith only[d2x3,h.q.hi,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,la,g0x1,h.q.hi,d0x0,h.b0,h.q.he.1,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,bone,un,d0x1,y,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hi,high.w2,lm,av,ie,g0x0,high.eq,bone,h.q.hL,y,y2,uv,y3,d1x0,d0x0]
    ·linarith only[d1x3,h.q.he.1,h.q.hi,g0x1,lm,high.eq,d1x1,g0x0,d1x0,ut,h.q.hL,y,y2,high.w2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,high.w2,h.q.hi,ie,ut,uv,d1x0,h.q.hL,y,y2,high.eq,y3,bzero,d0x0]
    ·linarith only[d1x3,h.q.hi,g0x0,high.eq,lm,d1x1,h.q.he.1,g0x1,d1x0,ut,h.q.hL,y,y2,ie,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.hi,d1x1,high.eq,h.q.he.1,g0x0,lm,d1x0,ut,h.q.hL,y,y2,ie,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,la,d0x0,h.q.hi,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,la,high.eq,high.w2,h.b0,h.q.he.1,g0x0,h.so,bone,d0x1,y,y2,y3,bzero,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,high.eq,ie,h.pay.floor,cm,high.w2,av,bone,h.q.hL,y,y2,uv,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,lm,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
