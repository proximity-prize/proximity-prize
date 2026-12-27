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
theorem G128Boost73psiex301a0n0Y4:JRulesB72 .e .psi 128 ⟨2043881110420335100783702201856,2043881110420335100783702201856,-3088720442715767921047566219776,467846895809766833321618557072,1496026356308900995096964677488,-1963873252118667828418583234560,-338880354599664975442304950896,0,78788799615716657570523714178,3088720442715767921047566219776,46340578803798744807465459712,-562423595298550046314491492608,-838109084775745742113622345134,0,81323512507669239404503888610,0,12383588996758333314973587958⟩ 47569321659641243915655473850 28986700954099080291727913993:=by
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
     ·linarith only[z0x0,ue,h.q.hi,erz,h.q.hv.1,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hi,erz,h.q.hv.1,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x3,d1x4]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hi,erz,h.q.hv.1,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x3]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hi,erz,h.q.hv.1,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x4]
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
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,d3x1,z0x0]
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,d0x1,h.q.hL,z0x1,d2x1,d3x2,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,d0x1,h.q.hL,z0x1,d2x2,d3x1,z0x0]
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,d0x1,h.q.hL,z0x1,d2x2,d3x2,z0x0]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x1,hz.hw,d2x0,az,av,h.q.hc,d3x1,erz,h.q.hv.1,h.q.hr,h.q.hL,z0x1,d1x1,bone,d4x1,z0x0]
       ·linarith only[hz.hw,d2x0,az,av,h.q.hc,d3x1,erz,h.q.hv.1,h.q.hr,d2x1,h.q.hL,z0x1,d1x1,bone,d4x2,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d2x1,d2x0,ut,h.q.hL,z0x1,d1x1,d3x0,d4x1,bzero,z0x0]
       ·linarith only[h.limit,ez,re,h.q.he.2,h.q.hc,d2x1,d2x0,ut,d0x0,h.q.hL,z0x1,d1x1,d3x0,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d0x0,vr,ez,h.q.he.1,h.q.hc,h.q.hi,d2x1,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[vr,ez,h.q.he.1,h.q.hc,h.q.hi,d2x1,uv,d2x0,d0x0,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d2x1]
       ·linarith only[d2x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d2x2,d2x0,un,h.q.hL,z0x1,d1x1,d4x0,d3x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,un,h.q.hv.2,h.q.hc,ezr,h.limit,d4x1,d2x0,erz,h.q.hL,z0x1,d1x1,h.q.he.1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,d2x0,h.q.hc,erz,h.q.he.1,d2x2,ut,h.q.hL,z0x1,d1x1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,un,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,d2x0,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,d2x0,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,h.q.hv.2,h.q.hL,z0x1,d1x1,ezr,d3x1,bzero,z0x0]
      ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.q.hr,d3x2,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d6x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.1,h.q.he.1,h.q.hr,erz,h.q.hc,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d2x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[h.limit,d7x1,h.q.hr,h.q.hv.2,h.q.hc,ezr,erz,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
         ·linarith only[d2x3,d6x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[d7x0,erz,h.q.hv.2,h.q.hc,ezr,h.limit,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d4x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,erz,h.q.hc,h.q.hv.1,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.2,erz,h.q.hc,d3x0,h.q.hi,d2x0,ut,h.q.hL,z0x1,d1x1,re,d4x1,bzero,z0x0]
       ·linarith only[re,h.q.hi,erz,h.q.hc,d3x0,h.q.he.2,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.limit,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x3,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d2x0,d2x3,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d2x2,ez,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d3x1,bzero,z0x0]
      ·linarith only[h.q.hv.2,h.q.hv.1,erz,h.q.hc,d2x2,ez,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.q.hr,d3x2,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,ezr,h.q.he.1,h.q.hc,hz.hw,d5x0,h.q.hr,erz,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,erz,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,erz,d5x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hv.1,h.q.hc,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,ezr,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,hz.hw,erz,h.q.hc,h.limit,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,d3x0,h.q.hc,re,h.q.he.2,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.limit,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.he.1,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,h.q.hi,h.q.hc,vr,h.q.he.1,uv,d2x0,d2x3,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,ezr,hz.hw,h.q.hc,d6x0,d5x0,h.q.hr,h.q.he.1,h.q.hL,z0x1,d1x1,erz,d4x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,erz,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hv.1,h.q.hc,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,ezr,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.hv.2,h.q.hv.1,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,d3x0,h.q.hc,re,h.q.he.2,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.limit,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.he.1,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,h.q.hi,h.q.hc,vr,h.q.he.1,uv,d2x0,d2x3,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
    ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hr,ez,az,hz.hw,h.q.hc,erz,h.q.hv.2,bone,d0x0,h.q.hL,z0x1,d1x2,ezr,d2x1,bzero,z0x0]
     ·linarith only[h.q.hr,ez,az,hz.hw,h.q.hc,erz,h.q.hv.2,bone,d0x0,h.q.hL,z0x1,d1x2,ezr,d2x2,bzero,z0x0]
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
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,d3x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x1,hz.hw,bone,az,av,h.q.hc,d2x1,erz,d1x0,h.q.hr,h.q.hL,z0x1,d3x1,h.q.hv.1,d4x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,z0x1,d3x1,d2x0,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.q.hi,ez,vr,h.q.he.1,h.q.hc,d1x1,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d1x2,ez,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.he.1,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.he.1,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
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
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,d3x1,erz,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x1,hz.hw,d1x0,az,h.q.hv.1,h.q.hc,d2x1,erz,h.q.hr,av,h.q.hL,z0x1,d3x1,bone,d4x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,z0x1,d3x1,d2x0,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.q.hi,ez,vr,h.q.he.1,h.q.hc,d1x1,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d1x2,ez,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.he.1,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.he.1,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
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
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,d0x0,ie,h.q.he.2,h.q.hc,uk,h.pay.pos,bone,h.q.hL,z0x1,d1x1,uv,jetCost,bzero,hg]
    ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,d0x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.q.hL,z0x1,d1x1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,bone,d1x1,z0x2,d2x2,h.q.he.1,jetCost,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,bone,h.q.hL,z0x2,d2x1,h.q.he.1,jetCost,bzero,d1x0]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,av,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,bone,un,d1x1,z0x2,d2x2,jetCost,bzero,d1x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.floor,d0x0,av,ie,h.q.hi,h.q.he.2,her,cm,hw,bone,h.q.hL,z0x2,d2x1,un,jetCost,bzero,d1x0]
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
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     obtain ⟨d4x0,d4x1⟩:=jetCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax0,wax1,d3x1,lmu,d4x1,bzero,hg]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax0,wax1,d4x1,lmu,h.q.he.1,d5x1,bzero,hg]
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
     linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax3,wax0,hg,d3x3,d2x0,d4x3,bzero,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax3,wax0,hg,d4x3,d3x0,h.q.he.1,d5x3,bzero,wax1]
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
     linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,hg,d0x0,d3x3,lmu,d4x3,bzero,wax3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,hg,d0x0,d4x3,lmu,h.q.he.1,d5x3,bzero,wax3]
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
     linarith only[hk,re,h.so,uk,d0x0,g0x0,h.b0,ie,h.q.hi,h.pay.pos,av,bone,d4x2,cm,d3x2,lmu,h.q.hr,bzero,wax2]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·linarith only[h.q.hK,hk,h.q.he.1,d6x0,g0x0,h.q.hr,h.q.hi,h.pay.pos,d5x0,d4x2,cm,d3x2,wax0,ur,bzero,wax2]
      ·have vr:=hv d6x0
       linarith only[h.so,hk,uv,g0x0,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,d4x2,cm,d3x2,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,h.q.he.1,d5x0,h.q.hi,g0x0,un,ie,h.pay.pos,bone,d4x2,cm,d3x2,wax0,rv,wax2]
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
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,y2,h.q.hr,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y,h.pay.pos,h.q.hr,lmu3,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y2,h.pay.pos,lmu3,h.q.hr,y,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,d1x0,uk,d0x0,h.so,h.b0,re,ie,h.q.hi,bone,y2,h.pay.pos,h.q.hr,y,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,d1x0,h.pay.pos,lmu2,y,y2,d3x0,av,y3,bzero,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y,h.pay.pos,d1x0,lmu2,y2,av,y3,d3x0,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.ha,d3x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y2,h.pay.pos,lmu,d1x0,y,av,y3,d2x0,bzero,g0x0]
      ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,y2,d1x0,y,lmu3,d3x0,h.q.he.1,y3,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[h.q.hr,h.q.he.1,lmu2,h.q.ha,d2x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,h.so,y,y2,d3x0,y3,hk,bzero,g0x0]
      ·linarith only[cm,h.q.hr,d3x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,lmu2,h.q.hi,bone,ie,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,h.q.hr,d2x0,h.q.ha,d3x0,h.so,h.b0,h.q.he.1,lmu,h.q.hi,bone,ie,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,g0x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[uk,d1x0,h.q.he.1,d6x0,hk,h.q.hr,h.q.hi,h.pay.pos,d5x0,d4x1,y2,ur,y,d3x0,y3,d2x0,bzero,g0x0]
         ·have vr:=hv d6x0
          linarith only[h.so,d1x0,uv,hk,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,d4x1,y2,rv,y,d3x0,y3,d2x0,bzero,g0x0]
        ·linarith only[h.q.hK,d1x0,h.q.hs,d5x0,h.q.hi,hk,un,ie,h.pay.pos,bone,d4x1,y2,rv,y,d3x0,y3,d2x0,g0x0]
       ·linarith only[h.so,d1x0,h.q.hi,d4x1,h.b0,h.q.he.1,ie,h.pay.pos,ur,bone,hk,y2,rv,y,d3x0,y3,d2x0,bzero,d4x0]
       ·linarith only[h.so,d1x0,h.q.hi,d4x1,h.b0,h.q.he.1,ie,h.pay.pos,ur,bone,hk,y2,rv,y,d3x0,y3,d2x0,bzero,d4x0]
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
      ·linarith only[high.eq,la,h.pay.pole.1,h.q.ha,h.pay.pos,h.q.hc,h.b0,d4x0,hg,d3x0,av,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d5x0,d4x0,d2x0]
       ·linarith only[d3x0,high.eq,h.q.hi,d5x0,g0x0,wax0,h.pay.pos,ie,d2x0,h.q.he.1,h.q.hL,wax1,d0x1,d4x0,d1x1,bzero,cm]
       ·linarith only[wax0,d5x1,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,d4x0,d2x0,h.q.hL,wax1,d0x1,h.q.he.1,d1x1,bzero,h.q.hi]
       ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d5x2,hg,h.q.hv.1,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (58) with d5x0|d5x0
       ·rcases step53 r (116) with d6x0|d6x0
        ·exfalso;linarith only[h.so,h.q.hv.1,high.eq,d3x0,d4x2,ie,h.b0,wax0,d6x0,hg]
        ·linarith only[hg,h.so,h.q.hv.1,d5x0,h.pay.pos,h.q.hc,h.b0,wax0,d4x2,d6x0,high.eq,d2x0,h.q.hL,wax1,d0x1,uv,d1x1,bzero]
       ·linarith only[d5x0,cm,h.so,h.q.he.1,g0x0,h.b0,wax0,uv,h.q.hi,h.q.hv.1,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (57) with d3x0|d3x0
     ·rcases step53 k (69) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.ha,h.b0,hg,h.q.hv.2,d4x0,h.so,wax0]
      ·linarith only[high.eq,bone,av,h.q.ha,d2x0,h.q.hc,h.b0,un,hg,d3x0,la,h.pay.pos,h.q.hL,wax1,d0x1,d1x1,d4x0,wax0]
     ·rcases step53 k (70) with d4x0|d4x0
      ·linarith only[d3x0,bone,ie,h.so,d4x0,g0x0,d2x0,h.q.hv.1,un,h.pay.pos,h.q.hL,wax1,d0x1,h.b0,d1x1,cm,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[d2x0,d3x0,h.q.hi,wax0,g0x0,d5x0,h.pay.pos,bone,un,h.q.he.1,h.q.hL,wax1,d0x1,d4x0,d1x1,cm]
       ·exfalso;linarith only[d2x0,d5x4,un]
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
        ·linarith only[h.q.hi,h.pay.pos,h.so,d4x0,cm,g0x0,h.b0,d5x0,d6x0,d3x0,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
        ·linarith only[cm,d6x0,h.pay.pos,d4x0,h.q.hi,g0x0,h.b0,d5x0,h.q.he.1,d2x0,wax1,wax3,d0x3,h.so,d1x3,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (51) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,d5x1,d6x0,d5x3,hg,high.eq,wax0]
        ·linarith only[high.eq,h.pay.floor,d6x0,uv,h.q.hi,g0x0,d5x0,ie,cm,d2x0,wax1,wax3,d0x3,d5x1,d1x3,bzero,wax0]
      ·rcases step53 k (77) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exfalso;linarith only[h.so,h.q.hv.1,hg,d5x0,d6x0,h.b0,d4x2,high.eq,ie,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (51) with d7x0|d7x0
         ·exfalso;linarith only[h.so,d7x0,h.q.hv.1,h.q.he.2,hg,h.b0,d4x2,high.eq,h.q.hv.2,wax0]
         ·linarith only[h.so,cm,d6x0,um,d5x0,h.pay.pos,g0x0,h.b0,d7x0,uv,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
       ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
        ·exfalso;linarith only[d4x1,d6x0]
        ·linarith only[d6x2,h.q.hi,d5x0,d4x0,bone,high.eq,g0x0,ie,uv,av,wax1,wax3,d0x3,cm,d1x3,d2x0,wax0]
    ·rcases step53 r (102) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (50) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.ha,h.so,hg,h.q.he.2,d4x0,h.q.hv.1,wax0]
      ·exfalso;linarith only[d3x0,d4x0,high.eq,h.b0,h.q.ha,h.q.hv.1,hg,ie,h.so,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with d5x0|d5x0
       ·linarith only[h.q.hi,h.pay.pos,un,h.so,bone,g0x0,h.b0,d4x0,d5x0,d2x0,d3x0,wax1,wax3,d0x3,d1x3,cm,wax0]
       ·linarith only[cm,d5x0,h.pay.pos,un,h.q.hi,g0x0,h.b0,d4x0,bone,d2x0,h.q.he.1,wax1,wax3,d0x3,h.so,d1x3,wax0]
      ·exfalso;linarith only[un,d2x0,d4x4]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (89) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.so,d3x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 k (83) with d6x0|d6x0
        ·linarith only[ie,h.pay.pos,h.q.hv.1,d6x0,g0x0,h.b0,cm,d3x0,h.so,d4x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
        ·linarith only[h.q.he.1,h.q.hi,d3x0,d4x0,g0x0,d5x0,cm,h.pay.pos,d6x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
       ·linarith only[ie,high.eq,h.q.hi,h.so,d5x1,h.pay.pos,h.q.hc,d5x0,h.b0,hg,d4x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
      ·rcases step53 r (91) with d5x0|d5x0
       ·linarith only[high.eq,h.so,d4x2,h.q.hv.1,h.q.hc,d5x0,ie,hg,h.b0,um,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
       ·linarith only[d5x0,h.q.hv.1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.b0,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
    ·rcases step53 r (89) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d2x0,un,ie,h.q.hL,wax2,d0x2,d1x2,d3x0,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (83) with d5x0|d5x0
       ·linarith only[ie,d2x0,bone,d5x0,g0x0,h.b0,cm,d3x0,h.so,un,h.pay.pos,h.q.hL,wax2,d0x2,d1x2,h.q.hv.1,wax0]
       ·linarith only[bone,h.q.hi,d3x0,d5x0,g0x0,d4x0,cm,d2x0,un,h.pay.pos,h.q.hL,wax2,d0x2,d1x2,h.q.he.1,wax0]
      ·exfalso;linarith only[d2x0,un,d4x4]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x1,cm,high.eq,ie,bone,g0x0,lm,d1x1,high.w2,h.q.he.1,av,wax1,wax2,d2x2,d3x2,h.q.hi,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
     ·rcases step53 p (373) with d4x0|d4x0
      ·exfalso;linarith only[d0x3,h.q.hv.1,h.q.hv.2,d0x1,d4x0,high.eq,g0x0,h.q.he.2,d3x0,wax0]
      ·linarith only[av,d0x2,d3x0,h.q.ha,high.eq,h.q.hc,hg,d4x0,h.q.hv.2,d0x0,h.q.hv.1,wax1,wax2,d1x2,d2x2,bzero,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 p (399) with d5x0|d5x0
       ·linarith only[d0x3,high.eq,d4x0,d5x0,ie,g0x0,d0x1,cm,d0x0,ut,wax1,wax2,d1x2,d3x0,d2x2,bzero,wax0]
       ·linarith only[high.eq,h.q.he.1,d4x0,d3x0,g0x0,cm,d5x0,h.q.hi,d0x0,ut,wax1,wax2,d1x2,d0x1,d2x2,bzero,wax0]
      ·linarith only[d0x3,high.eq,high.w2,d4x0,h.q.hi,g0x0,ie,cm,uv,d0x0,wax1,wax2,d1x2,d4x1,d2x2,bzero,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,wax1,wax2,d2x2,high.eq,d3x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.q.he.1,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.he.1,h.q.hv.1,d0x1,high.eq,g0x0,cm,lm,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,high.eq,ie,bone,g0x0,lm,d1x1,high.w2,h.q.he.1,av,h.q.hL,y7,d2x1,d3x1,h.q.hi,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,h.q.hi,d0x1,h.q.he.1,g0x0,cm,h.q.hv.1,d0x0,ut,h.q.hL,y7,d1x1,high.w2,d2x1,bzero,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.q.hL,y7,d2x1,high.eq,d3x1,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,h.q.he.1,ie,high.eq,g0x0,bone,d1x1,high.w2,lm,av,h.q.hL,wax1,d2x1,d3x1,h.q.hi,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,h.q.hv.1,d0x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d0x0,ut,h.q.hL,wax1,d1x1,d2x1,bzero,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,h.q.hi,cm,h.q.ha,g0x0,lm,d0x1,d1x0,d0x0,ut,h.q.hL,wax1,d2x1,high.eq,d3x1,bzero,ge8]
      ·exfalso;linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.q.hv.1,cm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,d0x0,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,ie,bone,un,d0x1,y,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hi,h.pay.floor,h.q.he.1,lm,high.w2,ie,g0x0,bone,av,h.q.hL,y,y2,y3,high.eq,d0x0]
    ·linarith only[d1x3,h.q.hi,g0x1,h.q.he.1,high.eq,d1x1,g0x0,h.q.hv.1,d1x0,ut,h.q.hL,y,y2,high.w2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,high.w2,h.q.hi,ie,h.q.he.2,d1x0,ut,h.q.hL,y,y2,high.eq,y3,bzero,d0x0]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,d1x1,g0x0,g0x1,ie,h.q.he.1,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.he.1,d1x1,ie,high.eq,g0x0,h.q.hv.1,lm,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.he.1,d0x0,h.q.hi,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,g0x0,bone,h.so,d0x1,y,y2,y3,bzero,h.q.ha]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,ie,high.eq,h.pay.floor,h.q.he.1,cm,high.w2,av,bone,h.q.hL,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,lm,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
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
theorem G128Boost73psiex301a0n0LowY1J64:JRulesB72 .e .psi 128 ⟨9490926361675367502140083632811520,9490926361675367502140083632811520,-18245848939507835579716766270832640,2178665367326306278075682890225472,6944259102427611511782700245190848,-9122924469753917789858383135416320,-1569080899166754918322572353671360,0,422560847888099814790037975212559,18245848939507835579716766270832640,215350470252353259217115888779264,-2687589101630428296730063945759744,-3899710055687003787020698724944994,0,377819481908413767489093260497742,0,60495497925550440776086048868366⟩ 210783731015037407252384941812742 144817565158292576641310398065570:=by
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
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x3,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x4,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x3,d1x4]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x3,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x3]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x4,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x4]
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
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,h.q.hL,z0x1,d2x1,d3x1,z0x0]
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,d0x1,h.q.hL,z0x1,d2x1,d3x2,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,d0x1,h.q.hL,z0x1,d2x2,d3x1,z0x0]
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,d0x1,h.q.hL,z0x1,d2x2,d3x2,z0x0]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x1,hz.hw,d2x0,az,av,h.q.hc,d3x1,erz,h.q.he.1,h.q.hr,h.q.hL,z0x1,d1x1,bone,d4x1,z0x0]
       ·linarith only[hz.hw,d2x0,az,av,h.q.hc,d3x1,erz,h.q.he.1,h.q.hr,d2x1,h.q.hL,z0x1,d1x1,bone,d4x2,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d2x1,d2x0,ut,h.q.hL,z0x1,d1x1,d3x0,d4x1,bzero,z0x0]
       ·linarith only[h.limit,ez,re,h.q.he.2,h.q.hc,d2x1,d2x0,ut,d0x0,h.q.hL,z0x1,d1x1,d3x0,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d0x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x1,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x1,uv,d2x0,d0x0,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d2x1]
       ·linarith only[d2x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d2x2,d2x0,un,h.q.hL,z0x1,d1x1,d4x0,d3x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,d2x0,h.limit,d4x1,ezr,un,h.q.hL,z0x1,d1x1,h.q.he.1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,ut,h.q.hv.1,ezr,d2x2,h.q.hc,erz,h.q.he.1,d2x0,h.q.hL,z0x1,d1x1,h.q.hv.2,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,un,h.q.hc,h.q.he.1,h.q.hv.1,erz,ezr,d2x0,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,d2x0,h.q.hL,z0x1,d1x1,ezr,d3x1,bzero,z0x0]
      ·linarith only[erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.q.hr,d3x2,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d6x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.1,h.q.he.1,h.q.hr,erz,h.q.hc,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d2x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[h.limit,d7x1,h.q.hr,h.q.hv.2,h.q.hc,ezr,erz,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
         ·linarith only[d2x3,d6x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,d2x0,un,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[d7x0,erz,h.q.hv.2,h.q.hc,ezr,h.limit,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d4x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,erz,h.q.hc,ezr,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.2,erz,h.q.hc,d3x0,h.q.hi,d2x0,ut,h.q.hL,z0x1,d1x1,re,d4x1,bzero,z0x0]
       ·linarith only[re,h.q.hi,erz,h.q.hc,d3x0,h.q.he.2,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.limit,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,d2x3,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d2x3,h.q.hv.2,ezr,erz,h.q.hc,d2x2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d3x1,bzero,z0x0]
      ·linarith only[h.q.hv.2,ezr,erz,h.q.hc,d2x2,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.q.hv.1,d3x2,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,ezr,h.q.he.1,h.q.hc,hz.hw,d5x0,h.q.hr,erz,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,erz,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,erz,d5x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,d3x0,h.q.hc,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,d3x0,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,d3x0,erz,h.q.hc,h.limit,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,d3x0,h.q.hc,re,h.q.he.2,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.limit,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,d3x0,ezr,h.q.hc,vr,d5x0,un,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d2x0,d2x3,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,ezr,hz.hw,h.q.hc,d6x0,d5x0,h.q.hr,h.q.he.1,h.q.hL,z0x1,d1x1,erz,d4x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,erz,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,d3x0,h.q.hc,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,d3x0,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.hv.2,d3x0,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,d3x0,h.q.hc,re,h.q.he.2,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.limit,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d2x0,d2x3,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
    ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hr,h.q.hv.1,az,h.q.ha,h.q.hc,erz,h.q.hv.2,bone,d0x0,h.q.hL,z0x1,d1x2,ezr,d2x1,bzero,z0x0]
     ·linarith only[h.q.hr,h.q.hv.1,az,h.q.ha,h.q.hc,erz,h.q.hv.2,bone,d0x0,h.q.hL,z0x1,d1x2,ezr,d2x2,bzero,z0x0]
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
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,h.q.hL,z0x1,d2x1,d3x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x1,hz.hw,bone,az,av,h.q.hc,d2x1,erz,d1x0,h.q.hr,h.q.hL,z0x1,d3x1,h.q.he.1,d4x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,z0x1,d3x1,d2x0,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,h.q.hv.2,ezr,erz,h.q.hc,d1x2,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hv.1,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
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
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,d1x1,h.q.he.1,av,h.q.hL,z0x1,d2x1,d3x1,erz,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x1,hz.hw,d1x0,az,h.q.he.1,h.q.hc,d2x1,erz,h.q.hr,av,h.q.hL,z0x1,d3x1,bone,d4x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,z0x1,d3x1,d2x0,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,h.q.hv.2,ezr,erz,h.q.hc,d1x2,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hv.1,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,uk,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,uk,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,uk,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,uk,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,uk,d1x1,bzero,d0x0]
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
    ·linarith only[h.q.hi,d0x0,ie,h.q.he.2,h.q.hc,uk,h.pay.pos,bone,h.q.hL,z0x1,d1x1,uv,jetCost,bzero,hg]
    ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,d0x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.q.hL,z0x1,d1x1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,bone,d1x1,z0x2,d2x2,h.q.he.1,jetCost,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,bone,h.q.hL,z0x2,d2x1,h.q.he.1,jetCost,bzero,d1x0]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,av,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,bone,un,d1x1,z0x2,d2x2,jetCost,bzero,d1x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.floor,d0x0,av,ie,h.q.hi,h.q.he.2,her,cm,hw,bone,h.q.hL,z0x2,d2x1,un,jetCost,bzero,d1x0]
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
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     obtain ⟨d4x0,d4x1⟩:=jetCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax0,wax1,d3x1,lmu,d4x1,bzero,hg]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax0,wax1,d4x1,lmu,h.q.he.1,d5x1,bzero,hg]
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
     linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax3,wax0,hg,d3x3,d2x0,d4x3,bzero,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax3,wax0,hg,d4x3,d3x0,h.q.he.1,d5x3,bzero,wax1]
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
     linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,hg,d0x0,d3x3,lmu,d4x3,bzero,wax3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,hg,d0x0,d4x3,lmu,h.q.he.1,d5x3,bzero,wax3]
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
     linarith only[hk,re,h.so,uk,d0x0,g0x0,h.b0,ie,h.q.hi,h.pay.pos,av,bone,d4x2,cm,d3x2,lmu,h.q.hr,bzero,wax2]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·linarith only[h.q.hK,hk,h.q.he.1,d6x0,g0x0,h.q.hi,h.pay.pos,d5x0,d4x2,cm,d3x2,wax0,ur,bzero,wax2]
      ·have vr:=hv d6x0
       linarith only[h.so,hk,uv,g0x0,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,d4x2,cm,d3x2,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,h.q.he.1,d5x0,h.q.hi,g0x0,un,ie,h.pay.pos,bone,d4x2,cm,d3x2,wax0,rv,wax2]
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
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,y2,h.q.hr,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y,h.pay.pos,h.q.hr,lmu3,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y2,h.pay.pos,lmu3,h.q.hr,y,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,d1x0,uk,d0x0,h.so,h.b0,re,ie,h.q.hi,bone,y2,h.pay.pos,h.q.hr,y,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,d1x0,h.pay.pos,lmu2,y,y2,d3x0,av,y3,bzero,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y,h.pay.pos,d1x0,lmu2,y2,av,y3,d3x0,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.ha,d3x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y2,h.pay.pos,lmu,d1x0,y,av,y3,d2x0,bzero,g0x0]
      ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,y2,d1x0,y,lmu3,d3x0,h.q.he.1,y3,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[h.q.hr,h.q.he.1,lmu2,h.q.ha,d2x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,h.so,y,y2,d3x0,y3,hk,bzero,g0x0]
      ·linarith only[cm,h.q.hr,d3x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,lmu2,h.q.hi,bone,ie,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,h.q.hr,d2x0,h.q.ha,d3x0,h.so,h.b0,h.q.he.1,lmu,h.q.hi,bone,ie,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,g0x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[uk,d1x0,h.q.he.1,d6x0,hk,h.q.hr,h.q.hi,h.pay.pos,d5x0,d4x1,y2,ur,y,d3x0,y3,d2x0,bzero,g0x0]
         ·have vr:=hv d6x0
          linarith only[h.so,d1x0,uv,hk,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,d4x1,y2,rv,y,d3x0,y3,d2x0,bzero,g0x0]
        ·linarith only[h.q.hK,d1x0,h.q.hs,d5x0,h.q.hi,hk,un,ie,h.pay.pos,bone,d4x1,y2,rv,y,d3x0,y3,d2x0,g0x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[h.so,d1x0,h.q.hi,d4x1,h.b0,ie,h.pay.pos,ur,d5x0,hk,y2,rv,y,d3x0,uv,y3,d2x0,bzero,d4x0]
        ·linarith only[h.q.hK,d1x0,h.q.hs,d5x0,h.q.hi,d4x1,un,ie,h.pay.pos,bone,hk,y2,rv,y,d3x0,y3,d2x0,d4x0]
       ·linarith only[h.so,d1x0,h.q.hi,d4x1,h.b0,h.q.he.1,ie,h.pay.pos,ur,bone,hk,y2,rv,y,d3x0,y3,d2x0,bzero,d4x0]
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
     ·linarith only[d3x0,high.eq,ie,h.b0,h.so,h.q.hc,h.q.ha,av,hg,h.pay.pos,h.q.hv.1,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d5x0,d4x0,d2x0]
       ·linarith only[d3x0,high.eq,h.q.hi,d5x0,g0x0,wax0,h.pay.pos,ie,d2x0,h.q.he.1,h.q.hL,wax1,d0x1,d4x0,d1x1,bzero,cm]
       ·linarith only[wax0,d5x1,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,d4x0,d2x0,h.q.hL,wax1,d0x1,h.q.he.1,d1x1,bzero,h.q.hi]
       ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d5x2,hg,h.q.hv.1,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (58) with d5x0|d5x0
       ·linarith only[hg,high.eq,d5x0,d4x2,uv,h.q.hc,h.b0,wax0,h.so,ie,h.q.hv.1,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
       ·linarith only[d5x0,cm,h.so,h.q.he.1,g0x0,h.b0,wax0,uv,h.q.hi,d4x1,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (57) with d3x0|d3x0
     ·linarith only[d2x0,high.eq,bone,h.b0,h.so,h.q.hc,h.q.ha,un,hg,h.pay.pos,ie,d3x0,h.q.hL,wax1,d0x1,d1x1,av,wax0]
     ·rcases step53 k (70) with d4x0|d4x0
      ·linarith only[d3x0,bone,ie,h.so,d4x0,g0x0,d2x0,h.q.hv.1,un,h.pay.pos,h.q.hL,wax1,d0x1,h.b0,d1x1,cm,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[d2x0,d3x0,h.q.hi,wax0,g0x0,d5x0,h.pay.pos,bone,un,h.q.he.1,h.q.hL,wax1,d0x1,d4x0,d1x1,cm]
       ·exfalso;linarith only[d2x0,d5x4,un]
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
        ·linarith only[h.q.hi,h.pay.pos,h.so,d4x0,cm,g0x0,h.b0,d5x0,d6x0,d3x0,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
        ·rcases step53 k (77) with d7x0|d7x0
         ·linarith only[h.b0,h.pay.pos,d4x0,d7x0,g0x0,h.so,ie,cm,d6x0,d2x0,wax1,wax3,d0x3,h.q.hv.1,d1x3,bzero,wax0]
         ·linarith only[cm,d6x0,h.pay.pos,d4x0,h.q.hi,g0x0,d5x0,h.q.he.1,d2x0,wax1,wax3,d0x3,d7x0,d1x3,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (51) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,d5x1,d6x0,d5x3,hg,high.eq,wax0]
        ·linarith only[high.eq,h.pay.floor,d6x0,uv,h.q.hi,g0x0,d5x0,ie,cm,d2x0,wax1,wax3,d0x3,d5x1,d1x3,bzero,wax0]
      ·rcases step53 k (77) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exfalso;linarith only[h.so,h.q.hv.1,hg,d5x0,d6x0,h.b0,d4x2,high.eq,ie,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (51) with d7x0|d7x0
         ·exfalso;linarith only[h.so,d7x0,h.q.hv.1,h.q.he.2,hg,h.b0,d4x2,high.eq,h.q.hv.2,wax0]
         ·linarith only[h.so,cm,d6x0,h.q.hv.1,d5x0,h.pay.pos,g0x0,h.b0,d7x0,uv,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
       ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
        ·exfalso;linarith only[d4x1,d6x0]
        ·rcases step53 r (104) with d7x0|d7x0
         ·exfalso;linarith only[d4x2,d7x0,high.eq,d5x0,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (52) with d8x0|d8x0
          ·linarith only[d6x2,d7x0,d5x0,high.eq,h.q.hi,cm,g0x0,d8x0,d6x1,uv,wax0,wax1,wax3,d0x3,bone,d1x3,d2x0]
          ·linarith only[d6x2,h.q.hi,high.eq,d8x0,ie,g0x0,h.q.he.1,cm,uv,bone,wax1,wax3,d0x3,d5x0,d1x3,d2x0,wax0]
    ·rcases step53 r (102) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (50) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.ha,h.so,hg,h.q.he.2,d4x0,h.q.hv.1,wax0]
      ·exfalso;linarith only[d3x0,d4x0,high.eq,h.b0,h.q.ha,h.q.hv.1,hg,ie,h.so,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with d5x0|d5x0
       ·linarith only[h.q.hi,h.pay.pos,un,h.so,bone,g0x0,h.b0,d4x0,d5x0,d2x0,d3x0,wax1,wax3,d0x3,d1x3,cm,wax0]
       ·rcases step53 k (77) with d6x0|d6x0
        ·linarith only[h.b0,h.pay.pos,un,d6x0,g0x0,h.so,ie,bone,d2x0,d5x0,wax1,wax3,d0x3,h.q.hv.1,d1x3,cm,wax0]
        ·linarith only[cm,d5x0,h.pay.pos,un,h.q.hi,g0x0,d4x0,bone,d2x0,h.q.he.1,wax1,wax3,d0x3,d6x0,d1x3,wax0]
      ·exfalso;linarith only[un,d2x0,d4x4]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (89) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.so,d3x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 k (83) with d6x0|d6x0
        ·linarith only[ie,h.pay.pos,h.q.hv.1,d6x0,g0x0,h.b0,cm,d3x0,h.so,d4x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
        ·linarith only[h.q.he.1,h.q.hi,d3x0,d4x0,g0x0,d5x0,cm,h.pay.pos,d6x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
       ·linarith only[ie,high.eq,h.q.hi,h.so,d5x1,h.pay.pos,h.q.hc,d5x0,h.b0,hg,d4x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
      ·rcases step53 r (91) with d5x0|d5x0
       ·linarith only[high.eq,h.so,d4x2,h.q.hv.1,h.q.hc,d5x0,ie,hg,h.b0,um,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
       ·linarith only[d5x0,d4x1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.b0,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
    ·rcases step53 r (89) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d2x0,un,ie,h.q.hL,wax2,d0x2,d1x2,d3x0,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (83) with d5x0|d5x0
       ·linarith only[ie,d2x0,bone,d5x0,g0x0,h.b0,cm,d3x0,h.so,un,h.pay.pos,h.q.hL,wax2,d0x2,d1x2,h.q.hv.1,wax0]
       ·linarith only[bone,h.q.hi,d3x0,d5x0,g0x0,d4x0,cm,d2x0,un,h.pay.pos,h.q.hL,wax2,d0x2,d1x2,h.q.he.1,wax0]
      ·exfalso;linarith only[d2x0,un,d4x4]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x1,cm,high.eq,ie,bone,g0x0,lm,d1x1,high.w2,h.q.he.1,av,wax1,wax2,d2x2,d3x2,h.q.hi,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
     ·linarith only[d0x3,av,h.q.hv.2,d0x1,lm,h.q.hc,hg,h.q.he.2,d0x0,un,wax1,wax2,d1x2,d3x0,d2x2,bzero,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 p (399) with d5x0|d5x0
       ·linarith only[d0x3,high.eq,d4x0,d5x0,ie,g0x0,d0x1,cm,d0x0,ut,wax1,wax2,d1x2,d3x0,d2x2,bzero,wax0]
       ·linarith only[high.eq,h.q.he.1,d4x0,d3x0,g0x0,cm,d5x0,h.q.hi,d0x0,ut,wax1,wax2,d1x2,d0x1,d2x2,bzero,wax0]
      ·linarith only[d0x3,high.eq,high.w2,d4x0,h.q.hi,g0x0,ie,cm,uv,d0x0,wax1,wax2,d1x2,d4x1,d2x2,bzero,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,wax1,wax2,d2x2,high.eq,d3x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.hi,cm,high.eq,lm,d0x1,g0x0,h.q.he.1,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.he.1,h.q.hi,d0x1,high.eq,g0x0,cm,lm,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,high.eq,ie,bone,g0x0,lm,d1x1,high.w2,h.q.he.1,av,h.q.hL,y7,d2x1,d3x1,h.q.hi,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,h.q.hi,d0x1,h.q.he.1,g0x0,cm,ie,d0x0,ut,h.q.hL,y7,d1x1,high.w2,d2x1,bzero,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.q.hL,y7,d2x1,high.eq,d3x1,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,h.q.he.1,ie,high.eq,g0x0,bone,d1x1,high.w2,lm,av,h.q.hL,wax1,d2x1,d3x1,h.q.hi,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,ie,d0x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d0x0,ut,h.q.hL,wax1,d1x1,d2x1,bzero,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,h.q.hi,cm,h.q.ha,g0x0,lm,d0x1,d1x0,d0x0,ut,h.q.hL,wax1,d2x1,high.eq,d3x1,bzero,ge8]
      ·exfalso;linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.q.hi,cm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,d0x0,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,ie,bone,un,d0x1,y,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hi,h.pay.floor,h.q.he.1,lm,high.w2,ie,g0x0,bone,av,h.q.hL,y,y2,y3,high.eq,d0x0]
    ·linarith only[d1x3,h.q.hi,g0x1,h.q.he.1,high.eq,d1x1,g0x0,ie,d1x0,ut,h.q.hL,y,y2,high.w2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,high.w2,h.q.hi,ie,h.q.he.2,d1x0,ut,h.q.hL,y,y2,high.eq,y3,bzero,d0x0]
    ·linarith only[d1x3,lm,h.q.hi,high.eq,d1x1,g0x0,g0x1,ie,h.q.he.1,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.he.1,d1x1,ie,high.eq,g0x0,h.q.hi,lm,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.he.1,d0x0,h.q.hi,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,g0x0,bone,h.so,d0x1,y,y2,y3,bzero,h.q.ha]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,ie,high.eq,h.pay.floor,h.q.he.1,cm,high.w2,av,bone,h.q.hL,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,ie,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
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
private theorem CJet73x10geFarG128Boost73psidx301a0n0Floor {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G128Boost73psidx301a0n0Floor:JRulesB72 .d .psi 128 ⟨4380759006037805925190656,3725538405855895378951936,-4393844880418191679968768,1092831966709782497502136,2474708590331172504558664,-3567540557040955002060800,-546690805664305103535688,0,72733034972305213339531,0,83906193137450379509760,-586903131407931525861632,-1558885940592790902596528,108482316327304346280286,154997963412946725009458,23346259512036255381180,0⟩ 136672701416076275883922 24409549954218790555812:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[d2x0,z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.q.hv.1,h.cz,z0x1,z0x2,d0x3,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,h.cz,z0x1,z0x2,d0x3,d1x3,d2x0]
    ·linarith only[bone,z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.q.hv.1,z0x1,z0x2,d0x3,d1x4,bzero,d1x3]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[bone,z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.q.hv.1,z0x1,z0x2,d0x4,d1x3,bzero,d0x3]
    ·linarith only[bone,z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.q.hv.1,z0x1,z0x2,d0x4,d1x4,bzero,d0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,d2x1,d3x1,h.bi,z0x0]
      ·linarith only[d3x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,d0x1,h.q.hL,h.q.hX,d2x1,d3x2,h.bi,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d2x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,d0x1,h.q.hL,h.q.hX,d2x2,d3x1,h.bi,z0x0]
      ·linarith only[d2x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,d0x1,h.q.hL,h.q.hX,d2x2,d3x2,h.bi,z0x0]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x1,hz.hw,d2x0,az,av,h.q.hc,h.bi,d3x1,erz,h.q.hv.1,h.q.hr,h.cz,h.q.hL,h.q.hX,d1x1,bone,d4x1,z0x0]
       ·linarith only[d4x1,hz.hw,d2x0,az,av,h.q.hc,h.bi,d3x1,erz,h.q.hv.1,h.q.hr,d2x1,h.q.hL,h.q.hX,d1x1,bone,d4x2,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d0x0,h.limit,ez,ezr,d2x0,h.q.hc,h.bi,d2x1,un,re,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hi,d3x1,bzero,z0x0]
      ·linarith only[d3x1,h.limit,ez,ezr,d2x0,h.q.hc,h.bi,d2x1,un,re,d0x0,h.q.hL,h.q.hX,d1x1,h.q.hi,d3x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d2x1]
       ·linarith only[d2x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d2x2,d2x0,un,h.cz,h.q.hL,h.q.hX,d1x1,d4x0,d3x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,un,erz,h.q.hc,h.bi,ezr,h.limit,h.q.hv.2,d2x0,h.q.hr,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,d2x0,h.q.hc,h.bi,erz,h.q.he.1,d2x2,ut,h.cz,h.q.hL,h.q.hX,d1x1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hr,d2x0,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,d2x0,h.limit,erz,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.q.hL,h.q.hX,d1x1,ezr,d3x1,bzero,z0x0]
      ·linarith only[d3x1,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d2x0,ut,d2x3,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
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
         ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d6x0,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d3x1,bzero,z0x0]
         ·linarith only[d2x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d3x1,bzero,z0x0]
         ·linarith only[d2x3,d6x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d3x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d2x3,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d3x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,h.bi,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x0,erz,ez,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
        ·linarith only[h.limit,d5x1,ut,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,ez,d3x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,d2x3,h.q.hc,h.bi,d2x0,h.q.hv.2,erz,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.hv.2,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,ez,erz,h.q.hc,h.bi,h.q.hi,d2x0,un,re,h.cz,h.q.hL,h.q.hX,d1x1,ezr,d3x1,bzero,z0x0]
      ·linarith only[d3x1,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d2x0,un,re,d2x3,h.q.hL,h.q.hX,d1x1,h.limit,d3x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,d2x2,ez,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
      ·linarith only[d3x1,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,d2x2,ez,d2x0,ut,d2x3,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x2,bzero,z0x0]
     ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d2x3,h.q.hr,d2x0,h.q.he.1,h.q.hc,h.bi,hz.hw,d3x0,ut,erz,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d4x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.he.1,d4x1,bzero,z0x0]
       ·linarith only[d4x1,h.q.hv.1,ez,h.q.hc,h.bi,h.q.hr,d3x0,erz,d2x0,ut,h.limit,h.q.hL,h.q.hX,d1x1,h.q.he.1,d4x2,bzero,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d3x1,erz,d3x0,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d4x1,bzero,z0x0]
        ·linarith only[d5x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
       ·linarith only[d4x1,d3x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,d2x0,h.q.hv.1,h.q.hL,h.q.hX,d1x1,h.q.hv.2,d4x2,bzero,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x3,d3x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
       ·linarith only[d4x1,d3x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d2x0,ut,d2x3,h.q.hL,h.q.hX,d1x1,h.q.hv.2,d4x2,bzero,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d2x3,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d4x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.1,d4x1,bzero,z0x0]
       ·linarith only[d4x1,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,d2x0,ut,d3x0,h.q.hL,h.q.hX,d1x1,h.q.hv.1,d4x2,bzero,z0x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d2x3,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d4x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.1,d4x1,bzero,z0x0]
       ·linarith only[d4x1,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,d2x0,ut,d3x0,h.q.hL,h.q.hX,d1x1,h.q.hv.1,d4x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d2x3,h.q.hr,d2x0,h.q.he.1,h.q.hc,h.bi,hz.hw,d4x0,ut,erz,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.he.1,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d2x3,d4x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.2,d3x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d2x3,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d2x3,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,d3x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hr,hz.hw,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.1,d3x1,bzero,z0x0]
      ·linarith only[d3x1,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,un,h.q.he.2,d2x3,h.q.hL,h.q.hX,d1x1,h.limit,d3x2,bzero,z0x0]
    ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[d1x1,h.q.hr,ez,az,hz.hw,h.q.hc,h.bi,erz,h.q.hv.1,bone,d0x0,h.q.hL,h.q.hX,d1x2,ezr,d2x1,bzero,z0x0]
     ·linarith only[d1x1,h.q.hr,ez,az,hz.hw,h.q.hc,h.bi,erz,h.q.hv.1,bone,d0x0,h.q.hL,h.q.hX,d1x2,ezr,d2x2,bzero,z0x0]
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
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,d2x1,d3x1,h.bi,z0x0]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d2x1,hz.hw,bone,az,av,h.q.hc,h.bi,d3x1,erz,d2x0,h.q.hr,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.1,d4x1,z0x0]
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.limit,ez,ezr,d2x0,h.q.hc,h.bi,d2x1,un,re,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hi,d3x1,bzero,z0x0]
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d2x0,un,re,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,d2x2,ez,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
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
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,h.bi,bone,d1x1,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,d2x1,d3x1,erz,z0x0]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d2x1,hz.hw,d2x0,az,h.q.hv.1,h.q.hc,h.bi,d3x1,erz,h.q.hr,av,h.cz,h.q.hL,h.q.hX,d1x1,bone,d4x1,z0x0]
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.limit,ez,ezr,d2x0,h.q.hc,h.bi,d2x1,un,re,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hi,d3x1,bzero,z0x0]
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d2x0,un,re,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,d2x2,ez,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
  ·rcases cashZ with d0x0|d0x0|⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|d0x0
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d1x1,d1x2,kz,d2x2,bzero,z0x0]
     ·linarith only[d0x0,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d1x1,d1x2,kz,d2x2,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d2x1,d1x2,kz,d2x2,bzero,z0x0]
     ·linarith only[d0x0,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,d1x2,kz,d2x2,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
        ·exfalso;linarith only[kwz,d5x0,h.q.hv.1,ez,d1x0]
        ·rcases splitMultiple53 hb0 (by decide) (-3) with d6x0|d6x0
         ·linarith only[h.q.he.2,d0x0,ut,h.q.hc,h.bi,h.q.hi,h.q.hK,h.pay.pos,d4x0,d3x0,kwz,h.q.hL,h.q.hX,d1x1,d2x1,bzero,d6x0]
         ·rcases h.zeros60 with ⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
          ·exfalso;linarith only[d7x0,d4x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·rcases step53 r (64) with d9x0|d9x0
            ·linarith only[d4x0,d9x0,d0x0,d3x0,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.q.hK,ut,d5x0,h.q.hL,h.q.hX,d1x1,d2x1,bzero]
            ·linarith only[d3x0,h.q.he.2,d0x0,ay,h.q.hc,h.bi,d7x1,h.q.hi,h.pay.pos,d4x0,ut,d9x0,h.q.hL,h.q.hX,d1x1,d8x0,d2x1,bzero,d6x0]
           ·rcases step53 k (0) with d9x0|d9x0
            ·linarith only[h.so,d9x0,d0x0,h.q.hv.1,h.q.hc,h.b0,d5x0,ez,h.pay.pos,d4x0,ut,h.q.hL,h.q.hX,d1x1,d2x1,bzero,d6x0]
            ·linarith only[d3x0,ez,d0x0,h.q.hi,h.q.hc,h.bi,d9x0,h.pay.pos,d4x0,ut,d5x0,h.q.hL,h.q.hX,d1x1,d2x1,bzero]
          ·linarith only[ez,h.q.hi,h.so,d0x0,h.q.hc,h.b0,d7x2,h.pay.floor,d4x0,ut,d7x1,h.q.hL,h.q.hX,d1x1,h.q.he.2,d2x1,bzero,d1x0]
          ·linarith only[d7x3,ez,h.so,d0x0,h.q.hc,h.b0,d7x2,h.q.hi,d4x0,ut,d7x1,h.q.hL,h.q.hX,d1x1,h.q.he.2,d2x1,bzero,d1x0]
          ·linarith only[ez,h.q.hi,h.so,d0x0,h.q.hc,h.b0,d7x2,h.pay.floor,d4x0,ut,d7x1,h.q.hL,h.q.hX,d1x1,h.q.he.2,d2x1,bzero,d1x0]
          ·linarith only[h.q.he.2,d3x0,h.so,d0x0,h.q.hc,h.b0,d7x3,d7x2,d4x0,ut,d7x1,h.q.hL,h.q.hX,d1x1,h.q.hi,d2x1,bzero,d1x0]
          ·linarith only[h.q.he.2,ez,h.so,d0x0,h.q.hc,h.b0,d7x3,d7x2,d4x0,ut,d7x1,h.q.hL,h.q.hX,d1x1,h.q.hi,d2x1,bzero,d1x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (31) with d6x0|d6x0
         ·exfalso;linarith only[kwz,h.q.hv.1,d6x0,ez,d1x0]
         ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
          ·exfalso;linarith only[d4x0,d5x0,d7x0]
          ·linarith only[d7x0,un,h.q.hK,d0x0,d3x0,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,d6x0,h.q.hL,h.q.hX,d1x1,h.q.he.2,d2x1]
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exfalso;linarith only[d4x0,d6x0]
         ·rcases splitGap53 h.q.hp (by decide) (31) with d7x0|d7x0
          ·exfalso;linarith only[kwz,h.q.hv.1,ez,d7x0,d1x0]
          ·linarith only[h.q.he.2,d6x1,d7x0,d0x0,h.q.hi,h.q.hc,h.bi,d5x4,bone,av,d3x0,h.q.hL,h.q.hX,d1x1,d5x0,d2x1,bzero,d1x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,ez,d0x0,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,uv,d3x4,h.q.hL,h.q.hX,d1x1,d3x0,d2x1,bzero,d1x0]
       ·linarith only[uv,ez,d0x0,h.q.hi,h.q.hc,h.bi,kz,d4x1,h.pay.pos,d3x0,d3x4,h.q.hL,h.q.hX,d1x1,d2x1,bzero,d1x0]
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d1x1,kz,d2x1,bzero,d0x0]
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.he.2,kwz,bone,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,um,d0x0,bzero,d0x1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d2x4,ez,kwz,h.q.hi,h.q.hc,h.bi,kz,h.pay.pos,uv,h.cz,h.q.hL,h.q.hX,d1x1,d2x0,d0x0,bzero,d0x1]
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,d1x1,d1x2,kz,z0x0,bzero,d0x1]
    ·linarith only[d1x1,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,d1x2,kz,z0x0,bzero,d0x1]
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
   ·rcases CJet73x10geFarG128Boost73psidx301a0n0Floor more with d1x0|d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.so,d1x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.bi,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,jetCost,bzero,hg]
     ·linarith only[h.so,z0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.bi,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x2,jetCost,bzero,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,h.so,d0x0,h.q.hi,h.q.hv.2,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,av,jetCost,bzero,hg]
     ·linarith only[h.so,z0x0,h.q.he.2,d0x0,h.q.hi,h.q.hv.2,h.q.hc,h.bi,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x2,jetCost,bzero,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.so,d1x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.bi,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,jetCost,bzero,hg]
     ·linarith only[h.so,z0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.bi,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x2,jetCost,bzero,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,d1x1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,h.q.he.2,h.q.hi,h.q.hc,h.bi,hg,h.q.hv.2,uv,bone,h.cz,d1x1,h.q.hX,d2x2,jetCost,bzero,d1x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.pos,h.so,d0x0,h.q.he.2,h.q.hi,h.q.hc,h.bi,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,jetCost,bzero,z0x1]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·rcases step53 k (64) with d7x0|d7x0
          ·linarith only[h.pay.pos,her,cm,d7x0,z0x0,ef,h.b0,h.q.hv.1,d4x0,d5x0,d6x0,h.cz,d1x1,h.q.hX,d2x2,jetCost,bzero,h.so]
          ·linarith only[h.pay.pos,her,d3x0,d7x0,h.q.hi,d4x0,h.bi,d5x0,cm,h.q.he.2,d6x0,h.cz,d1x1,h.q.hX,d2x2,jetCost,bzero,d1x0]
         ·linarith only[d6x0,her,d3x0,ef,h.q.hi,d4x0,h.bi,cm,bone,un,h.pay.pos,h.cz,d1x1,h.q.hX,d2x2,h.q.he.2,jetCost,z0x0]
        ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
         ·exfalso;linarith only[d6x0,d0x0,hw,d5x2,hg,h.q.he.2]
         ·linarith only[cm,h.so,d3x0,h.q.he.2,d6x0,d4x0,h.bi,h.q.hi,bone,um,h.cz,d1x1,h.q.hX,d2x2,h.pay.pos,jetCost,bzero,d1x0]
       ·linarith only[d4x0,h.so,h.q.hv.1,h.q.hi,d4x1,h.pay.pos,h.q.ha,h.b0,h.q.he.2,d0x0,av,bone,h.cz,d1x1,h.q.hX,d2x2,jetCost,bzero,d1x0]
       ·linarith only[d0x0,d4x1,h.q.he.2,h.q.hv.1,d1x0,h.so,h.b0,av,h.q.hi,h.pay.pos,bone,un,h.cz,d1x1,h.q.hX,d2x2,jetCost,bzero,d4x0]
       ·linarith only[h.q.hv.1,d1x0,h.q.he.2,h.q.ha,d4x1,d0x0,h.b0,h.so,h.q.hi,h.pay.pos,av,bone,h.cz,d1x1,h.q.hX,d2x2,jetCost,bzero,d4x0]
      ·rcases step53 r (129) with d4x0|d4x0
       ·exfalso;linarith only[d0x0,d3x3,d3x1,hg,d4x0,d1x0]
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
         ·exfalso;linarith only[d6x0,h.q.he.2,d4x0]
         ·linarith only[h.q.he.2,cm,h.pay.pos,ie,h.so,d5x0,h.bi,d6x0,h.q.hi,uv,d3x4,h.cz,d1x1,h.q.hX,d2x2,jetCost,bzero,d1x0]
        ·linarith only[d5x0,h.so,ut,h.q.hi,d5x1,h.q.he.2,d3x1,h.b0,h.pay.pos,d0x0,uv,d3x4,h.cz,d1x1,h.q.hX,d2x2,jetCost,bzero,d1x0]
        ·linarith only[d0x0,d5x1,ut,d3x1,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,d3x4,h.cz,d1x1,h.q.hX,d2x2,jetCost,bzero,d5x0]
        ·linarith only[d1x0,h.so,h.q.he.2,h.q.hi,d5x1,d0x0,h.b0,av,d3x1,h.pay.pos,d3x4,ut,h.cz,d1x1,h.q.hX,d2x2,jetCost,bzero,d5x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.floor,d0x0,av,ie,h.q.hi,hw,h.bi,her,cm,h.q.he.2,bone,un,h.cz,h.q.hL,h.q.hX,d2x1,jetCost,bzero,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,h.q.he.2,av,h.q.hi,h.q.hc,h.bi,d0x0,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,h.q.hX,d1x1,jetCost,bzero,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[h.pay.floor,d0x0,av,ie,her,h.q.he.2,h.bi,hw,cm,h.q.hi,bone,un,h.cz,h.q.hL,h.q.hX,d1x1,jetCost,bzero,z0x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,h.q.he.2,av,h.q.hi,h.q.hc,h.bi,d0x0,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,h.q.hX,d1x1,jetCost,bzero,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[z0x0,h.pay.floor,ie,bone,hw,her,h.q.he.2,h.bi,av,cm,d0x0,h.q.hi,un,h.cz,h.q.hL,h.q.hX,d1x1,jetCost,bzero]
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
     obtain ⟨d4x0,d4x1⟩:=jetCell
     linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax0,hX,d3x1,lmu,hg,bzero,d4x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,uv,bone,h.cz,wax0,hX,d4x1,lmu,hg,bzero,d5x1]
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
     linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax0,d4x3,d3x3,xmu,hg,bzero,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,uv,bone,h.cz,wax0,d5x3,d4x3,xmu,hg,bzero,wax1]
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
     linarith only[hk,h.q.hi,h.so,h.q.ha,wax0,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d0x0,xmu,d3x3,lmu,hg,bzero]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=mixCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,uv,bone,h.cz,d4x3,d0x0,xmu,d5x3,lmu,hg,bzero]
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
     linarith only[hk,h.q.hi,h.so,rv,d0x0,g0x0,h.b0,h.q.he.2,un,h.pay.pos,av,bone,h.cz,re,d4x2,d3x2,xmu,lmu,cm,bzero]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hi,d5x0,d0x0,g0x0,h.bi,h.q.he.2,h.pay.pos,bone,h.cz,wax1,d4x2,d3x2,wax0,d6x0,um,cm,bzero]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
       ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
        ·rcases step53 k (0) with d11x0|d11x0
         ·rcases step53 i (0) with d12x0|d12x0
          ·linarith only[hk,re,h.q.hv.1,d10x0,h.b0,g0x0,d12x0,h.so,h.pay.pos,d9x0,h.cz,wax1,d4x2,d3x2,wax0,d11x0,cm,bzero]
          ·linarith only[h.so,re,d10x0,ie,g0x0,h.bi,hk,h.pay.pos,d9x0,h.cz,wax1,d4x2,d3x2,wax0,d12x0,h.q.he.2,cm,bzero]
         ·linarith only[hk,d5x0,g0x0,h.bi,h.q.hi,h.pay.pos,h.q.he.2,d9x0,h.cz,wax1,d4x2,d3x2,wax0,d11x0,d10x0,cm,ue,bzero]
        ·rcases h.fix with d11x0|⟨d11x0,d11x1,d11x2⟩
         ·exfalso;linarith only[d10x1,d11x0]
         ·rcases h.cash67 with d12x0|⟨d12x0,d12x1⟩
          ·exfalso;linarith only[d10x1,d12x0]
          ·linarith only[d10x1,h.q.he.2,d10x4,d11x2,g0x0,h.bi,uv,d12x1,ur,hk,h.cz,wax1,d4x2,d3x2,wax0,d10x2,d9x0,cm,bzero]
       ·linarith only[re,d5x0,hk,g0x0,h.bi,h.so,h.q.hi,h.pay.pos,bone,un,h.cz,wax1,d4x2,d3x2,wax0,d9x0,h.q.he.2,cm]
     ·have vr:=hv d5x0
      rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,g0x0,h.bi,h.q.hi,h.q.he.2,h.pay.pos,uv,d5x4,h.cz,wax1,d4x2,d3x2,wax0,d6x0,cm,bzero]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
       ·exfalso;linarith only[vr,h.q.he.2,d9x0]
       ·linarith only[d9x0,ie,h.q.hi,g0x0,h.bi,h.so,h.pay.pos,uv,d5x4,h.cz,wax1,d4x2,d3x2,wax0,hk,h.q.he.2,cm,bzero]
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
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hv.1,h.b0,h.q.he.2,cm,h.pay.pos,av,bone,h.cz,y2,hX,hL,lmu3,y3,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,rv,d0x0,h.so,h.b0,un,h.q.he.2,h.q.hi,bone,h.cz,y2,h.pay.pos,re,xmu3,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·linarith only[cm,hk,d0x0,h.q.hv.1,d2x0,h.so,h.b0,un,h.q.he.2,h.q.hi,bone,h.cz,xmu3,h.pay.pos,lmu2,y2,av,y3,lmu3,bzero,g0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.bi,cm,h.pay.pos,uv,bone,h.cz,y2,d1x0,xmu3,lmu3,y3,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·linarith only[d1x0,h.q.hi,lmu2,h.q.ha,d2x0,h.q.hv.1,h.b0,h.q.he.2,cm,h.pay.pos,av,bone,h.cz,h.so,xmu2,y2,y3,hk,bzero,g0x0]
     ·linarith only[h.so,d1x0,h.q.hi,xmu3,h.q.he.2,h.bi,cm,h.pay.pos,uv,bone,h.cz,d1x1,hk,rv,y2,ue,y3,d2x0,bzero,g0x0]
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
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases step53 r (127) with d4x0|d4x0
      ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,d4x0,high.eq,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
       ·exfalso;linarith only[d5x0,h.q.he.2,d4x0]
       ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,d5x0,hw,h.q.hv.2,wax0]
     ·rcases step53 r (127) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,high.eq,h.so,d4x0,wax0]
      ·linarith only[d3x0,h.b0,bone,un,cm,d4x0,g0x0,h.q.he.2,h.q.hv.1,h.pay.pos,hw,h.cz,wax1,h.q.hX,d0x2,d1x2,h.so,wax0]
    ·exfalso;linarith only[h.b0,h.q.hv.1,h.so,d2x2,hg,h.q.hv.2,high.eq,hw,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=jetCell
    obtain ⟨d1x0,d1x1⟩:=mixCell
    rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases step53 r (115) with d4x0|d4x0
      ·rcases step53 i (0) with d5x0|d5x0
       ·exfalso;linarith only[high.eq,h.q.hv.1,d5x0,h.q.ha,h.so,h.b0,d4x0,hg,wax0]
       ·rcases step53 r (114) with d6x0|d6x0
        ·exfalso;linarith only[high.eq,h.q.hv.1,h.b0,h.q.ha,h.so,h.q.hv.2,d6x0,hg,wax0]
        ·linarith only[h.pay.pos,d5x0,h.so,h.q.hv.2,la,g0x0,d6x0,wax0,d2x0,cm,high.eq,d3x0,h.cz,h.q.hL,h.q.hX,d1x1,h.q.he.2,bzero,d0x1]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.pay.pos,d4x0,h.q.hi,d3x0,h.q.he.2,g0x0,h.bi,d5x0,wax0,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,h.so,cm,bzero,d0x1]
       ·rcases step53 r (116) with d6x0|d6x0
        ·exfalso;linarith only[d5x3,d6x0,wax0,d5x1,hg,high.eq]
        ·linarith only[cm,d6x0,h.q.hi,uv,h.pay.pos,h.q.he.2,g0x0,h.bi,wax0,high.eq,d3x0,h.cz,h.q.hL,h.q.hX,d1x1,d5x1,ie,bzero,d0x1]
     ·linarith only[d3x0,high.eq,bone,h.q.hv.1,la,h.q.hi,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.he.2,h.cz,h.q.hL,h.q.hX,d1x1,wax0,av,d0x1]
    ·linarith only[h.q.he.2,high.eq,h.so,d2x2,h.q.hi,h.q.hc,h.pay.pos,hg,uv,bone,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d1x1,h.b0,wax0,bzero,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,la,h.q.hi,h.q.hc,h.q.he.2,h.pay.pos,d0x3,av,bone,h.q.hv.1,h.cz,wax1,wax2,d1x3,hg,bzero,wax0]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (44) with d4x0|d4x0
      ·linarith only[la,h.q.hv.1,h.q.he.2,h.q.hv.2,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d4x0,av,d3x0,h.cz,h.q.hL,wax1,d1x2,d2x2,bzero,wax0]
      ·linarith only[hg,high.eq,d4x0,h.q.he.2,av,la,h.q.hc,h.q.hi,h.b0,h.pay.pos,d3x0,d0x0,h.cz,h.q.hL,wax1,d1x2,d2x2,bzero,wax0]
     ·linarith only[h.q.hv.1,h.q.hi,bone,la,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d3x0,un,h.q.he.2,h.cz,h.q.hL,wax1,d1x2,d2x2,av,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2⟩:=jetCell
     linarith only[uv,h.so,h.pay.pos,h.q.hi,d0x2,high.eq,h.q.hc,hg,h.q.he.2,bone,h.q.hv.1,h.cz,h.q.hL,wax1,d1x2,h.b0,d2x2,bzero,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x1,cm,high.eq,h.q.he.2,bone,g0x0,h.bi,lm,d1x1,high.w2,d0x0,h.cz,wax1,h.q.hX,d2x2,uv,d3x2,av,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     rcases step53 p (373) with d3x0|d3x0
     ·linarith only[d0x3,h.q.hv.1,d0x1,h.q.he.2,high.eq,g0x0,h.bi,cm,ie,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,d3x0,d2x2,bzero,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[d0x3,av,lm,d4x0,high.eq,g0x0,d5x0,cm,d3x0,d0x2,d0x0,un,h.cz,wax1,h.q.hX,d1x2,d2x2,bzero,wax0]
       ·linarith only[lm,h.bi,h.q.hv.2,d5x0,h.q.ha,high.eq,g0x0,cm,d3x0,h.q.he.2,av,d0x0,h.cz,wax1,h.q.hX,d1x2,d2x2,bzero,wax0]
      ·linarith only[d0x3,d4x0,cm,high.eq,high.w2,h.q.hv.2,g0x0,h.bi,h.q.he.2,uv,d0x0,h.cz,wax1,h.q.hX,d1x2,d4x1,d2x2,bzero,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,h.cz,wax1,h.q.hX,d2x2,high.eq,d3x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.bi,h.q.he.2,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,ie,d2x2,bzero,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.he.2,h.q.hv.1,d0x1,high.eq,g0x0,h.bi,cm,lm,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,ie,d2x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,high.eq,h.q.he.2,bone,g0x0,h.bi,lm,d1x1,high.w2,d0x0,h.cz,h.q.hL,h.q.hX,d2x1,uv,d3x1,av,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,d0x1,h.q.he.2,d0x2,g0x0,h.bi,cm,h.q.hv.1,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,high.w2,d2x1,bzero,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,high.eq,d3x1,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,h.bi,d0x1,cm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,d2x1,bzero,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.2,g0x0,h.bi,high.eq,lm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,d2x1,bzero,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,d0x0,h.q.he.2,high.eq,g0x0,h.bi,bone,d1x1,high.w2,lm,h.cz,h.q.hL,h.q.hX,d2x1,uv,d3x1,av,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,high.w2,d0x1,h.q.he.2,d0x2,g0x0,h.bi,cm,h.q.hv.1,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,d2x1,bzero,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,h.q.he.2,cm,h.q.ha,g0x0,h.bi,lm,d0x1,d1x0,d0x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,high.eq,d3x1,bzero,ge8]
      ·exfalso;linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,lm,h.q.he.2,high.eq,d0x1,g0x0,h.bi,h.q.hv.1,cm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,d2x1,bzero,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.2,g0x0,h.bi,high.eq,lm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,d2x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,high.eq,la,g0x1,h.q.hi,d0x0,h.b0,h.q.he.2,h.so,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,la,h.b0,h.pay.pos,g0x0,h.q.he.2,bone,h.q.hv.1,h.cz,d0x1,h.q.hX,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hv.2,d1x0,h.q.hv.1,lm,high.w2,h.bi,h.q.he.2,g0x0,bone,av,h.cz,h.q.hL,h.q.hX,y2,y3,high.eq,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.he.2,d2x0,g0x0,lm,h.q.ha]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·linarith only[d1x3,high.eq,g0x1,lm,d4x0,av,h.bi,d1x1,g0x0,d2x0,d1x0,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d0x0]
       ·rcases step53 p (158) with d5x0|d5x0
        ·linarith only[d1x3,high.eq,h.q.hv.1,g0x1,h.q.he.2,h.q.hv.2,h.bi,d1x1,g0x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,d5x0,y3,bzero,d0x0]
        ·rcases step53 b (0) with d6x0|d6x0
         ·linarith only[d1x3,high.eq,d1x2,d5x0,g0x0,d3x0,d6x0,d4x0,d1x1,g0x1,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d0x0]
         ·linarith only[d0x0,high.eq,d5x0,d6x0,h.bi,d3x0,g0x0,d4x0,h.q.he.2,g0x1,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d1x1]
      ·linarith only[d1x3,high.w2,g0x1,h.q.he.2,high.eq,d3x0,h.bi,h.q.hv.2,g0x0,uv,d1x0,h.cz,h.q.hL,h.q.hX,y2,d3x1,y3,bzero,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (181) with d5x0|d5x0
        ·exfalso;linarith only[g0x0,d1x1,d4x0,high.eq,lm,d2x0,d5x0,d0x0]
        ·linarith only[d1x3,g0x1,high.eq,h.q.ha,d5x0,h.q.hi,h.bi,d2x0,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,g0x0,y3,bzero,lm]
       ·exfalso;linarith only[d4x0,h.q.he.2,d1x1,d2x0]
      ·exfalso;linarith only[h.bi,h.q.he.2,d1x1,d2x0,d3x0]
     ·exfalso;linarith only[d2x0,d1x2,h.q.hi,h.q.he.2,high.w2,d2x1]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,d1x1,g0x0,h.bi,g0x1,ie,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.he.2,d1x1,ie,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,la,d0x0,h.q.hi,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,la,high.eq,lm,h.b0,h.q.he.2,g0x0,bone,h.so,h.cz,d0x1,d0x2,y2,y3,bzero,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hv.1,lm,h.q.he.2,bone,h.pay.floor,h.bi,av,cm,high.w2,high.eq,h.q.hv.2,h.cz,h.q.hL,h.q.hX,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,g0x1,lm,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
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
private theorem CJet73x16geFarG256Psi73psidx319a0n0T {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G256Psi73psidx319a0n0T:JRulesB72 .d .psi 256 ⟨2076800598971620864,2076800598971620864,-3830590261048227840,553852982474757240,1412522862919091080,-1966375845393848320,-314857838721994632,0,50583118173392619,2961879439851475968,45731795669346304,-497751797228813824,-862373827709977176,48035530221416206,82547668791181578,19965464820752972,0⟩ 78714459680498658 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 256≤z ∨ 4*(k-r+w)≤ -3*256 ∨ (4*(k-r+w)= -2*256 ∧ 4*256≤yJ ∧ -4*256≤yW) ∨ (4*(k-r+w)= -256 ∧ 2*256≤yJ) ∨ 0≤4*(k-r+w):=by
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
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d1x0,h.cz,z0x1,z0x2,d0x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,h.cz,z0x1,z0x2,d0x3,d1x0]
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,d0x4,bzero,d0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,h.cz,h.q.hL,h.q.hX,d2x1,z0x0]
     ·linarith only[d2x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,d0x1,h.q.hL,h.q.hX,d2x2,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d1x1,hz.hw,bone,az,av,h.q.hc,d2x1,erz,d1x0,h.q.hr,h.cz,h.q.hL,h.q.hX,d3x1,h.q.he.1,z0x0]
      ·linarith only[d3x1,hz.hw,bone,az,av,h.q.hc,d2x1,erz,d1x0,h.q.hr,d1x1,h.q.hL,h.q.hX,d3x2,h.q.he.1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,d2x0,bzero,z0x0]
      ·linarith only[d3x1,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,d0x0,h.q.hL,h.q.hX,d3x2,d2x0,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
      ·linarith only[d3x1,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,d0x0,h.q.hL,h.q.hX,d3x2,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d3x0,d1x1]
      ·linarith only[d1x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d1x2,d1x0,un,h.cz,h.q.hL,h.q.hX,d2x1,d3x0,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d1x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,h.limit,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,d1x0,h.limit,d3x1,ezr,un,h.cz,h.q.hL,h.q.hX,d2x1,h.q.he.1,bzero,z0x0]
      ·linarith only[d3x0,ut,h.q.hv.1,ezr,d1x2,h.q.hc,erz,h.q.he.1,d1x0,h.cz,h.q.hL,h.q.hX,d2x1,h.q.hv.2,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,un,h.q.hc,h.q.he.1,h.q.hv.1,ezr,d1x0,h.cz,h.q.hL,h.q.hX,d2x1,erz,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,d1x0,h.cz,h.q.hL,h.q.hX,d2x1,ezr,bzero,z0x0]
     ·linarith only[d2x1,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,d1x3,h.q.hL,h.q.hX,d2x2,h.q.hr,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d1x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d5x0,d1x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d3x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,h.q.he.1,h.q.hr,h.q.hc,erz,h.limit,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d1x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,h.q.hX,d3x1,d6x0,bzero,z0x0]
         ·linarith only[h.limit,d6x1,h.q.hr,h.q.hv.2,h.q.hc,ezr,erz,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.q.he.1,bzero,z0x0]
        ·linarith only[d1x3,d5x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,d1x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d3x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,d1x0,un,h.cz,h.q.hL,h.q.hX,d3x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.hv.2,h.q.hc,ezr,h.limit,h.q.he.1,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.q.hr,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,h.q.hX,d3x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.q.hr,bzero,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.2,erz,h.q.hc,d2x0,h.q.hi,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,re,bzero,z0x0]
      ·linarith only[d3x1,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,d1x3,h.q.hL,h.q.hX,d3x2,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
      ·linarith only[d3x1,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,d1x3,h.q.hL,h.q.hX,d3x2,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[d1x3,h.q.hv.2,ezr,erz,h.q.hc,d1x2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,h.q.hv.1,bzero,z0x0]
     ·linarith only[d2x1,h.q.hv.2,ezr,erz,h.q.hc,d1x2,d1x0,ut,d1x3,h.q.hL,h.q.hX,d2x2,h.q.hv.1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,d1x0,h.q.he.1,ezr,h.q.hc,hz.hw,d4x0,erz,h.q.hr,h.cz,h.q.hL,h.q.hX,d3x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,erz,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,erz,d4x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d1x0,un,h.cz,h.q.hL,h.q.hX,d3x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d1x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d3x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.q.hr,d2x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,d1x0,un,h.cz,h.q.hL,h.q.hX,d3x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,ezr,h.q.hc,d1x3,erz,d1x0,un,h.cz,h.q.hL,h.q.hX,d3x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.limit,h.q.he.1,h.q.hc,erz,h.q.hv.2,ezr,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,bzero,z0x0]
      ·linarith only[d3x1,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,d1x3,h.q.hL,h.q.hX,d3x2,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d1x1]
       ·linarith only[d1x3,h.q.hi,d2x0,ezr,h.q.hc,vr,d4x0,un,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d1x3,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hi,h.q.hc,d1x3,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
      ·linarith only[d3x1,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,d1x3,h.q.hL,h.q.hX,d3x2,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,d1x0,h.q.he.1,ezr,h.q.hc,erz,d4x0,h.q.hr,hz.hw,h.cz,h.q.hL,h.q.hX,d3x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,erz,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d1x3,d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,h.q.hX,d3x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d3x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d1x3,d4x0,ezr,h.q.hr,h.q.hc,erz,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.q.he.1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d1x3,d1x0,un,h.cz,h.q.hL,h.q.hX,d3x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,d2x0,h.q.hr,h.q.hc,erz,h.limit,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.q.he.1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,ezr,h.q.he.1,h.q.hr,h.q.hc,d1x3,erz,d1x0,un,h.cz,h.q.hL,h.q.hX,d3x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.limit,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,ezr,bzero,z0x0]
      ·linarith only[d3x1,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,d1x3,h.q.hL,h.q.hX,d3x2,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
      ·linarith only[d3x1,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,d1x3,h.q.hL,h.q.hX,d3x2,d2x1,bzero,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d0x1,hz.hw,h.q.hr,az,av,h.q.hc,bone,d1x1,h.q.he.1,d0x0,h.cz,h.q.hL,h.q.hX,d2x1,erz,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x1,hz.hw,d1x0,az,h.q.he.1,h.q.hc,d2x1,erz,h.q.hr,av,h.cz,h.q.hL,h.q.hX,d3x1,bone,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,d2x0,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,h.q.hr,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,h.q.hv.2,ezr,erz,h.q.hc,d1x2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,h.q.hv.1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d0x1,hz.hw,h.q.hr,az,av,h.q.hc,bone,d1x1,h.q.he.1,d0x0,h.cz,h.q.hL,h.q.hX,d2x1,erz,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x1,hz.hw,d1x0,az,h.q.he.1,h.q.hc,d2x1,erz,h.q.hr,av,h.cz,h.q.hL,h.q.hX,d3x1,bone,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,d2x0,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,h.q.hr,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,h.q.hv.2,ezr,erz,h.q.hc,d1x2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,h.q.hv.1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,h.q.hX,d3x1,d2x1,bzero,z0x0]
  ·rcases cashZ with d0x0|d0x0|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,h.q.he.2,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,bone,d1x0,h.q.hL,d2x1,d2x2,um,bzero,z0x0]
     ·linarith only[d0x0,h.q.he.2,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,bone,d1x0,h.q.hL,h.q.hX,d2x2,um,bzero,z0x0]
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exfalso;linarith only[kwz,d4x0,h.q.hv.1,ez,d2x0]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with d5x0|d5x0
        ·linarith only[h.q.he.2,d0x0,ut,h.q.hc,h.q.hi,h.q.hK,h.pay.pos,d3x0,d1x0,kwz,h.q.hL,h.q.hX,d2x1,bzero,d5x0]
        ·rcases h.zeros60 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·exfalso;linarith only[d6x0,d3x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·linarith only[d3x0,ay,d0x0,d1x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,d6x1,ut,d4x0,h.q.hL,h.q.hX,d2x1,d7x0,bzero,d5x0]
          ·rcases step53 k (0) with d8x0|d8x0
           ·linarith only[h.so,d8x0,d0x0,d1x0,h.q.hc,h.b0,d4x0,ez,h.pay.pos,d3x0,ut,h.q.hL,h.q.hX,d2x1,bzero,d5x0]
           ·linarith only[d1x0,ez,d0x0,h.q.hi,h.q.hc,d8x0,h.pay.pos,d3x0,ut,d4x0,h.q.hL,h.q.hX,d2x1,bzero]
         ·linarith only[ez,d1x0,h.so,d0x0,h.q.hc,h.b0,d6x2,h.pay.floor,d3x0,ut,d6x1,h.q.hL,h.q.hX,d2x1,h.q.he.2,bzero,d2x0]
         ·linarith only[d6x3,h.q.hi,h.so,d0x0,h.q.hc,h.b0,d6x2,d1x0,d3x0,ut,d6x1,h.q.hL,h.q.hX,d2x1,h.q.he.2,bzero,d2x0]
         ·linarith only[ez,d1x0,h.so,d0x0,h.q.hc,h.b0,d6x2,h.pay.floor,d3x0,ut,d6x1,h.q.hL,h.q.hX,d2x1,h.q.he.2,bzero,d2x0]
         ·linarith only[h.q.he.2,d1x0,h.so,d0x0,h.q.hc,h.b0,d6x3,d6x2,d3x0,ut,d6x1,h.q.hL,h.q.hX,d2x1,ez,bzero,d2x0]
         ·linarith only[h.q.he.2,h.q.hi,h.so,d0x0,h.q.hc,h.b0,d6x3,d6x2,d3x0,ut,d6x1,h.q.hL,h.q.hX,d2x1,ez,bzero,d2x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,d5x0,ez,d2x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d3x0,d4x0,d6x0]
         ·rcases splitMultiple53 hb0 (by decide) (-3) with d7x0|d7x0
          ·linarith only[d1x0,h.q.he.2,d0x0,h.q.hc,h.q.hi,d6x0,h.pay.pos,bone,kwz,h.q.hL,h.q.hX,d2x1,h.q.hK,un,d7x0]
          ·linarith only[d6x0,un,d0x0,d1x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,bone,d5x0,h.q.hL,h.q.hX,d2x1,h.q.he.2,d7x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d3x0,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (63) with d6x0|d6x0
         ·exfalso;linarith only[kwz,h.q.hv.1,ez,d6x0,d2x0]
         ·linarith only[h.q.he.2,d5x1,d6x0,d0x0,h.q.hi,h.q.hc,d4x4,bone,av,d1x0,h.q.hL,h.q.hX,d2x1,d4x0,bzero,d2x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_4 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,ez,kwz,h.q.hi,h.q.hc,kz,h.pay.pos,d1x4,d1x0,ut,h.q.hL,d2x1,d2x2,bzero,z0x0]
     ·linarith only[d0x0,ez,kwz,h.q.hi,h.q.hc,kz,h.pay.pos,d1x4,d1x0,ut,h.q.hL,h.q.hX,d2x2,bzero,z0x0]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,ut,ez,d0x0,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,d1x0,d1x4,h.q.hL,h.q.hX,d2x1,bzero,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·exfalso;linarith only[d1x0,d3x1,ve,d4x0,d2x0]
       ·linarith only[ez,ut,d0x0,h.q.hi,h.q.hc,d1x0,h.pay.pos,d1x4,d4x0,h.q.hL,h.q.hX,d2x1,bzero,kz]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[h.q.he.2,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,bone,d1x0,h.cz,h.q.hL,h.q.hX,d2x1,um,bzero,d0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_4 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[ut,ez,kwz,h.q.hi,h.q.hc,kz,h.pay.pos,d1x4,d1x0,h.cz,h.q.hL,h.q.hX,d2x1,bzero,d0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d0x2,uk,d0x0,bzero]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.2,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,bone,d1x0,h.cz,h.q.hL,d2x1,d2x2,um,z0x0,bzero]
     ·linarith only[d2x1,h.q.he.2,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,bone,d1x0,h.q.hL,h.q.hX,d2x2,um,z0x0,bzero]
     ·exfalso;linarith only[d0x0,d2x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_4 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[ut,ez,kwz,h.q.hi,h.q.hc,kz,h.pay.pos,d1x4,d1x0,h.cz,h.q.hL,d2x1,d2x2,z0x0,bzero]
     ·linarith only[d2x1,ez,kwz,h.q.hi,h.q.hc,kz,h.pay.pos,d1x4,d1x0,ut,h.q.hL,h.q.hX,d2x2,z0x0,bzero]
     ·exfalso;linarith only[d0x0,d2x0]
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
   ·rcases CJet73x16geFarG256Psi73psidx319a0n0T more with d1x0|d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,bzero,hg]
     ·linarith only[h.so,z0x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x2,bzero,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,h.so,d0x0,h.q.hi,av,h.q.hc,h.b0,ie,h.q.hv.2,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,bzero,hg]
     ·linarith only[h.so,z0x0,ie,d0x0,h.q.hi,h.q.hv.2,h.q.hc,h.b0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x2,bzero,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.so,d1x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,bzero,hg]
     ·linarith only[h.so,z0x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x2,bzero,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d1x1,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d1x2,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d1x2,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d1x2,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,bone,h.cz,d1x1,h.q.hX,d2x2,bzero,d1x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,bzero,z0x1]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[h.pay.pos,h.so,d0x0,av,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,d3x0,un,h.cz,d1x1,h.q.hX,d2x2,bzero,d1x0]
      ·linarith only[d3x0,h.so,d0x0,bone,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,un,h.pay.pos,h.cz,d1x1,h.q.hX,d2x2,av,d1x0]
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
     linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,h.cz,wax0,hX,d3x1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,wax0,hX,d4x1,lmu,bzero,hg]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      exfalso;linarith only[d1x1,wax0,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,h.cz,wax0,hg,d3x3,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,wax0,hg,d4x3,xmu,bzero,wax1]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exfalso;linarith only[d1x1,wax0,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.hi,wax0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,h.cz,hg,d0x0,xmu,d3x3,lmu,bzero]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,hg,d0x0,xmu,d4x3,lmu,bzero]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exfalso;linarith only[d1x1,wax0,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     linarith only[hk,re,h.so,h.q.hi,d0x0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,h.cz,rv,cm,d3x2,xmu,lmu,bzero]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
      ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,g0x0,h.q.hr,h.q.hi,h.pay.pos,d6x0,h.cz,wax1,d3x2,wax0,ur,cm,bzero]
      ·linarith only[hk,h.q.hs,h.q.he.1,d6x0,d5x0,g0x0,h.q.hi,h.pay.pos,bone,un,h.cz,wax1,d3x2,wax0,h.q.hr,cm]
     ·have vr:=hv d5x0
      linarith only[h.so,hk,g0x0,h.b0,h.q.hi,ie,h.pay.pos,uv,d5x4,h.cz,wax1,d3x2,wax0,rv,d5x0,cm,bzero]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,av,h.b0,ie,cm,h.pay.pos,bone,un,h.cz,y2,hX,hL,lmu3,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.he.1,d0x0,h.so,h.b0,un,ie,h.q.hi,bone,h.cz,y2,h.pay.pos,rv,xmu3,av,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·linarith only[cm,hk,d0x0,h.q.he.1,d2x0,h.so,h.b0,un,ie,h.q.hi,bone,h.cz,xmu3,h.pay.pos,lmu2,y2,av,lmu3,bzero,g0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,h.cz,y2,d1x0,xmu3,lmu3,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·linarith only[d1x0,h.q.he.1,lmu2,h.q.hi,d2x0,av,h.b0,ie,cm,h.pay.pos,bone,un,h.cz,h.so,xmu2,y2,hk,bzero,g0x0]
     ·linarith only[h.so,d1x0,h.q.hi,xmu3,ie,h.b0,cm,h.pay.pos,uv,bone,h.cz,d1x1,hk,rv,y2,ur,d2x0,bzero,g0x0]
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
  ·have fresh73:4*(k-r+w)≤2*256 ∨ 4*(k-r+w)=3*256 ∧ -3*256≤yW ∨ 4*256≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,av,h.q.hv.1,bone,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,d0x2,bzero,wax0]
   ·rcases fresh73 with d0x0|⟨d0x0,d0x1⟩|d0x0
    ·exfalso;linarith only[d0x0,wax0]
    ·linarith only[ie,high.eq,av,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,h.pay.pos,hg,bone,un,h.cz,h.q.hL,h.q.hX,d0x1,bzero,wax0]
    ·exfalso;linarith only[wax0,d0x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,av,bone,un,h.cz,wax1,wax2,d1x3,hg,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (89) with d2x0|d2x0
     ·rcases step53 k (165) with d3x0|d3x0
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.b0,hg,d3x0,wax0]
      ·linarith only[la,h.b0,av,d3x0,high.eq,h.q.hc,h.q.he.2,h.pay.pos,hg,d2x0,d1x0,un,h.cz,h.q.hL,wax1,d0x2,bzero,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exfalso;linarith only[d5x0,d3x0,d1x0]
        ·linarith only[high.eq,d2x0,h.pay.pos,h.q.he.1,h.q.hi,g0x0,d3x0,cm,d4x0,d1x0,h.cz,h.q.hL,wax1,d0x2,d5x0,bzero,wax0]
        ·linarith only[d1x0,high.eq,h.q.he.1,h.so,h.q.hi,h.q.hc,h.b0,hg,h.pay.pos,d3x0,d5x1,h.cz,h.q.hL,wax1,d0x2,d4x0,bzero,wax0]
        ·linarith only[h.pay.floor,h.q.he.2,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,d5x2,hg,d3x0,d1x0,h.cz,h.q.hL,wax1,d0x2,h.q.hv.1,bzero,wax0]
       ·linarith only[cm,high.eq,d2x0,h.pay.pos,ie,g0x0,d4x1,h.q.hi,d1x0,h.cz,h.q.hL,wax1,d0x2,d3x0,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (90) with d4x0|d4x0
       ·rcases step53 r (180) with d5x0|d5x0
        ·exfalso;linarith only[h.b0,high.eq,h.q.hv.1,d3x2,ie,h.so,d2x0,hg,d5x0,wax0]
        ·linarith only[d4x0,high.eq,d5x0,d3x2,uv,h.q.hc,h.pay.pos,h.so,hg,h.q.hv.1,d1x0,h.cz,h.q.hL,wax1,d0x2,h.b0,bzero,wax0]
       ·linarith only[h.q.hi,d4x0,h.so,h.b0,g0x0,h.q.he.1,uv,d3x1,cm,d1x0,h.cz,h.q.hL,wax1,d0x2,h.pay.pos,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (89) with d2x0|d2x0
     ·rcases step53 k (165) with d3x0|d3x0
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,d3x0,h.so,wax0]
      ·linarith only[la,h.b0,av,d1x0,d3x0,high.eq,h.q.hc,h.q.he.2,h.pay.pos,hg,bone,un,h.cz,h.q.hL,wax1,d0x2,d2x0,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[bone,d2x0,h.pay.pos,h.q.he.1,h.q.hi,g0x0,h.b0,un,d1x0,d3x0,cm,h.cz,h.q.hL,wax1,d0x2,h.so,wax0]
      ·exfalso;linarith only[d1x0,un,d3x4]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      linarith only[d0x1,cm,high.eq,ie,bone,g0x0,lm,d1x1,high.w2,av,h.cz,wax1,h.q.hX,d2x2,uv,h.q.hi,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d0x1,d3x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (798) with d5x0|d5x0
        ·exfalso;linarith only[d0x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d0x1,h.q.he.2,d5x0,d2x0,wax0]
        ·rcases step53 k (213) with d6x0|d6x0
         ·linarith only[high.eq,d2x0,d6x0,h.q.hv.2,d3x0,g0x0,cm,d5x0,d0x2,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,bzero,wax0]
         ·linarith only[d0x3,d2x0,h.q.hi,av,h.q.he.2,hg,h.q.hc,d6x0,high.eq,d0x0,un,h.cz,wax1,h.q.hX,d1x2,bzero,wax0]
       ·exfalso;linarith only[high.eq,d4x0,d4x1,high.w2,hg,h.q.hv.2,d2x0,h.q.he.2]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d0x3,high.eq,d3x0,h.q.he.1,h.q.hi,g0x0,d0x1,cm,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,d2x0,bzero,wax0]
      ·linarith only[d0x3,ie,d3x0,high.eq,g0x0,h.q.hi,cm,d2x0,uv,d0x0,h.cz,wax1,h.q.hX,d1x2,d3x1,bzero,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases step53 k (213) with d3x0|d3x0
      ·exfalso;linarith only[lm,d1x0,g0x0,h.q.he.2,d0x1,d3x0,high.eq,wax0]
      ·linarith only[d0x3,high.eq,d0x2,h.q.he.2,cm,h.q.hc,d3x0,d1x0,d0x0,ut,h.cz,wax1,h.q.hX,d2x2,h.q.hi,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[d0x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,ie,bzero,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[d0x3,h.q.he.1,cm,d0x1,high.eq,g0x0,h.q.hi,lm,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,ie,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x1,cm,ie,high.eq,g0x0,bone,d1x1,high.w2,lm,av,h.cz,h.q.hL,h.q.hX,d2x1,uv,h.q.hi,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,high.eq,h.q.hi,d0x1,h.q.he.1,g0x0,cm,ie,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,high.w2,bzero,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,high.eq,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,bzero,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,bzero,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x1,cm,ie,high.eq,g0x0,bone,d1x1,high.w2,av,lm,h.cz,h.q.hL,h.q.hX,d2x1,uv,h.q.hi,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,high.eq,ie,d0x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,bzero,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x3,h.q.hi,cm,h.q.ha,g0x0,lm,d0x1,d1x0,d0x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,high.eq,bzero,ge8]
      ·exfalso;linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.q.hi,cm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,bzero,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,d0x0,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,ie,bone,un,h.cz,d0x1,h.q.hX,y2,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,high.w2,lm,av,ie,g0x0,high.eq,bone,h.q.hi,h.cz,h.q.hL,h.q.hX,y2,uv,h.pay.floor,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exfalso;linarith only[d1x3,h.q.hv.1,h.q.hv.2,d3x0,high.eq,d1x1,g0x0,h.q.he.2,d2x0,d0x0]
      ·linarith only[d0x0,av,d1x2,g0x1,h.q.ha,d3x0,d2x0,g0x0,h.q.hv.1,high.eq,d1x0,high.w2,h.cz,h.q.hL,h.q.hX,y2,bzero]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d1x3,high.eq,d3x0,g0x1,h.q.hi,h.q.he.1,d1x1,g0x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,d2x0,bzero,d0x0]
      ·linarith only[d1x3,high.eq,high.w2,g0x1,h.q.hi,d3x0,ie,g0x0,uv,d1x0,h.cz,h.q.hL,h.q.hX,y2,d3x1,bzero,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[d1x3,g0x1,g0x0,h.q.ha,lm,h.q.hi,d1x1,d2x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,high.eq,bzero,d0x0]
     ·exfalso;linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hi,g0x0,high.eq,lm,d1x1,h.q.he.1,g0x1,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,ie,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.hi,d1x1,high.eq,h.q.he.1,g0x0,lm,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,ie,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.he.1,d0x0,h.q.hi,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,h.q.ha,bone,h.so,h.cz,d0x1,d0x2,y2,bzero,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,ie,high.eq,h.pay.floor,cm,high.w2,av,bone,h.cz,h.q.hL,h.q.hX,y2,uv,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,ie,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,g0x0]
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
theorem G256Psi73psidx351a0n0R:JRulesB72 .d .psi 256 ⟨6915938453748637455843840,6915938453748637455843840,-9587307834240426411196416,1988631221430746828378960,4766078143645921621139120,-6754709365076668449518080,-1005196336404980139625136,0,174582035465937342788862,0,161916079650425523877376,80614544335984503162880,-3020584298470906373823862,148711431206287369040800,294539215341349587918190,107814317620099500271500,0⟩ 251299084101245034906284 5594989818869655949449:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 256≤z ∨ 4*(k-r+w)≤ -3*256 ∨ (4*(k-r+w)= -2*256 ∧ 4*256≤yJ ∧ -4*256≤yW) ∨ (4*(k-r+w)= -256 ∧ 2*256≤yJ) ∨ 0≤4*(k-r+w):=by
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
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.cz,z0x1,z0x2,d0x3,d1x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x2,d0x3,d1x4,bzero,d1x3]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x2,d0x4,d1x3,bzero,d0x3]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x2,d0x4,d1x4,bzero,d0x3]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,d2x0,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[d2x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d2x2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,d0x1,d3x0,d1x1,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.pay.pole.1,h.q.hv.1,h.q.hc,ezr,h.limit,h.q.hv.2,erz,un,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.q.hv.1,ezr,d2x0,h.q.hc,erz,h.q.he.1,d2x2,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.pay.pole.1,h.q.hr,h.q.hc,h.q.he.1,erz,ezr,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,h.pay.pole.1,h.q.hr,h.cz,h.q.hL,h.q.hX,d0x1,ezr,d1x1,bzero,z0x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d5x0,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d4x0,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d4x0,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d4x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d4x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d4x0,d1x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,h.q.hv.2,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,erz,d1x1,bzero,z0x0]
       ·linarith only[h.limit,d4x1,erz,h.q.hc,d2x0,h.q.hv.2,h.q.he.1,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.he.1,d2x3,h.q.hc,d2x0,h.q.hv.2,erz,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,d2x0,h.limit,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.limit,h.q.he.1,h.q.hc,d2x0,h.q.hv.2,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
      ·linarith only[d2x3,d3x0,erz,ezr,h.q.hc,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,d2x0,erz,h.q.hc,d2x2,ez,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,h.q.hr,h.q.he.1,ezr,h.q.hc,hz.hw,d5x0,erz,ut,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,erz,d5x0,h.q.he.1,h.q.hc,h.q.hr,ezr,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.q.hv.2,hz.hw,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.hv.1,h.q.hv.2,h.q.hc,erz,h.limit,hz.hw,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,ezr,h.q.hc,d2x3,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.limit,h.q.hv.1,h.q.hc,erz,h.q.hv.2,hz.hw,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[vw,h.q.he.1,vr,h.q.hv.2,d2x2,d3x0,d4x0,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,ez,ezr,h.q.hc,vr,d5x0,un,h.pay.pole.1,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,ut,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,ut,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hi,h.q.hc,d2x3,h.q.hv.2,uv,ut,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,h.q.hr,h.q.he.1,ezr,h.q.hc,erz,d5x0,ut,hz.hw,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,hz.hw,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,ezr,h.q.he.1,h.q.hr,h.q.hc,d2x3,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.hv.1,h.q.hr,h.q.hc,h.limit,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,hz.hw,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,rb,ez,vr,h.q.hv.2,h.q.hc,h.q.hi,ut,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,h.q.hX,d0x1,d1x2,d2x0,z0x0]
     ·linarith only[d1x1,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,rb,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[d1x1,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d2x3,h.q.hL,h.q.hX,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[d1x1,ezr,ez,erz,h.q.hc,h.q.hv.1,h.q.he.2,h.pay.pole.1,un,d2x3,h.q.hL,h.q.hX,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[d1x1,h.q.hv.2,d2x0,erz,h.q.hc,d2x2,ez,h.q.hv.1,ut,d2x3,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x2,bzero,z0x0]
     ·linarith only[d1x1,rb,ez,ezr,d2x0,h.q.hc,h.limit,uv,h.q.he.1,d2x3,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[d1x1,rb,ez,ezr,h.q.he.1,h.q.hc,h.limit,h.pay.pole.1,un,d2x3,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x2,bzero,z0x0]
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[d0x1,hz.hw,ez,ezr,h.q.hc,uv,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,d0x2,d1x1,bzero,z0x0]
    ·linarith only[d0x1,hz.hw,ez,ezr,h.q.hc,uv,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,d0x2,d1x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,d2x0,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hv.1,h.q.he.2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,d2x0,erz,h.q.hc,d2x2,ez,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,d2x0,h.q.hc,h.limit,uv,h.q.he.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,h.q.he.1,h.q.hc,h.limit,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·linarith only[rb,hz.hw,ezr,h.q.hc,uv,h.q.hv.2,um,bone,h.cz,h.q.hL,h.q.hX,d0x1,ez,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,ut,h.cz,h.q.hL,d0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[d1x1,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,d0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,d1x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,h.q.hX,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·rcases cashZ with d2x0|d2x0|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
        ·exfalso;linarith only[kwz,d5x0,h.q.hv.1,ez,d0x0]
        ·rcases splitMultiple53 hb0 (by decide) (-3) with d6x0|d6x0
         ·linarith only[h.q.he.2,d2x0,ut,h.q.hc,h.q.hi,h.q.hK,h.pay.pos,d4x0,d3x0,kwz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,d6x0]
         ·rcases h.zeros60 with ⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
          ·exfalso;linarith only[d7x0,d4x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·rcases step53 r (128) with d9x0|d9x0
            ·linarith only[d4x0,d9x0,d2x0,d3x0,h.q.hc,h.q.hK,h.q.hi,h.pay.pos,ut,d5x0,h.q.hL,h.q.hX,d0x1,d1x1,bzero]
            ·linarith only[d3x0,h.q.he.2,d2x0,ay,h.q.hc,d7x1,h.q.hi,h.pay.pos,d4x0,ut,d9x0,h.q.hL,h.q.hX,d0x1,d8x0,d1x1,bzero,d6x0]
           ·rcases step53 k (0) with d9x0|d9x0
            ·rcases step53 r (128) with d10x0|d10x0
             ·linarith only[d3x0,d2x0,d10x0,h.q.hc,d4x0,h.q.hi,h.pay.pos,uk,ut,d5x0,h.q.hL,h.q.hX,d0x1,d1x1,bzero]
             ·linarith only[d9x0,h.so,ez,d2x0,h.q.hv.1,h.q.hc,h.b0,h.pay.pos,d4x0,ut,d10x0,h.q.hL,h.q.hX,d0x1,d1x1,bzero,d6x0]
            ·linarith only[d3x0,ez,d2x0,h.q.hi,h.q.hc,d9x0,h.pay.pos,d4x0,ut,d5x0,h.q.hL,h.q.hX,d0x1,d1x1,bzero]
          ·linarith only[ez,h.q.hi,h.so,d2x0,h.q.hc,h.b0,d7x2,h.pay.floor,d4x0,ut,d7x1,h.q.hL,h.q.hX,d0x1,h.q.he.2,d1x1,bzero,d0x0]
          ·linarith only[d7x3,ez,h.so,d2x0,h.q.hc,h.b0,d7x2,h.q.hi,d4x0,ut,d7x1,h.q.hL,h.q.hX,d0x1,h.q.he.2,d1x1,bzero,d0x0]
          ·linarith only[ez,h.q.hi,h.so,d2x0,h.q.hc,h.b0,d7x2,h.pay.floor,d4x0,ut,d7x1,h.q.hL,h.q.hX,d0x1,h.q.he.2,d1x1,bzero,d0x0]
          ·linarith only[h.q.he.2,d3x0,h.so,d2x0,h.q.hc,h.b0,d7x3,d7x2,d4x0,ut,d7x1,h.q.hL,h.q.hX,d0x1,ez,d1x1,bzero,d0x0]
          ·linarith only[h.q.he.2,ez,h.so,d2x0,h.q.hc,h.b0,d7x3,d7x2,d4x0,ut,d7x1,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,d0x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (63) with d6x0|d6x0
         ·exfalso;linarith only[kwz,h.q.hv.1,d6x0,ez,d0x0]
         ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
          ·exfalso;linarith only[d4x0,d5x0,d7x0]
          ·linarith only[d7x0,h.q.hK,d2x0,d3x0,h.q.hc,h.q.hi,h.pay.pos,un,bone,d6x0,h.q.hL,h.q.hX,d0x1,h.q.he.2,d1x1]
        ·linarith only[d5x2,h.q.he.1,d2x0,d4x2,h.q.hc,bone,uk,kwz,ez,ut,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,d3x0,d0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,ez,d2x0,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,uv,ut,h.q.hL,h.q.hX,d0x1,d3x0,d1x1,bzero,d0x0]
       ·linarith only[uv,ez,d2x0,h.q.hi,h.q.hc,kz,d4x1,h.pay.pos,d3x0,ut,h.q.hL,h.q.hX,d0x1,d1x1,bzero,d0x0]
     ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,ut,h.cz,h.q.hL,h.q.hX,d0x1,kz,d1x1,bzero,d2x0]
     ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,ut,h.cz,h.q.hL,h.q.hX,d2x2,kz,d0x0,bzero,d2x1]
     ·exfalso;linarith only[d2x0,d0x0]
     ·exfalso;linarith only[d2x0,d0x0]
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
    ·linarith only[h.q.hi,d1x0,h.q.he.2,h.q.hK,h.q.hc,h.q.hv.2,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,d0x1,uv,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,d0x1,jetCost,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,ut,h.cz,h.q.hL,h.q.hX,d0x2,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d1x0,h.pay.pos,uv,ut,h.cz,h.q.hL,h.q.hX,d0x2,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,ut,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 k (128) with d5x0|d5x0
        ·linarith only[h.pay.pos,her,cm,d5x0,ef,d4x0,d3x0,z0x0,d2x0,h.b0,ut,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,h.q.hi]
        ·linarith only[h.pay.pos,her,d2x0,d5x0,h.q.hi,d3x0,d4x0,cm,h.q.he.2,ut,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d0x0]
       ·rcases splitGap53 h.q.hp (by decide) (128) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0,hw,d4x2,hg,h.q.he.2]
        ·linarith only[cm,h.so,d2x0,h.q.he.2,d5x0,d3x0,h.b0,h.q.hi,d4x1,um,h.cz,d0x1,h.q.hX,d0x2,h.pay.pos,jetCost,bzero,d0x0]
      ·linarith only[d3x0,h.so,d2x0,h.q.hi,d3x1,h.pay.pos,h.q.ha,h.b0,h.q.he.2,d1x0,av,ut,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d0x0]
      ·linarith only[d1x0,d3x1,h.q.he.2,h.q.hv.1,d0x0,h.so,h.b0,av,h.q.hi,h.pay.pos,h.pay.pole.1,un,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d3x0]
      ·linarith only[av,d0x0,h.q.he.2,h.q.ha,d3x1,d1x0,h.b0,h.so,h.q.hi,h.pay.pos,h.pay.pole.1,un,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d3x0]
     ·rcases step53 r (257) with d3x0|d3x0
      ·exfalso;linarith only[d1x0,d2x3,d2x1,hg,d3x0,d0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (128) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.he.2,d3x0]
        ·linarith only[h.q.he.2,cm,h.pay.pos,ie,h.so,d4x0,h.b0,d5x0,h.q.hi,uv,ut,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d0x0]
       ·linarith only[d4x0,h.so,av,h.q.hi,d4x1,h.q.he.2,d2x1,h.b0,h.pay.pos,d1x0,uv,ut,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d0x0]
       ·linarith only[d1x0,d4x1,av,d2x1,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,ut,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d4x0]
       ·linarith only[d0x0,h.so,h.q.he.2,h.q.hi,d4x1,d1x0,h.b0,av,d2x1,h.pay.pos,h.pay.pole.1,d2x0,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d4x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,av,cm,h.q.hi,uv,ut,h.cz,h.q.hL,h.q.hX,d0x1,jetCost,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,ut,cm,uv,h.q.hi,h.cz,h.q.hL,h.q.hX,d0x1,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,uv,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,d0x1,jetCost,bzero,z0x0]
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
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,h.cz,d1x0,hX,d0x1,hg,lmu,bzero,d1x1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,ut,h.cz,d1x0,hX,d0x1,hg,lmu,bzero,d1x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,h.cz,d1x0,d1x3,d0x3,hg,xmu,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,ut,h.cz,d1x0,d1x3,d0x3,hg,xmu,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,h.cz,d1x3,d2x0,xmu,d0x3,hg,lmu,bzero]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,ut,h.cz,d1x3,d2x0,xmu,d0x3,hg,lmu,bzero]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,rv,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,h.cz,re,d1x2,d0x2,xmu,hg,lmu,bzero]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d5x0,d2x0,g0x0,h.b0,h.q.he.2,h.pay.pos,ut,h.cz,wax1,d1x2,d0x2,wax0,d6x0,um,cm,bzero]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases step53 k (0) with d9x0|d9x0
       ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
        ·rcases step53 i (0) with d11x0|d11x0
         ·linarith only[re,h.q.hv.1,hk,g0x0,h.b0,h.so,d10x0,h.pay.pos,ut,h.cz,wax1,d1x2,d0x2,wax0,d9x0,cm,d11x0,bzero]
         ·linarith only[h.so,re,d10x0,ie,g0x0,h.b0,hk,h.pay.pos,ut,h.cz,wax1,d1x2,d0x2,wax0,d11x0,h.q.he.2,cm,bzero]
        ·linarith only[um,d10x4,d10x1,g0x0,h.q.he.2,ie,h.pay.pos,d10x3,d9x0,h.cz,wax1,d1x2,d0x2,wax0,hk,cm,bzero]
       ·linarith only[hk,re,d5x0,g0x0,h.q.hi,h.pay.pos,ut,h.cz,wax1,d1x2,d0x2,wax0,d9x0,h.q.he.2,cm,ue,bzero]
     ·have vr:=hv d5x0
      rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,ut,h.cz,wax1,d1x2,d0x2,wax0,d6x0,cm,bzero]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
       ·exfalso;linarith only[vr,h.q.he.2,d9x0]
       ·linarith only[d9x0,ie,h.q.hi,g0x0,h.b0,h.so,h.pay.pos,uv,ut,h.cz,wax1,d1x2,d0x2,wax0,hk,h.q.he.2,cm,bzero]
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
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pos,h.pay.pole.1,un,h.cz,y2,hX,hL,lmu3,y3,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,rv,d0x0,h.so,h.b0,h.pay.pole.1,h.q.he.2,h.q.hi,un,h.cz,y2,h.pay.pos,re,xmu3,av,y3,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,h.q.hv.1,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.cz,xmu3,h.pay.pos,lmu2,y2,av,y3,lmu3,bzero,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.he.2,h.b0,cm,h.pay.pos,ue,ut,h.cz,y2,rv,xmu3,lmu3,uv,y3,d1x0,bzero,g0x0]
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
  ·have fresh73:4*(k-r+w)≤2*256 ∨ 4*(k-r+w)=3*256 ∧ -3*256≤yW ∨ 4*256≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases step53 r (255) with d3x0|d3x0
     ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,d3x0,high.eq,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
       ·exfalso;linarith only[d5x0,h.q.he.2,d3x0]
       ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,d5x0,hw,h.q.hv.2,wax0]
      ·exfalso;linarith only[h.so,h.b0,h.q.hv.2,d4x2,high.eq,hg,h.q.hv.1,hw,wax0]
    ·exfalso;linarith only[d2x3,d2x1,hg,high.eq,hw,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases fresh73 with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·exfalso;linarith only[d2x0,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (114) with d5x0|d5x0
       ·exfalso;linarith only[d5x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[h.pay.pos,high.eq,h.q.hi,d6x0,wax0,h.q.hc,h.b0,d4x0,la,cm,h.q.he.2,ut,h.cz,h.q.hL,h.q.hX,d2x1,d5x0,bzero,d1x1]
        ·exfalso;linarith only[d3x0,h.so,high.eq,d6x2,wax0,h.b0,h.q.hv.1,hg,h.q.hv.2,h.q.he.2]
      ·exfalso;linarith only[d3x0,high.eq,d4x1,h.q.he.2,d4x3,hg,wax0]
     ·linarith only[d3x0,h.so,h.q.hi,cm,g0x0,h.b0,wax0,h.pay.pos,uv,ut,h.cz,h.q.hL,h.q.hX,d2x1,h.q.hv.2,h.q.he.2,bzero,d1x1]
    ·exfalso;linarith only[wax0,d2x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    linarith only[h.b0,high.eq,h.so,la,h.q.hc,h.q.he.2,h.pay.pos,d1x3,av,h.pay.pole.1,un,h.cz,wax1,wax2,d0x3,hg,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases step53 r (180) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 r (178) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,h.q.hv.1,h.q.hv.2,h.q.ha,high.eq,h.so,hg,d4x0,wax0]
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases step53 r (179) with d7x0|d7x0
         ·exfalso;linarith only[h.so,high.eq,h.q.ha,d6x0,h.b0,h.q.hv.1,d7x0,hg,wax0]
         ·rcases h.highCash64 high with ⟨d8x0,d8x1⟩|d8x0|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩
          ·rcases splitGap53 h.q.hp (by decide) (89) with d9x0|d9x0
           ·exfalso;linarith only[d9x0,d7x0,h.q.he.2]
           ·linarith only[d9x0,h.b0,d8x0,g0x0,d5x0,d3x0,h.q.hi,h.pay.pos,cm,d2x0,h.cz,h.q.hL,wax1,d0x2,bone,d1x2,h.so,wax0]
          ·rcases splitGap53 h.q.hp (by decide) (89) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,d7x0,d9x0]
           ·linarith only[d9x0,high.eq,h.q.hi,cm,g0x0,d3x0,h.q.he.1,h.pay.pos,d5x0,ut,h.cz,h.q.hL,wax1,d0x2,d8x0,d1x2,bzero,wax0]
          ·exfalso;linarith only[d2x0,high.eq,h.so,d8x1,h.b0,d6x0,hg,h.q.hv.1,wax0]
          ·exfalso;linarith only[h.b0,h.q.he.2,h.so,d2x0,h.q.hv.1,d8x2,hg,high.eq,wax0]
        ·rcases step53 k (165) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hv.2,h.so,h.b0,d7x0,d4x0,h.q.hv.1,wax0]
         ·linarith only[cm,high.eq,d6x0,d7x0,h.q.he.2,g0x0,d4x0,d3x0,h.pay.pos,av,ut,h.cz,h.q.hL,wax1,d0x2,d1x2,bzero,wax0]
       ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,d5x2,h.b0,h.q.hv.1,d2x0,hg,wax0]
     ·exfalso;linarith only[d3x1,high.eq,d2x0,hg,d3x3,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.he.2,h.pay.pos,h.q.hi,d2x0,g0x0,h.b0,d3x0,high.eq,cm,av,ut,h.cz,h.q.hL,wax1,d0x2,h.so,d1x2,bzero,wax0]
     ·linarith only[h.q.he.2,high.eq,h.q.hi,d2x0,g0x0,d3x0,cm,h.pay.pos,uv,ut,h.cz,h.q.hL,wax1,d0x2,d3x1,d1x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[d2x1,av,h.q.hv.2,high.w2,lm,g0x0,h.q.he.2,cm,high.eq,bone,h.cz,wax1,h.q.hX,d0x2,uv,d1x2,d2x0,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,hg,h.q.he.2,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 a (0) with d5x0|d5x0
       ·linarith only[d2x3,lm,av,d5x0,high.eq,g0x0,d2x1,cm,d3x0,h.pay.pole.1,un,h.cz,wax1,h.q.hX,d0x2,d1x2,bzero,wax0]
       ·rcases step53 p (798) with d6x0|d6x0
        ·linarith only[d2x3,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,d2x1,cm,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,d6x0,d1x2,bzero,wax0]
        ·rcases step53 k (213) with d7x0|d7x0
         ·linarith only[high.eq,h.q.hv.2,d7x0,cm,d2x1,g0x0,d5x0,d6x0,d2x2,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,d1x2,bzero,wax0]
         ·linarith only[d2x3,high.eq,d2x2,d4x0,d7x0,cm,g0x0,d5x0,h.q.he.2,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,d1x2,bzero,wax0]
      ·linarith only[d2x3,h.q.he.2,high.w2,d4x0,high.eq,g0x0,h.q.hv.2,cm,uv,ut,h.cz,wax1,h.q.hX,d0x2,d4x1,d1x2,bzero,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 i (0) with d4x0|d4x0
      ·rcases step53 k (213) with d5x0|d5x0
       ·exfalso;linarith only[d3x0,lm,g0x0,d4x0,d2x1,d5x0,high.eq,wax0]
       ·linarith only[d2x3,h.q.hi,high.eq,h.q.ha,d5x0,g0x0,d3x0,h.q.he.2,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,cm,d1x2,bzero,wax0]
      ·exfalso;linarith only[d4x0,h.q.he.2,d2x1,d3x0]
     ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
    ·linarith only[d2x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,ie,d1x2,bzero,wax0]
    ·linarith only[d2x3,h.q.he.2,cm,d2x1,high.eq,g0x0,h.q.hv.1,lm,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,ie,d1x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.hv.2,high.w2,h.q.he.2,g0x0,lm,cm,high.eq,bone,h.cz,h.q.hL,h.q.hX,d0x1,uv,d1x1,d2x0,wax0]
     ·linarith only[d2x3,high.eq,h.q.he.2,h.q.hv.1,d2x2,g0x0,cm,ie,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,high.w2,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.2,cm,high.w5,high.w2,g0x0,h.q.he.2,d2x0,uv,ut,h.cz,h.q.hL,h.q.hX,d0x1,high.eq,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,ie,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,cm,d2x1,h.q.he.2,g0x0,high.eq,lm,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,ie,d1x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     linarith only[ge8,h.pay.floor,lm,h.q.hv.2,high.eq,g0x0,h.q.he.2,cm,high.w2,av,ut,h.cz,h.q.hL,h.q.hX,d0x1,uv,d1x1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,la,g0x1,d0x0,h.b0,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,la,h.b0,h.pay.pos,g0x0,h.q.he.2,h.pay.pole.1,un,h.cz,d0x1,h.q.hX,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hv.2,high.w2,lm,av,h.q.he.2,g0x0,high.eq,bone,h.cz,h.q.hL,h.q.hX,y2,uv,y3,d1x0,d0x0]
    ·rcases step53 p (373) with d2x0|d2x0
     ·linarith only[d1x3,d1x2,g0x1,h.q.hv.1,high.eq,h.q.he.2,g0x0,ie,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,d2x0,y3,bzero,d0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (362) with d4x0|d4x0
       ·linarith only[d4x0,lm,g0x1,h.q.hv.2,d2x0,high.w2,g0x0,high.eq,h.q.he.2,av,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d0x0]
       ·linarith only[d1x3,d3x0,d1x2,g0x1,h.q.ha,d4x0,g0x0,h.q.he.2,high.eq,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d0x0]
      ·linarith only[d1x3,d3x0,g0x0,g0x1,high.w2,h.q.he.2,high.eq,h.q.hv.2,uv,ut,h.cz,h.q.hL,h.q.hX,y2,d3x1,y3,bzero,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[d1x3,g0x1,g0x0,h.q.ha,lm,h.q.he.2,d1x1,d2x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,high.eq,y3,bzero,d0x0]
     ·exfalso;linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hv.1,g0x0,high.eq,lm,d1x1,h.q.he.2,g0x1,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,ie,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.hv.1,d1x1,high.eq,h.q.he.2,g0x0,lm,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,ie,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,la,d0x0,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,av,la,high.eq,high.w2,h.b0,h.q.he.2,g0x0,h.so,ut,h.cz,d0x1,d0x2,y2,y3,bzero,d0x0]
   ·linarith only[d0x0,g0x0,lm,h.q.he.2,ut,h.pay.floor,av,cm,high.w2,high.eq,h.q.hv.2,h.cz,h.q.hL,h.q.hX,y2,uv,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,g0x1,lm,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
