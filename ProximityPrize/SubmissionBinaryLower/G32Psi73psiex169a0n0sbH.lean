import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AlignPay73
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
theorem G32Psi73psiex169a0n0sbH:JRulesB72 .e .psi 32 ⟨22144501766269537397369552586941740895875200,22144501766269537397369552586941740895875200,-24986153801525464709729412400998488601631624,6282269413955765984759051393625600983627700,14126559784112055009546490231306035901161900,-20408829198067820994305541624931636884789600,-4081332756991467213841479834970516732893900,0,582041641802247641167673021729470661731800,16836614429353457534870045416131865926470400,380029019203945296734484559946633005785600,-4750362740049316209181056999332912572320000,-7980032770623794334896075335141787739552600,0,827790422041592054439290455752430155542475,0,404355016633877251267050382214373081846600⟩ 11590676375011770776597234729688993112050 240032968625615057768969165956143855522750:=by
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
  ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hv.1,erz,h.q.hi,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d1x3,d0x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d1x3,d0x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hv.1,erz,h.q.hi,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d1x4,d0x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d1x4,d0x3]
   ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hv.1,erz,h.q.hi,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d1x3,d0x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d1x3,d0x4]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hv.1,erz,h.q.hi,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d1x4,d0x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d1x4,d0x4]
  ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d4x1,h.pay.pos,d2x0,ut,h.q.hL,z0x1,d1x1,d3x0,d0x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d4x1]
        ·linarith only[d4x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d2x0,un,h.q.hL,z0x1,d1x1,d5x0,d0x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
        ·linarith only[h.limit,h.q.hv.2,h.q.hv.1,h.q.hc,ezr,erz,d5x1,d2x0,h.q.hr,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d4x2,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.q.he.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.q.he.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d7x0,d4x1]
          ·linarith only[d4x3,h.q.hr,h.q.hv.1,d3x0,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d1x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,hz.hw,h.limit,h.q.hr,ut,h.q.hc,h.q.hv.2,erz,d2x0,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
          ·linarith only[h.limit,d7x1,h.q.hv.2,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hr,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.q.hv.1,d4x3,ezr,h.q.hc,erz,d2x0,un,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,ezr,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.2,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.1,d2x0,un,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d2x0,d7x0]
          ·exfalso;linarith only[d4x1,d7x0]
          ·linarith only[d4x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d3x0,d2x0,un,h.q.hL,z0x1,d1x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,erz,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.q.hv.2,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,ut,d0x1,bzero,z0x0]
          ·linarith only[h.limit,d7x1,h.q.hv.2,re,h.q.hc,erz,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[d7x0,re,d4x3,h.q.hr,h.q.hc,erz,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.1,h.q.he.1,h.q.hv.2,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[d4x3,d6x0,re,h.q.hr,h.q.hc,erz,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d7x0,d4x1]
          ·linarith only[erz,h.q.hr,h.q.hv.1,d3x0,h.q.hc,ezr,d4x3,d2x0,un,h.q.hL,z0x1,d1x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.2,h.q.he.1,h.limit,h.q.hv.1,h.q.hc,erz,d7x0,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.2,re,h.q.hv.1,d7x1,erz,h.q.hc,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.1,erz,h.q.he.1,d4x3,ezr,h.q.hc,d7x0,d2x0,un,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d4x1,d7x0]
          ·linarith only[erz,h.q.hv.1,d4x3,h.q.hr,h.q.hc,ezr,d3x0,d2x0,un,h.q.hL,z0x1,d1x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.q.hr,h.q.he.1,h.limit,h.q.hv.1,h.q.hc,h.q.hv.2,d7x0,d2x0,ut,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.1,d7x1,h.q.hv.2,erz,h.q.hc,h.q.he.1,ezr,d2x0,un,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
          ·linarith only[h.q.he.1,h.q.hv.1,erz,ezr,h.q.hc,d4x3,d7x0,d2x0,un,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.1,h.limit,h.q.hr,h.q.hc,erz,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
        ·linarith only[d4x3,d5x0,ez,d3x0,h.q.hc,h.q.hv.2,d4x2,d2x0,ut,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
       ·linarith only[d4x3,re,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.zero67 with d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d4x1,d7x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d2x0,d8x0]
           ·exfalso;linarith only[d8x0,d4x1]
           ·linarith only[d4x3,erz,re,d8x0,h.q.hc,ezr,d6x0,d3x0,d2x0,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,h.q.he.1,h.q.hv.1,h.q.hc,d2x0,h.q.hr,erz,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
           ·linarith only[ezr,h.q.hv.2,h.limit,h.q.hv.1,h.q.hc,erz,d8x1,d2x0,h.q.he.1,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[d4x3,d8x0,h.q.he.1,h.q.hv.2,h.q.hv.1,h.q.hc,h.q.hr,erz,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.hv.2,h.q.he.1,erz,h.q.hc,h.q.hr,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.hv.2,h.q.he.1,h.limit,erz,h.q.hc,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d8x0,d2x0]
           ·exfalso;linarith only[d8x0,d4x1]
           ·linarith only[d4x3,d8x0,d3x0,erz,h.q.hv.1,h.q.hc,ezr,d2x0,un,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[h.q.hv.2,h.limit,erz,h.q.hr,h.q.he.1,h.q.hc,d8x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,ut,d0x1,bzero,z0x0]
           ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,ezr,d8x1,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[d4x3,d8x0,h.q.hv.1,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
           ·linarith only[d8x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,h.q.hv.2,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
          ·linarith only[d4x3,d7x0,h.q.hv.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d8x0,d2x0]
           ·exfalso;linarith only[d4x1,d8x0]
           ·linarith only[d4x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d3x0,d2x0,un,h.q.hL,z0x1,d1x1,d8x0,d0x1,bzero,z0x0]
           ·linarith only[h.limit,h.q.hr,h.q.hv.1,h.q.hv.2,erz,h.q.hc,d8x0,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
           ·linarith only[h.q.he.1,h.q.hr,h.limit,h.q.hv.2,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d8x1,d0x1,bzero,z0x0]
           ·linarith only[d4x3,h.q.hv.1,hz.hw,h.q.hc,ezr,d8x0,erz,h.q.hv.2,un,h.q.hL,z0x1,d1x1,d2x0,d0x1,bzero,z0x0]
           ·linarith only[d8x0,hz.hw,ez,h.q.hv.1,h.q.hc,ezr,h.limit,erz,d2x0,un,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
           ·linarith only[d8x0,hz.hw,h.q.hv.1,h.q.hc,ezr,h.limit,erz,d2x0,un,h.q.hL,z0x1,d1x1,ez,d0x1,bzero,z0x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d2x0,d8x0]
           ·exfalso;linarith only[d8x0,d4x1]
           ·linarith only[d4x3,erz,d2x0,un,h.q.hc,h.q.hv.1,d3x0,ezr,h.q.hr,h.q.hL,z0x1,d1x1,d8x0,d0x1,bzero,z0x0]
           ·linarith only[h.limit,h.q.hr,d2x0,h.q.he.1,h.q.hc,h.q.hv.1,erz,d8x0,h.q.hv.2,h.q.hL,z0x1,d1x1,ut,d0x1,bzero,z0x0]
           ·linarith only[d8x1,erz,h.q.hr,h.q.hv.2,h.q.hc,d5x0,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
           ·linarith only[d4x3,erz,d8x0,h.q.hr,h.q.hc,h.q.hv.1,h.q.he.1,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.hv.2,erz,h.q.he.1,h.q.hc,h.q.hv.1,h.limit,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
           ·linarith only[d8x0,hz.hw,h.q.hv.1,h.q.hc,ezr,h.limit,erz,d2x0,un,h.q.hL,z0x1,d1x1,ez,d0x1,bzero,z0x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exfalso;linarith only[vw,h.q.he.1,d3x0,d6x0,vr,d4x2,h.q.hv.2,z0x0]
        ·linarith only[d4x3,ez,h.q.hv.2,d3x0,h.q.hc,d4x2,d5x0,erz,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.zero67 with d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d4x1,d7x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d2x0,d8x0]
           ·exfalso;linarith only[d8x0,d4x1]
           ·linarith only[d4x3,erz,d8x0,d6x0,h.q.hc,d2x0,re,d3x0,ezr,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,ut,h.q.hc,d2x0,h.q.hr,erz,h.q.hv.1,h.q.he.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
           ·linarith only[d8x1,h.q.he.1,h.limit,h.q.hv.2,h.q.hc,h.q.hr,erz,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
           ·linarith only[d4x3,d8x0,h.q.he.1,erz,h.q.hv.1,h.q.hc,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,re,h.q.he.1,h.q.hc,h.q.hv.2,erz,ezr,d2x0,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,h.q.he.1,erz,h.q.hr,h.q.hc,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d8x0,d2x0]
           ·exfalso;linarith only[d8x0,d4x1]
           ·linarith only[d4x3,erz,h.q.hr,re,h.q.hc,ezr,d3x0,d2x0,un,h.q.hL,z0x1,d1x1,d8x0,d0x1,bzero,z0x0]
           ·linarith only[h.limit,ut,h.q.hv.2,h.q.hr,h.q.hc,h.q.he.1,d8x0,d2x0,erz,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
           ·linarith only[d8x1,h.q.hr,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
           ·linarith only[d4x3,d8x0,h.q.hv.1,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,h.q.hv.1,erz,h.q.hc,h.q.hv.2,hz.hw,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,h.q.hr,h.q.hv.1,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
          ·linarith only[d4x3,d7x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d2x0,d8x0]
           ·exfalso;linarith only[d8x0,d4x1]
           ·linarith only[d4x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d3x0,d2x0,un,h.q.hL,z0x1,d1x1,d8x0,d0x1,bzero,z0x0]
           ·linarith only[h.limit,h.q.hr,h.q.hv.1,h.q.hv.2,erz,h.q.hc,d8x0,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
           ·linarith only[d8x1,h.q.he.1,h.q.hv.2,h.limit,h.q.hr,h.q.hc,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
           ·linarith only[d4x3,d8x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d2x0,d8x0]
           ·exfalso;linarith only[d4x1,d8x0]
           ·linarith only[d4x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d3x0,d2x0,un,h.q.hL,z0x1,d1x1,d8x0,d0x1,bzero,z0x0]
           ·linarith only[h.limit,h.q.hr,h.q.hv.1,h.q.hv.2,erz,h.q.hc,d8x0,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
           ·linarith only[erz,h.q.hv.2,h.q.hv.1,d8x1,h.q.hc,h.q.hr,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,d5x0,d0x1,bzero,z0x0]
           ·linarith only[d4x3,hz.hw,h.q.hv.2,h.q.hv.1,h.q.hc,ezr,d8x0,erz,un,h.q.hL,z0x1,d1x1,d2x0,d0x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,h.q.hr,h.q.he.1,h.q.hc,h.q.hv.1,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exfalso;linarith only[h.q.he.1,d3x0,d6x0,vr,vw,d4x2,h.q.hv.2,z0x0]
        ·linarith only[d4x3,ez,h.q.hv.2,d3x0,h.q.hc,erz,d5x0,d4x2,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
      ·exfalso;linarith only[d2x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[d3x0,h.limit,ez,ezr,d2x0,h.q.hc,d4x1,un,re,h.q.hL,z0x1,d1x1,h.q.hi,d0x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·linarith only[d4x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d2x0,un,h.q.hL,z0x1,d1x1,d5x0,d0x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.1,erz,h.q.hc,ezr,h.limit,d5x1,d2x0,h.q.hr,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d4x2,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hr,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,d2x0,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
        ·linarith only[d5x0,d2x0,h.limit,erz,h.q.hv.2,h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hL,z0x1,d1x1,ezr,d0x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d7x0,d4x1]
          ·linarith only[h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d6x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,erz,h.q.hr,ez,h.q.hc,h.q.he.1,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
          ·linarith only[d7x0,d7x1,h.q.he.1,h.q.hc,ezr,h.limit,erz,d2x0,h.q.hr,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,re,h.q.hv.1,d4x3,h.q.hr,h.q.hc,erz,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hr,ez,h.limit,d2x0,h.q.hc,erz,ezr,h.q.he.1,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,ezr,h.q.he.1,h.limit,d2x0,h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d2x0,d7x0]
          ·exfalso;linarith only[d4x1,d7x0]
          ·linarith only[d6x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.2,h.q.hv.1,h.limit,h.q.hr,h.q.hc,erz,d2x0,h.q.he.1,h.q.hL,z0x1,d1x1,ut,d0x1,bzero,z0x0]
          ·linarith only[h.limit,d7x1,erz,ez,h.q.hc,h.q.he.1,h.q.hr,h.q.hv.1,d2x0,h.q.hL,z0x1,d1x1,ut,d0x1,bzero,z0x0]
          ·linarith only[d7x0,erz,h.q.he.1,d4x3,h.q.hc,h.q.hv.1,ezr,d2x0,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.2,h.q.he.1,h.q.hr,h.q.hc,ut,h.limit,h.q.hv.1,d2x0,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,erz,h.q.hc,ut,h.q.hv.2,h.q.hv.1,d2x0,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
         ·linarith only[d4x3,d6x0,h.q.he.1,erz,h.q.hc,h.q.hv.1,ezr,d2x0,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d7x0,d4x1]
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d4x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.2,h.q.hv.1,h.limit,h.q.he.1,h.q.hc,erz,d7x0,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[h.q.hr,erz,h.q.he.1,d7x1,h.q.hc,h.limit,ez,h.q.hv.1,d2x0,h.q.hL,z0x1,d1x1,ut,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.1,d4x3,erz,h.q.hc,h.q.hr,d7x0,re,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ut,h.limit,h.q.hv.1,d2x0,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,erz,h.q.hc,ut,h.q.hv.2,h.q.hv.1,d2x0,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d4x1,d7x0]
          ·linarith only[d6x0,h.q.he.1,d4x3,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.q.hr,h.q.he.1,h.limit,d2x0,h.q.hc,erz,d7x0,h.q.hv.2,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.1,h.q.he.1,erz,un,h.q.hc,ez,ezr,d7x1,d2x0,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
          ·linarith only[erz,h.q.hv.1,h.q.hr,re,h.q.hc,d4x3,d7x0,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,ezr,h.q.hc,erz,h.q.hv.1,ez,d2x0,un,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,erz,h.q.hc,ut,h.q.hv.2,h.q.hv.1,d2x0,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d6x0,d4x1]
         ·linarith only[d4x3,erz,h.q.he.1,d4x2,h.q.hi,h.q.hc,d5x0,d6x0,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
         ·linarith only[d6x1,d5x0,h.q.hv.1,h.q.hr,h.q.hc,h.q.he.1,ezr,d2x0,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
         ·linarith only[d4x3,d6x0,h.q.hv.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.he.1,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,d5x0,ezr,h.q.hv.1,h.q.hc,d4x3,h.q.he.1,d2x0,re,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
         ·linarith only[d6x0,d5x0,h.q.hi,h.q.hv.1,d4x2,h.q.hc,ut,h.q.hr,d2x0,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
       ·linarith only[d4x3,re,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·linarith only[hz.hw,ut,h.q.he.1,h.q.hc,d5x0,h.q.hr,d2x0,erz,h.q.hL,z0x1,d1x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,erz,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
         ·linarith only[h.q.hv.2,ezr,erz,h.q.hr,h.q.hc,h.q.he.1,d6x1,d2x0,h.limit,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
         ·linarith only[d4x3,d6x0,h.q.he.1,h.q.hv.2,re,h.q.hc,h.q.hv.1,ezr,d2x0,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
         ·linarith only[d6x0,erz,ez,h.q.he.1,h.q.hv.1,h.q.hc,h.limit,ezr,d2x0,h.q.hL,z0x1,d1x1,re,d0x1,bzero,z0x0]
         ·linarith only[d6x0,erz,ez,h.limit,d2x0,h.q.hc,h.q.he.1,ezr,re,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·linarith only[d6x0,d5x1,h.q.hr,erz,h.q.hc,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[h.q.hv.2,h.limit,ut,h.q.hr,h.q.hc,d6x0,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[h.q.hv.2,d6x1,h.limit,h.q.hr,erz,h.q.hc,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[d4x3,d6x0,h.q.hv.1,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,h.q.hv.2,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
        ·linarith only[d4x3,d5x0,h.q.hv.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d6x0,d4x1]
         ·linarith only[d4x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.limit,h.q.hr,ut,erz,h.q.hv.2,h.q.hc,d6x0,h.q.hv.1,d2x0,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[h.q.he.1,h.limit,h.q.hr,erz,h.q.hc,ezr,d6x1,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[d4x3,hz.hw,h.q.hv.1,h.q.hv.2,h.q.hc,erz,d6x0,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,ez,h.q.hv.1,h.q.hc,ezr,h.limit,erz,d2x0,un,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.q.hv.1,h.q.hc,ezr,h.limit,erz,d2x0,un,h.q.hL,z0x1,d1x1,ez,d0x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d2x0,d6x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·linarith only[d4x3,d5x0,d2x0,h.q.hv.1,h.q.hc,h.q.he.1,erz,ezr,h.q.hr,h.q.hL,z0x1,d1x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.limit,h.q.hr,d2x0,h.q.he.1,h.q.hc,h.q.hv.1,h.q.hv.2,d6x0,erz,h.q.hL,z0x1,d1x1,ut,d0x1,bzero,z0x0]
         ·linarith only[ez,h.q.he.1,h.q.hv.1,re,h.limit,h.q.hc,ut,d6x1,d2x0,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
         ·linarith only[d4x3,h.q.hv.1,h.q.hv.2,d6x0,h.q.hc,h.q.hr,h.q.he.1,ut,d2x0,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,erz,h.q.he.1,h.q.hc,h.q.hv.1,h.limit,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.q.hv.1,h.q.hc,ezr,h.limit,erz,d2x0,un,h.q.hL,z0x1,d1x1,ez,d0x1,bzero,z0x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d6x0,d4x1]
         ·linarith only[hz.hw,ut,h.q.he.1,h.q.hc,d5x0,h.q.hr,d2x0,erz,h.q.hL,z0x1,d1x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,erz,d2x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
         ·linarith only[h.q.hv.2,d6x1,h.q.hr,h.q.hc,h.q.hv.1,h.q.he.1,ezr,d2x0,h.limit,h.q.hL,z0x1,d1x1,erz,d0x1,bzero,z0x0]
         ·linarith only[d4x3,d6x0,erz,d2x0,h.q.hv.1,h.q.hc,h.q.he.1,ez,re,h.q.hL,z0x1,d1x1,ezr,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,erz,h.q.he.1,ezr,d2x0,h.q.hL,z0x1,d1x1,re,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,d2x0,h.q.hc,erz,h.q.he.1,ezr,re,h.q.hL,z0x1,d1x1,h.q.hv.1,d0x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·linarith only[d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.limit,h.q.hv.2,ut,h.q.hr,h.q.hc,h.q.he.1,d6x0,d2x0,erz,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
         ·linarith only[d6x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[d4x3,d6x0,h.q.hv.1,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hv.1,erz,h.q.hc,h.q.hv.2,hz.hw,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hr,h.q.hv.1,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
        ·linarith only[d4x3,d5x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d2x0,d6x0]
         ·exfalso;linarith only[d6x0,d4x1]
         ·linarith only[d4x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.limit,h.q.hr,ut,erz,h.q.hv.2,h.q.hc,d6x0,h.q.hv.1,d2x0,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[h.q.he.1,erz,h.q.hr,h.limit,h.q.hc,ezr,d6x1,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[d4x3,d6x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d2x0,d6x0]
         ·exfalso;linarith only[d6x0,d4x1]
         ·linarith only[d4x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.limit,h.q.hr,h.q.hv.2,erz,d2x0,h.q.hc,d6x0,h.q.hv.1,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[h.q.he.1,erz,ut,h.q.hv.1,h.q.hc,re,h.limit,d6x1,d2x0,h.q.hL,z0x1,d1x1,ez,d0x1,bzero,z0x0]
         ·linarith only[d4x3,erz,h.q.hc,d2x0,h.q.hv.1,d6x0,h.q.hr,hz.hw,h.q.hv.2,h.q.hL,z0x1,d1x1,ut,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hv.2,h.q.he.1,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.q.hL,z0x1,d1x1,hz.hw,d0x1,bzero,z0x0]
     ·linarith only[d2x2,hz.hw,re,az,ez,h.q.hc,bone,ezr,h.pay.pos,erz,h.q.hv.1,h.q.hL,z0x1,d1x1,d0x1,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d4x1,h.pay.pos,d2x0,ut,h.q.hL,z0x1,d1x2,d3x0,d0x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d4x1]
        ·linarith only[ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,d5x0,d0x1,bzero,z0x0]
        ·linarith only[erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,h.q.hr,d2x0,ut,d5x0,h.q.hL,z0x1,d1x2,h.limit,d0x1,bzero,z0x0]
        ·linarith only[h.q.hv.2,h.q.hv.1,h.q.hc,ezr,erz,d5x1,d2x0,h.q.hr,h.limit,h.q.hL,z0x1,d1x2,h.q.he.1,d0x1,bzero,z0x0]
        ·linarith only[h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d4x2,d2x0,ut,d5x0,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
        ·linarith only[h.q.hv.1,ezr,h.limit,h.q.hc,h.q.he.1,erz,d2x0,un,d5x0,h.q.hL,z0x1,d1x2,h.q.hv.2,d0x1,bzero,z0x0]
        ·linarith only[h.q.hv.1,ezr,h.limit,h.q.hc,h.q.he.1,erz,d2x0,un,d5x0,h.q.hL,z0x1,d1x2,h.q.hv.2,d0x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d7x0,d4x1]
          ·linarith only[h.q.hr,h.q.hv.1,d3x0,h.q.hc,ezr,erz,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,d7x0,d0x1,bzero,z0x0]
          ·linarith only[hz.hw,h.limit,h.q.hr,ut,h.q.hc,h.q.hv.2,erz,d2x0,d7x0,h.q.hL,z0x1,d1x2,h.q.he.1,d0x1,bzero,z0x0]
          ·linarith only[d7x1,h.q.hv.2,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hr,h.limit,h.q.hL,z0x1,d1x2,h.q.hv.1,d0x1,bzero,z0x0]
          ·linarith only[h.q.he.1,h.q.hv.1,d4x3,ezr,h.q.hc,erz,d2x0,un,d7x0,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
          ·linarith only[ezr,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.q.hv.1,erz,d2x0,un,d7x0,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.2,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.1,d2x0,un,d7x0,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d2x0,d7x0]
          ·exfalso;linarith only[d4x1,d7x0]
          ·linarith only[erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d3x0,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,d7x0,d0x1,bzero,z0x0]
          ·linarith only[erz,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.q.hv.2,d2x0,h.q.hv.1,d7x0,h.q.hL,z0x1,d1x2,ut,d0x1,bzero,z0x0]
          ·linarith only[d7x1,h.q.hv.2,re,h.q.hc,erz,h.q.hv.1,d2x0,ut,h.limit,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[re,d4x3,h.q.hr,h.q.hc,erz,h.q.hv.1,d2x0,ut,d7x0,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.1,h.q.he.1,h.q.hv.2,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,d7x0,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
          ·linarith only[h.q.he.1,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.1,d2x0,ut,d7x0,h.q.hL,z0x1,d1x2,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[d6x0,re,h.q.hr,h.q.hc,erz,h.q.hv.1,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d7x0,d4x1]
          ·linarith only[h.q.hr,h.q.hv.1,d3x0,h.q.hc,ezr,d4x3,d2x0,un,erz,h.q.hL,z0x1,d1x2,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.q.he.1,h.limit,h.q.hv.1,h.q.hc,erz,d7x0,d2x0,ut,h.q.hv.2,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[re,h.q.hv.1,d7x1,erz,h.q.hc,h.limit,d2x0,ut,h.q.hv.2,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[erz,h.q.he.1,d4x3,ezr,h.q.hc,d7x0,d2x0,un,h.q.hv.1,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
          ·linarith only[h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,d7x0,h.q.hL,z0x1,d1x2,h.q.hv.2,d0x1,bzero,z0x0]
          ·linarith only[h.q.he.1,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.1,d2x0,ut,d7x0,h.q.hL,z0x1,d1x2,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[h.q.he.1,h.limit,h.q.hv.2,h.q.hc,erz,h.q.hv.1,d2x0,ut,d6x0,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
        ·linarith only[d5x0,ez,d3x0,h.q.hc,h.q.hv.2,d4x2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,erz,d0x1,bzero,z0x0]
       ·linarith only[re,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.zero67 with d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d4x1,d7x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d2x0,d8x0]
           ·exfalso;linarith only[d8x0,d4x1]
           ·linarith only[erz,re,d8x0,h.q.hc,ezr,d6x0,d3x0,d2x0,d4x3,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.he.1,h.q.hv.1,h.q.hc,d2x0,h.q.hr,erz,ut,h.limit,h.q.hL,z0x1,d1x2,h.q.hv.2,d0x1,bzero,z0x0]
           ·linarith only[ezr,h.q.hv.2,h.limit,h.q.hv.1,h.q.hc,erz,d8x1,d2x0,h.q.he.1,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.he.1,h.q.hv.2,h.q.hv.1,h.q.hc,h.q.hr,erz,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
           ·linarith only[h.q.hv.2,h.q.he.1,erz,h.q.hc,h.q.hr,h.limit,d2x0,ut,d8x0,h.q.hL,z0x1,d1x2,h.q.hv.1,d0x1,bzero,z0x0]
           ·linarith only[h.q.hv.2,h.q.he.1,h.limit,erz,h.q.hc,h.q.hr,d2x0,ut,d8x0,h.q.hL,z0x1,d1x2,h.q.hv.1,d0x1,bzero,z0x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d8x0,d2x0]
           ·exfalso;linarith only[d8x0,d4x1]
           ·linarith only[d8x0,d3x0,erz,h.q.hv.1,h.q.hc,ezr,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[h.limit,erz,h.q.hr,h.q.he.1,h.q.hc,d8x0,d2x0,h.q.hv.1,h.q.hv.2,h.q.hL,z0x1,d1x2,ut,d0x1,bzero,z0x0]
           ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,ezr,d8x1,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.hv.1,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
           ·linarith only[erz,h.q.he.1,h.q.hr,h.q.hc,ezr,h.q.hv.2,d2x0,h.q.hv.1,d8x0,h.q.hL,z0x1,d1x2,h.limit,d0x1,bzero,z0x0]
           ·linarith only[h.q.hv.1,h.q.hv.2,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,d8x0,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d8x0,d2x0]
           ·exfalso;linarith only[d4x1,d8x0]
           ·linarith only[erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d3x0,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,d8x0,d0x1,bzero,z0x0]
           ·linarith only[h.q.hr,h.q.hv.1,h.q.hv.2,erz,h.q.hc,d8x0,d2x0,ut,h.limit,h.q.hL,z0x1,d1x2,h.q.he.1,d0x1,bzero,z0x0]
           ·linarith only[h.q.he.1,h.q.hr,h.limit,h.q.hv.2,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x2,d8x1,d0x1,bzero,z0x0]
           ·linarith only[h.q.hv.1,hz.hw,h.q.hc,ezr,d8x0,erz,h.q.hv.2,un,d4x3,h.q.hL,z0x1,d1x2,d2x0,d0x1,bzero,z0x0]
           ·linarith only[hz.hw,ez,h.q.hv.1,h.q.hc,ezr,h.limit,erz,d2x0,un,d8x0,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
           ·linarith only[hz.hw,h.q.hv.1,h.q.hc,ezr,h.limit,erz,d2x0,un,d8x0,h.q.hL,z0x1,d1x2,ez,d0x1,bzero,z0x0]
          ·linarith only[d7x0,d2x0,ez,h.q.hc,h.q.hv.1,erz,ezr,hz.hw,h.limit,h.q.hL,z0x1,d1x2,un,d0x1,bzero,z0x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exfalso;linarith only[vw,h.q.he.1,d3x0,d6x0,vr,d4x2,h.q.hv.2,z0x0]
        ·linarith only[ez,h.q.hv.2,d3x0,h.q.hc,d4x2,d5x0,erz,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.zero67 with d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d4x1,d7x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d2x0,d8x0]
           ·exfalso;linarith only[d8x0,d4x1]
           ·linarith only[erz,d8x0,d6x0,h.q.hc,d2x0,re,d3x0,ezr,d4x3,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[d8x0,ut,h.q.hc,d2x0,h.q.hr,erz,h.q.hv.1,h.q.he.1,h.limit,h.q.hL,z0x1,d1x2,h.q.hv.2,d0x1,bzero,z0x0]
           ·linarith only[h.q.he.1,h.limit,h.q.hv.2,h.q.hc,h.q.hr,erz,ezr,d2x0,h.q.hv.1,d8x1,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.he.1,erz,h.q.hv.1,h.q.hc,h.q.hr,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,h.q.hv.2,d0x1,bzero,z0x0]
           ·linarith only[d8x0,re,h.q.he.1,h.q.hc,h.q.hv.2,erz,ezr,d2x0,h.limit,h.q.hL,z0x1,d1x2,h.q.hv.1,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.he.1,erz,h.q.hr,h.q.hc,h.q.hv.2,d2x0,ut,h.limit,h.q.hL,z0x1,d1x2,h.q.hv.1,d0x1,bzero,z0x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d8x0,d2x0]
           ·exfalso;linarith only[d8x0,d4x1]
           ·linarith only[erz,h.q.hr,re,h.q.hc,ezr,d3x0,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,d8x0,d0x1,bzero,z0x0]
           ·linarith only[ut,h.q.hv.2,h.q.hr,h.q.hc,h.q.he.1,d8x0,d2x0,erz,h.limit,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
           ·linarith only[h.q.hr,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d2x0,h.q.hv.1,d8x1,h.q.hL,z0x1,d1x2,erz,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.hv.1,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.hv.1,erz,h.q.hc,h.q.hv.2,hz.hw,d2x0,ut,h.limit,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.hr,h.q.hv.1,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.limit,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
          ·linarith only[d7x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
          ·rcases h.zero67plus with d8x0|d8x0|d8x0|d8x0|⟨d8x0,d8x1⟩|d8x0|d8x0|d8x0
           ·exfalso;linarith only[d2x0,d8x0]
           ·exfalso;linarith only[d8x0,d4x1]
           ·linarith only[erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d3x0,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,d8x0,d0x1,bzero,z0x0]
           ·linarith only[h.q.hr,h.q.hv.1,h.q.hv.2,erz,h.q.hc,d8x0,d2x0,ut,h.limit,h.q.hL,z0x1,d1x2,h.q.he.1,d0x1,bzero,z0x0]
           ·linarith only[h.q.he.1,h.q.hv.2,h.limit,h.q.hr,h.q.hc,ezr,d2x0,h.q.hv.1,d8x1,h.q.hL,z0x1,d1x2,erz,d0x1,bzero,z0x0]
           ·linarith only[d8x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
           ·linarith only[d8x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.limit,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
           ·linarith only[d8x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.limit,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
          ·linarith only[d7x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.limit,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exfalso;linarith only[h.q.he.1,d3x0,d6x0,vr,vw,d4x2,h.q.hv.2,z0x0]
        ·linarith only[ez,h.q.hv.2,d3x0,h.q.hc,erz,d5x0,d4x2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
      ·exfalso;linarith only[d2x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[h.limit,ez,ezr,d2x0,h.q.hc,d4x1,un,re,d3x0,h.q.hL,z0x1,d1x2,h.q.hi,d0x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·linarith only[ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,d5x0,d0x1,bzero,z0x0]
        ·linarith only[erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,h.q.hr,d2x0,ut,d5x0,h.q.hL,z0x1,d1x2,h.limit,d0x1,bzero,z0x0]
        ·linarith only[h.q.hv.1,erz,h.q.hc,ezr,h.limit,d5x1,d2x0,h.q.hr,d5x0,h.q.hL,z0x1,d1x2,h.q.he.1,d0x1,bzero,z0x0]
        ·linarith only[h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d4x2,d2x0,ut,d5x0,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
        ·linarith only[h.q.hv.2,h.q.hr,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,d2x0,d5x0,h.q.hL,z0x1,d1x2,h.limit,d0x1,bzero,z0x0]
        ·linarith only[d2x0,h.limit,erz,h.q.hv.2,h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,d5x0,h.q.hL,z0x1,d1x2,ezr,d0x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d4x1]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d7x0,d4x1]
          ·linarith only[h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d6x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x2,d7x0,d0x1,bzero,z0x0]
          ·linarith only[erz,h.q.hr,ez,h.q.hc,h.q.he.1,h.q.hv.1,d2x0,ut,d7x0,h.q.hL,z0x1,d1x2,h.limit,d0x1,bzero,z0x0]
          ·linarith only[d7x1,h.q.he.1,h.q.hc,ezr,h.limit,erz,d2x0,h.q.hr,d7x0,h.q.hL,z0x1,d1x2,h.q.hv.1,d0x1,bzero,z0x0]
          ·linarith only[re,h.q.hv.1,d4x3,h.q.hr,h.q.hc,erz,d2x0,ut,d7x0,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
          ·linarith only[h.q.hr,ez,h.limit,d2x0,h.q.hc,erz,ezr,h.q.he.1,d7x0,h.q.hL,z0x1,d1x2,h.q.hv.1,d0x1,bzero,z0x0]
          ·linarith only[ezr,h.q.he.1,h.limit,d2x0,h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,d7x0,h.q.hL,z0x1,d1x2,erz,d0x1,bzero,z0x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d2x0,d7x0]
          ·exfalso;linarith only[d4x1,d7x0]
          ·linarith only[d6x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x2,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.2,h.q.hv.1,h.limit,h.q.hr,h.q.hc,erz,d2x0,h.q.he.1,d7x0,h.q.hL,z0x1,d1x2,ut,d0x1,bzero,z0x0]
          ·linarith only[d7x1,erz,ez,h.q.hc,h.q.he.1,h.q.hr,h.q.hv.1,d2x0,h.limit,h.q.hL,z0x1,d1x2,ut,d0x1,bzero,z0x0]
          ·linarith only[erz,h.q.he.1,d4x3,h.q.hc,h.q.hv.1,ezr,d2x0,d7x0,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.2,h.q.he.1,h.q.hr,h.q.hc,ut,h.limit,h.q.hv.1,d2x0,d7x0,h.q.hL,z0x1,d1x2,erz,d0x1,bzero,z0x0]
          ·linarith only[h.q.he.1,h.limit,erz,h.q.hc,ut,h.q.hv.2,h.q.hv.1,d2x0,d7x0,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,erz,h.q.hc,h.q.hv.1,ezr,d2x0,d4x3,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d7x0,d4x1]
          ·linarith only[h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d4x3,d2x0,h.q.hv.1,d6x0,h.q.hL,z0x1,d1x2,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.1,h.limit,h.q.he.1,h.q.hc,erz,d7x0,d2x0,ut,h.q.hv.2,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[erz,h.q.he.1,d7x1,h.q.hc,h.limit,ez,h.q.hv.1,d2x0,h.q.hr,h.q.hL,z0x1,d1x2,ut,d0x1,bzero,z0x0]
          ·linarith only[h.q.hv.1,d4x3,erz,h.q.hc,h.q.hr,d7x0,re,d2x0,ut,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
          ·linarith only[erz,h.q.he.1,h.q.hv.2,h.q.hc,ut,h.limit,h.q.hv.1,d2x0,d7x0,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[h.q.he.1,h.limit,erz,h.q.hc,ut,h.q.hv.2,h.q.hv.1,d2x0,d7x0,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
         ·linarith only[h.q.he.1,h.limit,erz,h.q.hc,ut,h.q.hv.2,h.q.hv.1,d2x0,d6x0,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
        ·linarith only[d5x0,ez,erz,h.q.hc,h.q.hi,d2x0,h.q.he.2,re,d4x3,h.q.hL,z0x1,d1x2,ezr,d0x1,bzero,z0x0]
       ·linarith only[re,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·linarith only[hz.hw,ut,h.q.he.1,h.q.hc,d5x0,h.q.hr,d2x0,erz,h.q.hL,z0x1,d1x2,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,erz,d2x0,ut,h.limit,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
         ·linarith only[ezr,erz,h.q.hr,h.q.hc,h.q.he.1,d6x1,d2x0,h.limit,h.q.hv.2,h.q.hL,z0x1,d1x2,h.q.hv.1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hv.2,re,h.q.hc,h.q.hv.1,ezr,d2x0,d4x3,h.q.hL,z0x1,d1x2,erz,d0x1,bzero,z0x0]
         ·linarith only[erz,ez,h.q.he.1,h.q.hv.1,h.q.hc,h.limit,ezr,d2x0,d6x0,h.q.hL,z0x1,d1x2,re,d0x1,bzero,z0x0]
         ·linarith only[erz,ez,h.limit,d2x0,h.q.hc,h.q.he.1,ezr,re,d6x0,h.q.hL,z0x1,d1x2,h.q.hv.1,d0x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·linarith only[d5x1,h.q.hr,erz,h.q.hc,ezr,d2x0,h.q.hv.1,d6x0,h.q.hL,z0x1,d1x2,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[h.limit,ut,h.q.hr,h.q.hc,d6x0,erz,d2x0,h.q.hv.1,h.q.hv.2,h.q.hL,z0x1,d1x2,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[d6x1,h.limit,h.q.hr,erz,h.q.hc,ezr,d2x0,h.q.hv.1,h.q.hv.2,h.q.hL,z0x1,d1x2,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
         ·linarith only[erz,h.q.he.1,h.q.hr,h.q.hc,ezr,h.q.hv.2,d2x0,h.q.hv.1,d6x0,h.q.hL,z0x1,d1x2,h.limit,d0x1,bzero,z0x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,d6x0,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d6x0,d4x1]
         ·linarith only[d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,d4x3,h.q.hL,z0x1,d1x2,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.q.hr,ut,erz,h.q.hv.2,h.q.hc,d6x0,h.q.hv.1,d2x0,h.limit,h.q.hL,z0x1,d1x2,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[h.q.he.1,h.limit,h.q.hr,erz,h.q.hc,ezr,d6x1,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x2,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[hz.hw,h.q.hv.1,h.q.hv.2,h.q.hc,erz,d6x0,h.q.hr,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
         ·linarith only[hz.hw,ez,h.q.hv.1,h.q.hc,ezr,h.limit,erz,d2x0,un,d6x0,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
         ·linarith only[hz.hw,h.q.hv.1,h.q.hc,ezr,h.limit,erz,d2x0,un,d6x0,h.q.hL,z0x1,d1x2,ez,d0x1,bzero,z0x0]
        ·linarith only[d5x0,d2x0,ez,h.q.hc,h.q.hv.1,erz,ezr,hz.hw,h.limit,h.q.hL,z0x1,d1x2,un,d0x1,bzero,z0x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d4x1]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d6x0,d4x1]
         ·linarith only[hz.hw,ut,h.q.he.1,h.q.hc,d5x0,h.q.hr,d2x0,erz,h.q.hL,z0x1,d1x2,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,erz,d2x0,ut,h.limit,h.q.hL,z0x1,d1x2,d0x1,bzero,z0x0]
         ·linarith only[d6x1,h.q.hr,h.q.hc,h.q.hv.1,h.q.he.1,ezr,d2x0,h.limit,h.q.hv.2,h.q.hL,z0x1,d1x2,erz,d0x1,bzero,z0x0]
         ·linarith only[d6x0,erz,d2x0,h.q.hv.1,h.q.hc,h.q.he.1,ez,re,d4x3,h.q.hL,z0x1,d1x2,ezr,d0x1,bzero,z0x0]
         ·linarith only[d6x0,ez,h.q.hv.1,h.q.hc,erz,h.q.he.1,ezr,d2x0,h.limit,h.q.hL,z0x1,d1x2,re,d0x1,bzero,z0x0]
         ·linarith only[d6x0,ez,d2x0,h.q.hc,erz,h.q.he.1,ezr,re,h.limit,h.q.hL,z0x1,d1x2,h.q.hv.1,d0x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·linarith only[d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x2,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.q.hv.2,ut,h.q.hr,h.q.hc,h.q.he.1,d6x0,d2x0,erz,h.limit,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
         ·linarith only[d6x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x2,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,erz,h.q.hc,h.q.hv.2,hz.hw,d2x0,ut,h.limit,h.q.hL,z0x1,d1x2,h.q.hr,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.hv.1,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.limit,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
        ·linarith only[d5x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d2x0,d6x0]
         ·exfalso;linarith only[d6x0,d4x1]
         ·linarith only[d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,d4x3,h.q.hL,z0x1,d1x2,d6x0,d0x1,bzero,z0x0]
         ·linarith only[h.q.hr,ut,erz,h.q.hv.2,h.q.hc,d6x0,h.q.hv.1,d2x0,h.limit,h.q.hL,z0x1,d1x2,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[h.q.he.1,erz,h.q.hr,h.limit,h.q.hc,ezr,d6x1,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x2,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[d6x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
         ·linarith only[d6x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.limit,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
         ·linarith only[d6x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.limit,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
        ·linarith only[d5x0,ez,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.limit,h.q.hL,z0x1,d1x2,hz.hw,d0x1,bzero,z0x0]
     ·linarith only[hz.hw,re,az,ez,h.q.hc,bone,ezr,h.pay.pos,erz,h.q.hv.1,d2x2,h.q.hL,z0x1,d1x2,d0x1,z0x0]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d4x1,h.pay.pos,d2x0,ut,h.q.hL,z0x1,d1x1,d3x0,d0x2,bzero,z0x0]
       ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d4x3,h.q.hL,z0x1,d1x1,h.limit,d0x2,bzero,z0x0]
       ·linarith only[d3x0,h.q.hv.1,h.q.hc,ezr,erz,ez,d2x0,un,d4x3,h.q.hL,z0x1,d1x1,h.limit,d0x2,bzero,z0x0]
       ·linarith only[re,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x1,h.q.hr,d0x2,bzero,z0x0]
       ·linarith only[h.limit,ez,d3x0,h.q.hc,ezr,d2x0,erz,h.q.hv.1,un,d4x3,h.q.hL,z0x1,d1x1,d0x2,bzero,z0x0]
       ·linarith only[ez,h.limit,h.q.hv.1,h.q.hc,ezr,d3x0,erz,d2x0,d4x3,h.q.hL,z0x1,d1x1,un,d0x2,bzero,z0x0]
      ·exfalso;linarith only[d2x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[h.limit,ez,ezr,d2x0,h.q.hc,d4x1,un,re,d3x0,h.q.hL,z0x1,d1x1,h.q.hi,d0x2,bzero,z0x0]
       ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d4x3,h.q.hL,z0x1,d1x1,h.limit,d0x2,bzero,z0x0]
       ·linarith only[h.q.he.2,h.q.hv.1,erz,h.q.hc,h.q.hi,d2x0,ezr,un,d4x3,h.q.hL,z0x1,d1x1,h.limit,d0x2,bzero,z0x0]
       ·linarith only[re,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x1,h.q.hr,d0x2,bzero,z0x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.he.1,h.q.hc,h.q.hr,d5x0,erz,d2x0,ut,h.limit,h.q.hL,z0x1,d1x1,d0x2,bzero,z0x0]
        ·linarith only[d5x1,h.limit,h.q.hr,erz,h.q.hc,ezr,d2x0,h.q.hv.1,h.q.hv.2,h.q.hL,z0x1,d1x1,h.q.he.1,d0x2,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,d4x3,h.q.hL,z0x1,d1x1,d0x2,bzero,z0x0]
        ·linarith only[d5x0,ez,hz.hw,h.q.hc,ezr,h.q.hv.1,erz,d2x0,un,h.limit,h.q.hL,z0x1,d1x1,d0x2,bzero,z0x0]
        ·linarith only[d5x0,d2x0,ez,h.q.hc,h.q.hv.1,erz,ezr,hz.hw,h.limit,h.q.hL,z0x1,d1x1,un,d0x2,bzero,z0x0]
       ·linarith only[d3x0,ez,h.q.hv.1,h.q.hc,ezr,erz,d2x0,un,d4x3,h.q.hL,z0x1,d1x1,h.limit,d0x2,bzero,z0x0]
     ·linarith only[hz.hw,re,az,ez,h.q.hc,bone,ezr,h.pay.pos,erz,h.q.hv.1,d2x2,h.q.hL,z0x1,d1x1,d0x2,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d4x1,h.pay.pos,d2x0,ut,h.q.hL,z0x1,d1x2,d3x0,d0x2,bzero,z0x0]
       ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,h.limit,d0x2,bzero,z0x0]
       ·linarith only[d3x0,h.q.hv.1,h.q.hc,ezr,erz,ez,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,h.limit,d0x2,bzero,z0x0]
       ·linarith only[re,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,h.q.hr,d0x2,bzero,z0x0]
       ·linarith only[h.limit,ez,d3x0,h.q.hc,ezr,d2x0,erz,h.q.hv.1,un,d4x3,h.q.hL,z0x1,d1x2,d0x2,bzero,z0x0]
       ·linarith only[ez,h.limit,h.q.hv.1,h.q.hc,ezr,d3x0,erz,d2x0,d4x3,h.q.hL,z0x1,d1x2,un,d0x2,bzero,z0x0]
      ·exfalso;linarith only[d2x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[h.limit,ez,ezr,d2x0,h.q.hc,d4x1,un,re,d3x0,h.q.hL,z0x1,d1x2,h.q.hi,d0x2,bzero,z0x0]
       ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,h.limit,d0x2,bzero,z0x0]
       ·linarith only[h.q.he.2,h.q.hv.1,erz,h.q.hc,h.q.hi,d2x0,ezr,un,d4x3,h.q.hL,z0x1,d1x2,h.limit,d0x2,bzero,z0x0]
       ·linarith only[re,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,d4x3,h.q.hL,z0x1,d1x2,h.q.hr,d0x2,bzero,z0x0]
       ·linarith only[d3x0,ez,h.q.hv.1,h.q.hc,ezr,erz,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,h.limit,d0x2,bzero,z0x0]
       ·linarith only[d3x0,ez,h.q.hv.1,h.q.hc,ezr,erz,d2x0,un,d4x3,h.q.hL,z0x1,d1x2,h.limit,d0x2,bzero,z0x0]
     ·linarith only[hz.hw,re,az,ez,h.q.hc,bone,ezr,h.pay.pos,erz,h.q.hv.1,d2x2,h.q.hL,z0x1,d1x2,d0x2,z0x0]
  ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d2x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.1,bone,ezr,h.q.hL,z0x1,d1x1,d0x1,h.pay.floor,z0x0]
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d4x0,d3x0]
       ·linarith only[d2x0,h.limit,ez,ezr,d3x0,h.q.hc,d4x1,un,re,h.q.hL,z0x1,d1x1,h.q.hi,d0x1,bzero,z0x0]
       ·linarith only[d4x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d3x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d0x1,bzero,z0x0]
       ·linarith only[d4x3,ezr,ez,erz,h.q.hc,h.q.hi,d3x0,h.q.he.2,re,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
       ·linarith only[d4x3,re,ez,h.q.hr,erz,h.q.hc,d4x2,h.q.hv.1,d3x0,ut,h.q.hL,z0x1,d1x1,d0x1,bzero,z0x0]
       ·linarith only[d4x3,d2x0,ez,h.q.he.2,h.q.hc,ezr,h.q.hi,d3x0,un,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
       ·linarith only[d4x3,erz,ez,h.q.hi,h.q.hc,ezr,d3x0,un,h.q.he.2,h.q.hL,z0x1,d1x1,h.limit,d0x1,bzero,z0x0]
      ·linarith only[d3x2,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.1,bone,h.q.hL,z0x1,d1x1,ezr,d0x1,d2x0,z0x0]
  ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[az,h.q.he.1,d2x0,hz.hw,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.1,bone,ezr,h.q.hL,z0x1,d1x1,d0x1,h.pay.floor,z0x0]
     ·linarith only[d2x0,h.q.hr,ez,az,hz.hw,h.q.hc,erz,h.q.hv.1,bone,h.q.hL,z0x1,d1x1,ezr,d0x1,bzero,z0x0]
  ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·exfalso;linarith only[d3x0,h.q.hv.1,kwz,ez,z0x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[d4x0,d3x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,d5x0,h.q.hL,z0x1,d1x2,h.q.he.2,d0x2,bzero,d0x0]
        ·linarith only[d4x0,d3x0,d2x0,h.q.hc,h.b0,d5x0,h.q.hi,h.pay.pos,bone,h.so,h.q.hL,z0x1,d1x2,h.q.he.2,d0x2,d0x0]
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·exfalso;linarith only[d4x1,d5x0]
        ·linarith only[bone,d4x2,d3x0,h.q.hc,d4x4,d5x2,h.pay.pos,d2x0,ez,h.q.hL,z0x1,d1x2,um,d0x2,h.q.he.2,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[kz,ez,h.q.hi,h.q.hc,kwz,h.pay.pos,uv,d2x4,h.q.hL,z0x1,d1x2,d2x0,d0x2,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,kwz,ez,d3x0,z0x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·linarith only[d4x0,d3x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,bone,h.q.hL,z0x1,d1x2,h.q.he.2,d0x2,bzero,d0x0]
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·exfalso;linarith only[d5x0,d4x1]
        ·linarith only[d4x2,d3x0,h.q.hc,d4x4,d5x2,h.pay.pos,d2x0,ez,bone,h.q.hL,z0x1,d1x2,um,d0x2,h.q.he.2,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[kz,ez,h.q.hi,h.q.hc,kwz,h.pay.pos,uv,d2x4,h.q.hL,z0x1,d1x2,d2x0,d0x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[kz,kwz,h.q.hi,h.q.hc,ez,uk,h.pay.pos,bone,h.q.hL,z0x1,d1x2,uv,d0x2,bzero,z0x0]
    ·linarith only[kz,kwz,h.q.hi,h.q.hc,ez,uk,h.pay.pos,bone,h.q.hL,z0x1,d1x2,uv,d0x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x1,kz,d0x1,bzero,d0x0]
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
    ·linarith only[uk,d1x0,h.q.he.2,h.q.hi,h.pay.floor,h.q.hc,av,h.q.hv.2,h.pay.pos,bone,h.q.hL,z0x1,d0x1,h.q.hK,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.q.hL,z0x1,d0x1,jetCost,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.hv.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hc,h.b0,h.q.he.2,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.hv.1,jetCost,bzero,hg]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·rcases step53 k (14) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·exfalso;linarith only[h.so,z0x0,d3x0,h.q.ha,d4x0,h.b0,h.q.hv.1,d1x0,hg]
       ·linarith only[z0x0,h.so,h.q.he.2,h.q.ha,d4x0,h.q.hc,h.b0,h.q.hv.1,d1x0,h.pay.pos,av,d2x0,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[d3x0,z0x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,d2x0,d4x0,h.q.hL,z0x1,d0x2,h.so,jetCost,bzero,hg]
       ·linarith only[h.so,z0x0,h.q.he.2,h.q.hi,av,h.q.hc,h.b0,d4x1,d1x0,h.pay.pos,d4x0,d2x0,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
     ·rcases step53 k (14) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·exfalso;linarith only[z0x0,d3x0,h.q.ha,h.b0,h.q.hv.1,d1x0,d4x0,h.so,hg]
       ·linarith only[av,z0x0,h.so,d2x0,h.q.ha,d4x0,h.q.hc,h.b0,h.q.hv.2,d1x0,h.pay.pos,bone,h.q.he.2,h.q.hL,z0x1,d0x2,jetCost,hg]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[d3x0,z0x0,h.q.he.2,d2x0,h.q.ha,av,h.q.hc,d4x0,d1x0,h.pay.pos,h.q.hi,bone,h.q.hL,z0x1,d0x2,jetCost,hg]
       ·exfalso;linarith only[d2x0,d4x4,un]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,h.q.he.2,h.q.hc,h.b0,hg,h.q.hv.2,uv,bone,d0x1,z0x2,d0x2,h.q.hv.1,jetCost,bzero,z0x0]
    ·linarith only[h.pay.pos,h.so,d1x0,z0x0,her,h.q.hi,h.q.hc,h.b0,av,hg,un,bone,d0x1,z0x2,d0x2,jetCost,bzero,h.q.hv.1]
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
   ·obtain ⟨d0x0,d0x1⟩:=jetCell
    obtain ⟨d1x0,d1x1⟩:=mixCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,d0x0,wax1,d1x1,d0x1,lmu,bzero,hg]
    ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,d0x0,wax1,d1x1,h.q.hv.1,d0x1,lmu,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,wax3,d0x0,hg,d1x3,d0x3,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,wax3,d0x0,hg,d1x3,h.q.hv.1,d0x3,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,hg,d2x0,d1x3,d0x3,lmu,bzero,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,hg,d2x0,d1x3,h.q.hv.1,d0x3,lmu,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=mixCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hi,h.so,ie,d2x0,g0x0,h.b0,h.q.he.1,uk,h.pay.pos,av,bone,d0x2,cm,d1x2,re,lmu,bzero,wax2]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·linarith only[hk,h.q.hs,ue,d6x0,g0x0,h.q.he.1,h.q.hi,h.pay.pos,d5x0,d0x2,cm,d1x2,wax0,ur,bzero,wax2]
      ·have vr:=hv d6x0
       linarith only[h.so,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,d5x0,d0x2,cm,d1x2,wax0,rv,d6x0,bzero,wax2]
     ·linarith only[h.so,hk,d5x0,h.q.hi,g0x0,h.b0,re,h.q.hv.1,h.pay.pos,bone,ue,d0x2,cm,d1x2,wax0,rv,wax2]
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
     ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hv.1,h.b0,h.q.he.2,cm,h.pay.pos,av,bone,y2,hL,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,rv,d0x0,h.so,h.b0,un,h.q.he.1,bone,y,h.q.hi,re,lmu3,h.pay.pos,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,h.q.hv.1,d0x0,h.so,h.b0,un,h.q.he.2,lmu2,bone,y2,h.q.hi,lmu3,y,h.pay.pos,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,d1x0,rv,d0x0,h.so,h.b0,uk,h.q.he.1,bone,y2,h.q.hi,re,y,h.pay.pos,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d0x0,h.q.hv.1,d1x0,h.so,h.b0,un,h.q.he.2,lmu3,bone,h.q.hi,lmu2,y,y2,d2x0,av,y3,h.pay.pos,bzero,g0x0]
     ·linarith only[cm,hk,rv,d1x0,h.so,h.b0,un,h.q.he.1,bone,y,h.q.hi,re,lmu2,h.pay.pos,y2,av,y3,d2x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d0x0,h.q.hv.1,d2x0,h.so,h.b0,un,h.q.he.2,lmu3,bone,y2,h.q.hi,lmu,y,h.pay.pos,av,y3,d1x0,bzero,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·rcases nearDiv53 nuq3 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.he.2,h.b0,d3x1,h.pay.pos,uv,bone,y2,d4x0,y,lmu3,d2x0,h.q.hv.1,y3,d1x0,bzero,g0x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·linarith only[uk,d4x0,d5x0,hk,h.q.he.1,h.q.hi,h.pay.pos,d6x0,d3x1,y2,ur,y,d2x0,ue,y3,d1x0,bzero,g0x0]
         ·linarith only[hk,d4x0,h.q.hr,d6x0,d5x0,h.q.hs,re,h.q.hi,h.pay.pos,bone,d3x1,y2,ue,y,d2x0,y3,d1x0,g0x0]
        ·have vr:=hv d5x0
         linarith only[h.so,d4x0,ut,hk,h.b0,h.q.hi,h.q.he.2,h.pay.pos,d5x0,d5x4,d3x1,y2,rv,y,d2x0,y3,d1x0,bzero,g0x0]
      ·rcases nearDiv53 nuq3 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.so,d3x1,h.q.hv.2,d0x0,hk,h.b0,h.q.he.2,h.pay.pos,uv,bone,y2,d4x0,y,lmu3,d2x0,h.q.hv.1,y3,d1x0,bzero,d3x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·linarith only[uk,d4x0,d5x0,d3x1,h.q.he.1,h.q.hi,h.pay.pos,d6x0,hk,y2,ur,y,d2x0,ue,y3,d1x0,bzero,d3x0]
         ·linarith only[hk,d4x0,h.q.hr,d6x0,d5x0,d3x1,re,h.q.hi,h.pay.pos,bone,h.q.hs,y2,ue,y,d2x0,y3,d1x0,d3x0]
        ·have vr:=hv d5x0
         linarith only[h.so,d4x0,ut,d3x1,h.b0,h.q.hi,h.q.he.2,h.pay.pos,d5x0,d5x4,hk,y2,rv,y,d2x0,y3,d1x0,bzero,d3x0]
      ·linarith only[h.so,hk,h.q.hi,d3x1,d0x0,h.b0,ur,h.pay.pos,uv,bone,y2,rv,y,lmu3,d2x0,ue,y3,d1x0,bzero,d3x0]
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
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=mixCell
    linarith only[hw,high.eq,bone,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,av,hg,la,h.pay.pos,wax1,wax2,d1x2,d0x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=jetCell
    obtain ⟨d1x0,d1x1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (14) with d4x0|d4x0
      ·rcases step53 r (28) with d5x0|d5x0
       ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,d5x0,h.b0,h.q.hv.2,hg,wax0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[hg,d5x0,av,h.pay.pos,la,h.q.hc,h.b0,d6x0,d3x0,wax0,high.eq,d2x0,h.q.hL,wax1,d1x1,d0x1,bzero,d4x0]
        ·exfalso;linarith only[hg,d4x0,d6x3,wax0,d6x1,high.eq,h.q.he.2]
      ·linarith only[d4x0,d3x0,h.so,h.q.hi,cm,g0x0,h.b0,wax0,h.pay.pos,uv,d2x0,h.q.hL,wax1,d1x1,d0x1,bzero,ie]
     ·rcases step53 r (30) with d4x0|d4x0
      ·linarith only[h.q.hv.1,high.eq,h.q.he.2,h.so,d3x2,h.pay.pos,h.q.hc,d4x0,wax0,hg,h.b0,um,d2x0,h.q.hL,wax1,d1x1,d0x1,bzero]
      ·linarith only[h.q.he.2,d4x0,d2x0,cm,uv,g0x0,h.b0,wax0,h.so,h.q.hi,h.q.hv.1,h.q.hL,wax1,d1x1,h.pay.pos,d0x1,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (14) with d3x0|d3x0
     ·rcases step53 r (28) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.q.hv.2,h.q.ha,d4x0,h.b0,hg,h.so,h.q.hv.1,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[hg,d2x0,av,h.pay.pos,la,h.q.hc,h.b0,d5x0,h.q.ha,wax0,high.eq,bone,h.q.hL,wax1,d1x1,d0x1,d4x0,d3x0]
       ·exfalso;linarith only[d5x4,un,d2x0]
     ·linarith only[d2x0,h.q.he.2,h.q.hi,bone,g0x0,h.b0,wax0,h.pay.pos,uv,d3x0,h.q.hL,wax1,d1x1,h.so,d0x1,cm,ie]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases step53 r (25) with d4x0|d4x0
      ·linarith only[d4x0,high.eq,h.b0,h.q.hv.1,h.q.hv.2,h.q.hc,h.so,h.pay.pos,hg,la,av,d2x0,wax1,wax3,d1x3,d0x3,bzero,wax0]
      ·linarith only[d4x0,h.so,la,d2x0,h.q.hi,av,h.q.hc,h.b0,hg,h.pay.pos,high.eq,d3x0,wax1,wax3,d1x3,d0x3,bzero,wax0]
     ·linarith only[uv,high.eq,h.so,d3x2,h.q.hi,h.q.hc,h.q.he.2,hg,h.pay.pos,h.q.hv.1,d2x0,wax1,wax3,d1x3,h.b0,d0x3,bzero,wax0]
    ·rcases step53 r (25) with d3x0|d3x0
     ·linarith only[bone,high.eq,h.b0,un,h.q.ha,d2x0,h.q.hc,h.so,h.pay.pos,hg,la,av,wax1,wax3,d1x3,d0x3,d3x0,wax0]
     ·linarith only[d3x0,h.so,la,un,bone,av,h.q.hc,h.b0,hg,d2x0,high.eq,h.pay.pos,wax1,wax3,d1x3,d0x3,h.q.hi,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases step53 r (22) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d5x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
       ·exfalso;linarith only[ie,high.eq,h.q.hv.1,d4x0,h.q.ha,h.so,h.b0,hg,d5x0,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.he.2,h.q.hi,d4x0,d3x0,g0x0,h.b0,d5x0,cm,h.pay.pos,h.so,d2x0,h.q.hL,wax2,d1x2,d0x2,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[high.eq,d5x1,h.q.he.2,d5x3,hg,d6x0,wax0]
        ·linarith only[high.eq,h.pay.floor,d5x0,uv,cm,h.q.hi,g0x0,d6x0,ie,d2x0,h.q.hL,wax2,d1x2,d5x1,d0x2,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
      ·exfalso;linarith only[h.so,h.b0,h.q.hv.1,d3x2,high.eq,d4x0,h.q.he.2,hg,h.q.hv.2,wax0]
      ·rcases step53 k (21) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.pay.pos,h.so,g0x0,h.b0,d5x0,ie,d4x0,um,d2x0,h.q.hL,wax2,d1x2,cm,d0x2,bzero,wax0]
       ·linarith only[d5x0,d4x0,high.eq,d3x2,g0x0,uv,cm,h.q.hi,d3x1,d2x0,h.q.hL,wax2,d1x2,h.pay.pos,d0x2,bzero,wax0]
    ·rcases step53 r (22) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
      ·exfalso;linarith only[d4x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,h.q.hv.2,h.q.hv.1,wax0]
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.ha,h.so,h.b0,hg,d4x0,ie,d3x0,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[d2x0,h.q.hi,d3x0,h.so,g0x0,h.b0,d4x0,cm,h.pay.pos,d5x0,bone,h.q.hL,wax2,d1x2,d0x2,h.q.he.2,wax0]
       ·linarith only[d2x0,high.eq,h.q.hi,h.so,d5x2,d4x0,h.q.hc,h.b0,h.pay.pos,hg,um,h.q.hL,wax2,d1x2,bone,d0x2,h.q.he.2,wax0]
      ·exfalso;linarith only[d2x0,d4x4,un]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
    rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[d3x1,high.w2,h.pay.floor,d2x0,lm,g0x0,ie,bone,h.pay.pos,cm,av,wax1,wax2,d1x2,d0x2,high.eq,wax0]
     ·rcases step53 p (53) with d4x0|d4x0
      ·linarith only[d3x3,h.q.hv.1,h.q.hv.2,d3x1,h.q.he.2,high.eq,g0x0,cm,d3x0,ut,wax1,wax2,d1x2,d4x0,d0x2,bzero,wax0]
      ·rcases step53 e (0) with d5x0|d5x0
       ·linarith only[d3x3,h.q.hi,d3x1,d5x0,h.q.ha,high.eq,g0x0,cm,ie,d3x0,ut,wax1,wax2,d1x2,d0x2,bzero,wax0]
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith only[d6x0,lm,high.w2,high.eq,d5x0,g0x0,av,d4x0,cm,d3x0,h.q.hv.2,wax1,wax2,d1x2,d0x2,bzero,wax0]
        ·linarith only[d3x3,d2x0,d3x2,d6x0,h.q.ha,high.eq,g0x0,cm,d5x0,d3x0,ut,wax1,wax2,d1x2,d0x2,bzero,wax0]
     ·linarith only[d3x3,high.eq,cm,h.q.ha,g0x0,h.q.he.2,d3x1,lm,d3x0,ut,wax1,wax2,d1x2,d2x0,d0x2,bzero,wax0]
     ·linarith only[d3x3,h.q.hv.1,d3x1,high.eq,ie,g0x0,lm,cm,h.q.he.1,d3x0,ut,wax1,wax2,d1x2,d0x2,bzero,wax0]
     ·linarith only[d3x3,h.q.hv.1,cm,h.q.he.1,high.eq,g0x0,ie,d3x1,lm,d3x0,ut,wax1,wax2,d1x2,d0x2,bzero,wax0]
    ·rcases h.mains60 high with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exfalso;linarith only[d3x0,d2x4]
     ·linarith only[d3x3,d2x0,high.w2,h.q.hi,high.eq,g0x0,cm,h.q.he.2,uv,d2x4,wax1,wax2,d1x2,d2x1,d0x2,bzero,wax0]
     ·exfalso;linarith only[high.w2,h.q.hi,d2x0,h.q.he.2,d3x2,d2x1]
     ·exfalso;linarith only[d2x0,ie,d3x1,high.w2,d2x1]
     ·exfalso;linarith only[d2x0,d3x1,ie,high.w2,d2x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=jetCell
     obtain ⟨d1x0,d1x1⟩:=mixCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,high.w2,h.q.hv.2,h.pay.floor,ie,g0x0,lm,cm,bone,av,h.q.hL,y7,d1x1,uv,d0x1,high.eq,wax0]
     ·linarith only[d2x3,h.q.hv.1,h.q.he.2,high.eq,lm,d2x1,g0x0,cm,d2x0,ut,h.q.hL,y7,d1x1,high.w2,d0x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.2,cm,high.w5,high.w2,g0x0,h.q.he.2,ut,uv,d2x0,h.q.hL,y7,d1x1,high.eq,d0x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,cm,high.eq,ie,d2x1,g0x0,h.q.he.1,lm,d2x0,ut,h.q.hL,y7,d1x1,d0x1,bzero,wax0]
     ·linarith only[d2x3,cm,h.q.he.1,d2x1,high.eq,g0x0,h.q.hv.1,lm,d2x0,ut,h.q.hL,y7,d1x1,ie,d0x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=jetCell
     obtain ⟨d1x0,d1x1⟩:=mixCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.hv.2,high.w2,ie,g0x0,cm,high.eq,lm,bone,h.q.hL,wax1,d1x1,uv,d0x1,h.pay.floor,ge8]
     ·linarith only[d2x3,high.eq,high.w2,d2x1,lm,h.q.hv.1,g0x0,cm,h.q.he.2,d2x0,ut,h.q.hL,wax1,d1x1,d0x1,bzero,ge8]
     ·linarith only[d2x3,h.q.he.2,cm,high.w5,h.q.hv.2,g0x0,high.w2,ut,uv,d2x0,h.q.hL,wax1,d1x1,high.eq,d0x1,bzero,ge8]
     ·linarith only[d2x3,lm,h.q.he.1,high.eq,ie,d2x1,g0x0,h.q.hv.1,cm,d2x0,ut,h.q.hL,wax1,d1x1,d0x1,bzero,ge8]
     ·linarith only[d2x3,h.q.hv.1,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,wax1,d1x1,ie,d0x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,high.eq,la,g0x1,h.q.ha,d1x0,h.b0,h.q.he.1,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,y3,bzero,g0x0]
    ·linarith only[la,h.so,h.q.hv.1,g0x1,high.eq,h.q.ha,h.b0,h.pay.pos,g0x0,h.q.he.1,av,bone,d1x1,y,y2,y3,bzero,d1x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.mains60 high with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.2,h.q.ha,d4x0,g0x0,lm,h.q.hv.1]
       ·rcases step53 r (42) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,d3x1,h.q.ha,d4x0,d5x0,g0x0]
        ·rcases step53 p (25) with d6x0|d6x0
         ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
          ·linarith only[d3x3,high.eq,d5x0,g0x1,d7x0,d0x0,g0x0,d3x2,h.pay.pos,d2x0,ut,h.q.hL,y,y2,y3,bzero,d1x0]
          ·linarith only[d3x3,high.eq,d3x1,g0x1,d7x0,d0x0,g0x0,h.q.he.1,h.q.hi,d2x0,ut,h.q.hL,y,y2,y3,bzero,d1x0]
         ·rcases step53 k (45) with d7x0|d7x0
          ·linarith only[g0x0,h.q.hv.2,d5x0,g0x1,d3x1,high.eq,d6x0,d3x2,d7x0,d2x0,ut,h.q.hL,y,y2,y3,bzero,d1x0]
          ·linarith only[d3x3,high.eq,g0x1,ut,d5x0,h.q.hi,g0x0,h.q.ha,d7x0,d2x0,d0x0,h.q.hL,y,y2,y3,bzero,d3x2]
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (45) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,g0x0,lm,d4x0,d0x0,d3x1,d5x0,d1x0]
        ·linarith only[d3x3,g0x1,g0x0,h.q.ha,d5x0,d0x0,h.q.he.2,lm,d2x0,ut,h.q.hL,y,y2,h.q.hi,y3,bzero,high.eq]
       ·exfalso;linarith only[d4x0,d0x0,h.q.he.2,d3x1]
      ·linarith only[d3x3,h.q.hv.1,g0x0,h.q.he.1,ie,lm,g0x1,high.eq,d2x0,ut,h.q.hL,y,y2,d3x1,y3,bzero,d1x0]
      ·linarith only[d3x3,g0x1,high.eq,g0x0,lm,h.q.hv.1,ie,d3x1,h.q.he.1,d2x0,ut,h.q.hL,y,y2,y3,bzero,d1x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[d2x2,g0x1,bone,ie,high.eq,d0x0,g0x0,d3x1,lm,high.w2,av,h.q.hL,y,y2,y3,h.q.hi,d1x0]
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[high.eq,av,g0x1,h.q.hi,d0x1,d1x0,h.b0,h.so,ut,h.pay.pos,d0x4,h.q.he.2,h.q.hL,y,y2,y3,bzero,g0x0]
    ·linarith only[h.so,h.q.he.2,h.pay.pos,g0x1,high.eq,d0x1,ut,h.b0,g0x0,h.q.hi,uv,d0x4,d1x1,y,y2,y3,bzero,d1x0]
    ·linarith only[d1x0,h.pay.floor,h.q.hv.2,g0x1,high.eq,h.q.he.2,g0x0,high.w2,uv,d0x4,h.q.hL,y,y2,d0x1,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,la,d0x0,h.q.ha,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,y3,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[h.pay.pos,g0x1,h.so,h.q.hv.1,d3x0,high.eq,la,h.b0,h.q.he.1,g0x0,av,d1x0,d0x1,y,y2,y3,bzero,d0x0]
      ·linarith only[g0x1,h.q.hi,d3x2,high.eq,h.so,h.pay.pos,d2x0,g0x0,h.b0,um,d1x0,d0x1,y,y2,h.q.he.2,y3,bzero,d0x0]
     ·linarith only[g0x0,h.q.hi,h.pay.pos,uv,high.eq,high.w2,h.q.he.2,cm,d2x0,d1x0,d0x1,y,y2,d2x1,y3,bzero,d0x0]
    ·linarith only[d1x0,g0x1,lm,av,la,high.eq,high.w2,h.b0,bone,g0x0,un,h.pay.pos,d0x1,y,y2,y3,h.q.he.1,d0x0]
   ·linarith only[d0x0,g0x0,uv,lm,high.eq,ie,h.pay.floor,cm,high.w2,av,bone,h.q.hL,y,y2,h.q.he.2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,g0x1,lm,h.b0,h.q.hi,h.so,h.pay.pos,bone,h.q.he.2,h.q.hL,y,y2,y3,bzero,g0x0]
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
theorem G128Jet73psiex149a0n0L:JRules72 .e .psi 128 ⟨584837178112,584837178112,-1121950720000,159541841888,401433518112,-560975360000,-107686386720,0,450865516222,1121950720000,10245449984,15193536624,-225432758111,2582584192430,21868735273,0,6353528489⟩ 7861011213 8402498335:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,h.cz,z0x1,z0x3,d1x3,d0x3]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,z0x1,z0x3,d1x4,d0x3,d1x3]
   ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,z0x1,z0x3,d1x3,d0x4,d0x3]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,z0x1,z0x3,d1x4,d0x4,d0x3]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d0x0]
      ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d3x1,uv,d0x0,h.cz,h.q.hL,z0x1,d2x1,h.q.hi,d1x1,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·linarith only[d3x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,d4x0,d1x1,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,ezr,h.q.hr,h.q.he.1,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,h.limit,d1x1,z0x0]
       ·linarith only[h.q.hr,erz,h.q.hv.2,h.q.hc,h.pay.pole.1,un,d4x1,ezr,h.limit,h.cz,h.q.hL,z0x1,d2x1,h.q.he.1,d1x1,z0x0]
       ·linarith only[d4x0,d0x0,ezr,d3x2,h.q.hc,erz,h.q.he.1,ut,h.cz,h.q.hL,z0x1,d2x1,h.q.hv.2,d1x1,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.pay.pole.1,h.q.hc,h.q.he.1,h.q.hv.1,h.limit,ezr,un,h.cz,h.q.hL,z0x1,d2x1,erz,d1x1,z0x0]
       ·linarith only[d4x0,h.q.hv.2,erz,h.limit,h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,ezr,d1x1,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d6x0,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,z0x1,d2x1,d7x0,d1x1,z0x0]
          ·linarith only[d7x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.limit,ezr,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,h.q.hv.2,d1x1,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d6x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,d7x0,d1x1,z0x0]
          ·linarith only[h.limit,d7x1,erz,h.q.hc,ezr,h.q.hv.2,h.q.he.1,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,h.q.hr,d1x1,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,d1x1,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,d7x0,d1x1,z0x0]
          ·linarith only[d7x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,h.q.hr,d1x1,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,d3x3,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,d7x0,d1x1,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,erz,h.q.hc,ezr,h.q.hv.2,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,h.q.hr,d1x1,z0x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d0x0,d6x0]
         ·exfalso;linarith only[d3x1,d6x0]
         ·linarith only[av,h.q.he.1,ezr,h.q.hc,d5x0,d6x0,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,erz,d1x1,z0x0]
         ·linarith only[re,h.q.he.1,d6x0,d5x0,erz,h.q.hc,d4x0,h.q.hi,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,d1x1,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,h.q.hc,h.pay.pole.1,ezr,erz,h.q.hr,un,h.cz,h.q.hL,z0x1,d2x1,d1x1,z0x0]
         ·linarith only[d6x0,d5x0,erz,h.q.hr,re,h.q.hc,d4x0,d3x3,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,d1x1,z0x0]
         ·linarith only[d6x0,d5x0,re,erz,h.q.hr,h.q.hc,d4x0,d3x2,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,d1x1,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,h.q.he.1,erz,h.q.hc,d4x0,h.q.hi,un,h.pay.pole.1,ezr,h.cz,h.q.hL,z0x1,d2x1,d4x1,d1x1,z0x0]
      ·linarith only[d3x3,d0x0,ez,ezr,erz,h.q.hc,d3x2,h.q.he.1,ut,h.cz,h.q.hL,z0x1,d2x1,d1x1,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.noGPay with d5x0|⟨d5x0,d5x1⟩|d5x0
        ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d5x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
        ·exfalso;linarith only[d5x0,d0x0]
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[h.q.hr,ezr,h.q.he.1,h.q.hc,hz.hw,d6x0,ut,erz,h.cz,h.q.hL,z0x1,d2x1,d7x0,d1x1,z0x0]
          ·linarith only[h.limit,d7x0,h.q.hr,ezr,h.q.he.1,h.q.hc,h.q.hv.2,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,erz,d1x1,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d6x1,erz,h.q.he.1,h.q.hc,h.q.hr,ezr,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,d7x0,d1x1,z0x0]
          ·linarith only[d7x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,h.q.hv.2,d1x1,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,d4x0,h.q.hc,erz,h.q.hr,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,h.q.hv.2,d1x1,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,d7x0,d1x1,z0x0]
          ·linarith only[d7x0,h.q.hv.2,d4x0,h.q.hr,h.q.hc,erz,h.limit,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,re,d1x1,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,d7x0,d1x1,z0x0]
          ·linarith only[d7x0,h.q.hv.2,d4x0,erz,h.q.hc,h.limit,h.q.hr,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,h.q.he.1,d1x1,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,rb,h.q.he.1,h.q.hi,h.q.hc,d4x0,h.pay.pole.1,ezr,un,h.cz,h.q.hL,z0x1,d2x1,d4x1,d1x1,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,hz.hw,ezr,h.q.hc,d6x0,h.q.he.1,ut,h.cz,h.q.hL,z0x1,d2x1,erz,d1x1,z0x0]
         ·linarith only[h.limit,d6x0,h.q.he.1,h.q.hc,h.q.hr,h.q.hv.2,ezr,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,erz,d1x1,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,d6x0,d1x1,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,h.q.hv.2,d1x1,z0x0]
        ·linarith only[d3x3,d5x0,h.q.he.1,d4x0,h.q.hc,erz,h.q.hr,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,h.q.hv.2,d1x1,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d3x3,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,d6x0,d1x1,z0x0]
         ·linarith only[d6x0,h.q.hr,re,d4x0,h.q.hc,erz,h.limit,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,h.q.hv.2,d1x1,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d3x3,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d2x1,d6x0,d1x1,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.hv.2,d4x0,h.q.hc,erz,h.limit,d0x0,ut,h.cz,h.q.hL,z0x1,d2x1,h.q.he.1,d1x1,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,erz,d0x0,vr,h.q.hv.2,h.q.hc,h.q.hi,ut,ez,h.cz,h.q.hL,z0x1,d2x1,d4x1,d1x1,z0x0]
     ·linarith only[d2x1,hz.hw,ez,h.q.hc,erz,h.q.hv.2,h.q.hr,d0x0,ut,rb,h.q.hL,z0x1,d2x2,d1x1,z0x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[d1x1,hz.hw,ez,h.q.hc,erz,h.q.hv.2,h.q.hr,d0x0,ut,rb,h.q.hL,z0x1,d2x1,d1x2,z0x0]
     ·linarith only[d1x1,hz.hw,ez,h.q.hc,erz,h.q.hv.2,h.q.hr,d0x0,ut,rb,h.q.hL,z0x1,d2x2,d1x2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.pay.floor,hz.hw,h.q.hr,h.q.hv.2,ezr,h.q.hc,erz,d1x1,h.q.he.1,av,h.cz,h.q.hL,z0x1,d3x1,d2x1,z0x0]
      ·linarith only[d3x1,hz.hw,h.q.hr,h.q.hv.2,ezr,h.q.hc,erz,d1x1,h.q.he.1,av,h.pay.floor,h.q.hL,z0x1,d3x2,d2x1,z0x0]
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d2x1,hz.hw,h.q.hr,h.q.hv.2,ezr,h.q.hc,erz,d1x1,h.q.he.1,av,h.pay.floor,h.q.hL,z0x1,d3x1,d2x2,z0x0]
      ·linarith only[d2x1,hz.hw,h.q.hr,h.q.hv.2,ezr,h.q.hc,erz,d1x1,h.q.he.1,av,h.pay.floor,h.q.hL,z0x1,d3x2,d2x2,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.pay.floor,hz.hw,h.q.hr,h.q.hv.2,ezr,h.q.hc,erz,d1x1,h.q.he.1,av,h.cz,h.q.hL,z0x1,d3x1,d2x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,hz.hw,h.q.hv.2,av,h.q.hc,d2x1,erz,ezr,h.q.hr,h.cz,h.q.hL,z0x1,d4x1,h.q.hv.1,d3x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.cz,h.q.hL,z0x1,d4x1,d2x0,d3x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,ut,h.cz,h.q.hL,z0x1,d4x1,d2x1,d3x1,z0x0]
    ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,h.q.hr,d2x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d4x1,h.limit,d3x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.cz,h.q.hL,z0x1,d4x1,d2x1,d3x1,z0x0]
    ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d1x0,ez,ezr,erz,h.q.hc,d1x2,h.q.he.1,ut,h.cz,h.q.hL,z0x1,d3x1,d2x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d4x1,h.limit,d3x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,ut,h.cz,h.q.hL,z0x1,d4x1,d2x1,d3x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,erz,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d4x1,h.limit,d3x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,erz,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,ut,h.cz,h.q.hL,z0x1,d4x1,d2x1,d3x1,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[h.pay.floor,hz.hw,h.q.hr,h.q.hv.2,ezr,h.q.hc,erz,d1x1,h.q.he.1,av,h.cz,h.q.hL,z0x1,d3x1,d2x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,hz.hw,ezr,h.q.hv.2,h.q.hv.1,h.q.hc,d2x1,erz,h.q.hr,av,h.cz,h.q.hL,z0x1,d4x1,d3x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.cz,h.q.hL,z0x1,d4x1,d2x0,d3x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,ut,h.cz,h.q.hL,z0x1,d4x1,d2x1,d3x1,z0x0]
    ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,h.q.hr,d2x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d4x1,h.limit,d3x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.cz,h.q.hL,z0x1,d4x1,d2x1,d3x1,z0x0]
    ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d1x0,ez,ezr,erz,h.q.hc,d1x2,h.q.he.1,ut,h.cz,h.q.hL,z0x1,d3x1,d2x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d4x1,h.limit,d3x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,ut,h.cz,h.q.hL,z0x1,d4x1,d2x1,d3x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,erz,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d4x1,h.limit,d3x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,erz,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,ut,h.cz,h.q.hL,z0x1,d4x1,d2x1,d3x1,z0x0]
  ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,ut,h.cz,h.q.hL,z0x1,d1x2,uk,d0x2,z0x0]
    ·linarith only[d1x1,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,ut,h.q.hL,z0x1,d1x2,uk,d0x2,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,ut,h.q.hL,z0x1,d1x2,uk,d0x2,z0x0]
    ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,ut,h.q.hL,z0x1,d1x2,uk,d0x2,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,ut,h.cz,h.q.hL,z0x1,d1x1,uk,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,d0x0,ie,uk,h.q.hc,h.pay.pos,h.q.hK,ut,h.cz,h.q.hL,z0x1,d1x1,h.q.he.2,jetCost,hg]
    ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,d0x0,h.pay.pos,uv,ut,h.cz,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,h.pay.pos,av,ut,h.cz,h.q.hL,z0x1,d1x1,jetCost,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d1x2,jetCost,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,ut,h.cz,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d1x2,jetCost,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·linarith only[h.pay.pos,h.so,ie,her,h.q.hc,h.b0,cm,h.q.hi,uv,ut,h.cz,d0x1,z0x2,d1x2,h.q.he.1,jetCost,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x1,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,h.q.hc,av,cm,h.q.hi,uv,ut,h.cz,h.q.hL,z0x2,d1x1,jetCost,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,h.q.hc,ut,cm,uv,h.q.hi,h.cz,h.q.hL,z0x2,d0x1,jetCost,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,h.q.hc,uv,cm,h.q.hi,ut,h.cz,h.q.hL,z0x1,d0x1,jetCost,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=jetCell
     obtain ⟨d4x0,d4x1⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,wax0,wax1,d4x1,lmu,d3x1,hg]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=jetCell
      obtain ⟨d5x0,d5x1⟩:=mixCell
      linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,h.cz,wax0,wax1,d5x1,lmu,h.q.he.1,d4x1,hg]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=jetCell
      exfalso;linarith only[d4x0,d1x1,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=jetCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,wax3,wax0,hg,d4x3,d2x0,d3x3,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=mixCell
      linarith only[h.so,hk,h.q.hi,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,h.cz,wax3,wax0,hg,d5x3,d3x0,h.q.he.1,d4x3,wax1]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
      exfalso;linarith only[d1x1,d4x0,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=jetCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,hg,d0x0,d4x3,lmu,d3x3,wax3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=mixCell
      linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,h.cz,hg,d0x0,d5x3,lmu,h.q.he.1,d4x3,wax3]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
      exfalso;linarith only[d1x1,hg,d4x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     linarith only[hk,re,h.so,uk,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,d4x2,cm,d3x2,lmu,h.q.hr,wax2]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     linarith only[h.so,hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,ur,ut,h.cz,d4x2,cm,d3x2,wax0,rv,wax2]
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
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,ut,h.cz,y2,h.q.hr,y,lmu3,d2x0,y3,d1x0,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.he.1,d0x0,h.so,h.b0,h.pay.pole.1,ie,h.q.hi,h.q.ha,h.cz,y,h.pay.pos,h.q.hr,lmu3,y2,av,y3,d1x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,h.q.he.1,d0x0,h.so,h.b0,h.pay.pole.1,ie,h.q.hi,h.q.ha,h.cz,y2,h.pay.pos,lmu3,h.q.hr,y,av,y3,d2x0,g0x0]
     ·linarith only[cm,hk,d1x0,re,d0x0,h.so,h.b0,uk,ie,h.q.hi,ut,h.cz,y2,h.pay.pos,h.q.hr,y,d2x0,av,y3,lmu3,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.he.1,d2x0,h.so,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,h.cz,d1x0,h.pay.pos,lmu2,y,y2,d3x0,av,y3,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.he.1,d2x0,h.so,h.b0,h.pay.pole.1,ie,h.q.hi,h.q.ha,h.cz,y,h.pay.pos,d1x0,lmu2,y2,av,y3,d3x0,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.he.1,d3x0,h.so,h.b0,h.pay.pole.1,ie,h.q.hi,h.q.ha,h.cz,y2,h.pay.pos,lmu,d1x0,y,av,y3,d2x0,g0x0]
      ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,ut,h.cz,y2,d1x0,y,lmu3,d3x0,h.q.he.1,y3,d2x0,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[h.q.hr,h.q.he.1,lmu2,h.q.ha,d2x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,ut,h.cz,h.so,y,y2,d3x0,y3,hk,g0x0]
      ·linarith only[cm,h.q.hr,d3x0,h.q.he.1,d2x0,h.so,h.b0,h.pay.pole.1,lmu2,h.q.hi,h.q.ha,h.cz,ie,h.pay.pos,y,y2,av,y3,hk,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,h.q.hr,d2x0,h.q.he.1,d3x0,h.so,h.b0,h.pay.pole.1,lmu,h.q.hi,h.q.ha,h.cz,ie,h.pay.pos,y,y2,av,y3,hk,g0x0]
      ·linarith only[h.so,d1x0,h.q.hi,ie,h.b0,h.q.he.1,cm,h.pay.pos,ur,ut,h.cz,hk,y2,rv,y,d3x0,y3,d2x0,g0x0]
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
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,ut,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,wax2,d1x2,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=jetCell
    obtain ⟨d1x0,d1x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with d2x0|d2x0
    ·linarith only[d2x0,high.eq,ie,h.b0,h.so,h.q.hc,h.q.ha,av,hg,h.pay.pos,h.q.hv.1,ut,h.cz,h.q.hL,wax1,d1x1,d0x1,wax0]
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[d4x0,d3x0,d5x0]
       ·rcases step53 k (70) with d6x0|d6x0
        ·linarith only[d3x0,d5x0,d6x0,d2x0,h.q.hc,cm,h.so,h.q.hv.1,h.pay.pos,h.b0,h.cz,h.q.hL,wax1,d1x1,ie,d0x1,wax0]
        ·linarith only[d6x0,d2x0,h.so,h.b0,h.q.hi,d3x0,h.q.hc,d5x0,h.pay.pos,cm,h.cz,h.q.hL,wax1,d1x1,ie,d0x1,wax0]
      ·linarith only[d2x0,high.eq,h.q.hi,d4x0,g0x0,wax0,h.pay.pos,ie,h.q.he.1,ut,h.cz,h.q.hL,wax1,d1x1,d3x0,d0x1,cm]
      ·linarith only[wax0,d4x1,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,h.q.hi,ut,h.cz,h.q.hL,wax1,d1x1,h.q.he.1,d0x1,d3x0]
      ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d4x2,hg,h.q.hv.1,wax0]
     ·linarith only[hg,h.so,high.eq,d3x2,uv,h.q.hc,h.b0,wax0,h.q.he.1,h.q.hi,d3x1,d3x0,h.cz,h.q.hL,wax1,d1x1,h.pay.pos,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    rcases step53 r (102) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
     ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,d3x0,hg,h.q.he.2,wax0]
     ·exfalso;linarith only[d2x0,d3x0,high.eq,h.b0,h.q.ha,h.q.hv.1,h.so,hg,ie,wax0]
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with d5x0|d5x0
       ·linarith only[h.q.hi,h.pay.pos,d3x0,h.so,cm,h.q.hc,h.b0,d4x0,d5x0,d2x0,ut,h.cz,wax1,wax3,d1x3,d0x3,wax0]
       ·rcases step53 k (77) with d6x0|d6x0
        ·linarith only[h.b0,h.pay.pos,d3x0,d6x0,h.q.hc,h.so,ie,cm,d5x0,ut,h.cz,wax1,wax3,d1x3,h.q.hv.1,d0x3,wax0]
        ·linarith only[cm,d5x0,h.pay.pos,d3x0,h.q.hi,h.q.hc,d4x0,h.q.he.1,ut,h.cz,wax1,wax3,d1x3,d6x0,d0x3,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (51) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,d4x1,d5x0,d4x3,hg,high.eq,wax0]
       ·linarith only[high.eq,h.pay.floor,d5x0,uv,h.q.hi,g0x0,d4x0,ie,cm,ut,h.cz,wax1,wax3,d1x3,d4x1,d0x3,wax0]
     ·rcases step53 k (77) with d4x0|d4x0
      ·rcases step53 e (0) with d5x0|d5x0
       ·exfalso;linarith only[h.so,h.q.hv.1,hg,d4x0,d5x0,h.b0,d3x2,high.eq,ie,wax0]
       ·linarith only[h.so,uv,h.pay.pos,d3x1,d4x0,d5x0,h.q.hc,hg,h.b0,d3x2,high.eq,d3x0,h.cz,wax1,wax3,d1x3,d0x3,wax0]
      ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
       ·exfalso;linarith only[d3x1,d5x0]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exfalso;linarith only[d6x0,d3x1]
        ·rcases step53 r (104) with d7x0|d7x0
         ·exfalso;linarith only[high.eq,d4x0,hg,d3x2,d7x0,wax0]
         ·linarith only[h.pay.pos,high.eq,d4x0,d7x0,h.q.hi,h.q.hc,h.q.he.1,d6x1,d3x0,cm,h.cz,wax1,wax3,d1x3,uv,d0x3,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=mixCell
    rcases step53 r (89) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.so,d2x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,ut,h.cz,h.q.hL,wax2,d1x2,d0x2,wax0]
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (83) with d5x0|d5x0
       ·linarith only[ie,h.pay.pos,h.q.hv.1,d5x0,h.q.hc,h.b0,cm,d2x0,h.so,d3x0,ut,h.cz,h.q.hL,wax2,d1x2,d0x2,wax0]
       ·linarith only[h.q.he.1,h.q.hi,d2x0,d3x0,h.q.hc,d4x0,cm,h.pay.pos,d5x0,ut,h.cz,h.q.hL,wax2,d1x2,d0x2,wax0]
      ·linarith only[ie,high.eq,h.q.hi,h.so,d4x1,h.pay.pos,h.q.hc,d4x0,h.b0,hg,d3x0,ut,h.cz,h.q.hL,wax2,d1x2,d0x2,wax0]
     ·linarith only[h.q.hi,high.eq,h.so,d3x2,uv,h.q.hc,h.q.he.1,hg,h.b0,d3x1,d3x0,h.cz,h.q.hL,wax2,d1x2,h.pay.pos,d0x2,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.ha,h.q.he.2,high.w2,lm,h.q.hc,h.pay.floor,d1x1,h.q.hv.2,d4x0,av,h.cz,wax1,wax2,d3x2,d2x2,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases splitGap53 h.modT (by decide) (42) with d7x0|d7x0
         ·rcases step53 k (106) with d8x0|d8x0
          ·linarith only[h.q.hv.1,cm,high.eq,d8x0,ie,d4x0,g0x0,lm,d1x1,d7x0,d6x0,h.cz,wax1,wax2,d3x2,d2x2,wax0]
          ·linarith only[d7x0,h.q.hi,h.q.he.1,wax0,cm,high.eq,h.q.hc,d5x0,d1x1,d8x0,d6x0,h.cz,wax1,wax2,d3x2,d4x0,d2x2]
         ·rcases step53 k (106) with d8x0|d8x0
          ·linarith only[h.q.hv.1,d4x0,d8x0,cm,lm,g0x0,ie,d1x1,d6x0,h.pay.floor,h.cz,wax1,wax2,d3x2,high.eq,d2x2,wax0]
          ·rcases step53 T (174) with d9x0|d9x0
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·linarith only[d8x0,d10x0,cm,h.q.he.1,d4x0,d5x0,h.q.hc,high.eq,d1x1,d6x0,h.cz,wax1,wax2,d3x2,h.q.hi,d2x2,wax0]
            ·exfalso;linarith only[d9x0,d10x0,un]
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·exfalso;linarith only[d6x0,d10x0,d9x0]
            ·linarith only[d8x0,d6x0,cm,d4x0,h.q.he.1,h.q.hi,h.q.hc,d5x0,h.pay.floor,d10x0,h.cz,wax1,wax2,d3x2,high.eq,d2x2,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·linarith only[high.eq,cm,d6x2,ie,d7x0,h.q.hc,h.pay.floor,d1x1,lm,um,h.cz,wax1,wax2,d3x2,d5x0,d2x2,wax0]
         ·linarith only[h.pay.floor,cm,high.eq,high.w5,h.q.hi,g0x0,ie,d1x1,h.q.he.1,um,h.cz,wax1,wax2,d3x2,d7x0,d2x2,wax0]
       ·exfalso;linarith only[d5x4,d0x0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
     ·linarith only[d0x3,av,h.q.hv.2,d0x1,lm,h.q.hc,hg,h.q.he.2,h.pay.pole.1,un,h.cz,wax1,wax2,d2x2,d3x0,d1x2,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 p (399) with d5x0|d5x0
       ·linarith only[d0x3,high.eq,d4x0,d5x0,ie,g0x0,d0x1,cm,d0x0,ut,h.cz,wax1,wax2,d2x2,d3x0,d1x2,wax0]
       ·linarith only[high.eq,h.q.he.1,d4x0,d3x0,g0x0,cm,d5x0,h.q.hi,d0x0,ut,h.cz,wax1,wax2,d2x2,d0x1,d1x2,wax0]
      ·linarith only[d0x3,high.eq,high.w2,d4x0,h.q.hi,g0x0,ie,cm,uv,ut,h.cz,wax1,wax2,d2x2,d4x1,d1x2,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d3x0,d0x0,ut,h.cz,wax1,wax2,d2x2,high.eq,d1x2,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d3x0,d3x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
     linarith only[d0x3,h.q.hi,cm,high.eq,lm,d0x1,g0x0,h.q.he.1,d0x0,ut,h.cz,wax1,wax2,d2x2,ie,d1x2,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
     linarith only[d0x3,h.q.he.1,h.q.hi,d0x1,high.eq,g0x0,cm,lm,d0x0,ut,h.cz,wax1,wax2,d2x2,ie,d1x2,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=jetCell
       obtain ⟨d3x0,d3x1⟩:=mixCell
       linarith only[h.pay.floor,cm,high.eq,ie,h.q.hi,g0x0,lm,d1x1,high.w2,h.q.he.1,av,h.cz,h.q.hL,y7,d3x1,d2x1,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=jetCell
      obtain ⟨d2x0,d2x1⟩:=mixCell
      linarith only[d0x3,high.eq,h.q.hi,d0x1,h.q.he.1,g0x0,cm,ie,d0x0,ut,h.cz,h.q.hL,y7,d2x1,high.w2,d1x1,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=jetCell
      obtain ⟨d2x0,d2x1⟩:=mixCell
      linarith only[d0x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,d0x0,lm,ut,h.cz,h.q.hL,y7,d2x1,high.eq,d1x1,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=jetCell
      obtain ⟨d2x0,d2x1⟩:=mixCell
      linarith only[d0x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.cz,h.q.hL,y7,d2x1,ie,d1x1,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=jetCell
      obtain ⟨d2x0,d2x1⟩:=mixCell
      linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.cz,h.q.hL,y7,d2x1,ie,d1x1,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=jetCell
       obtain ⟨d3x0,d3x1⟩:=mixCell
       linarith only[h.pay.floor,cm,h.q.he.1,ie,high.eq,g0x0,h.q.hi,d1x1,high.w2,lm,av,h.cz,h.q.hL,wax1,d3x1,d2x1,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=jetCell
      obtain ⟨d2x0,d2x1⟩:=mixCell
      linarith only[d0x3,high.eq,ie,d0x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d0x0,ut,h.cz,h.q.hL,wax1,d2x1,d1x1,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=jetCell
      obtain ⟨d2x0,d2x1⟩:=mixCell
      linarith only[d0x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,d0x0,lm,ut,h.cz,h.q.hL,wax1,d2x1,high.eq,d1x1,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=jetCell
      obtain ⟨d2x0,d2x1⟩:=mixCell
      linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.q.hi,cm,d0x0,ut,h.cz,h.q.hL,wax1,d2x1,ie,d1x1,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=jetCell
      obtain ⟨d2x0,d2x1⟩:=mixCell
      linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.cz,h.q.hL,wax1,d2x1,ie,d1x1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,y,y2,y3,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,y,y2,y3,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,y,y2,y3,g0x0]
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
theorem G1024Psi73psidx1207a0n0R:JRulesB72 .d .psi 1024 ⟨1830247494656,1830247494656,-3210240000000,490760214780,1114359785220,-1605120000000,-284135471876,0,1385830248753,0,29315328000,-83248419328,-664978885213,43524043979,63588337423,0,1730852477⟩ 65841310538 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 1024≤z ∨ 4*(k-r+w)≤ -3*1024 ∨ (4*(k-r+w)= -2*1024 ∧ 4*1024≤yJ ∧ -4*1024≤yW) ∨ (4*(k-r+w)= -1024 ∧ 2*1024≤yJ) ∨ 0≤4*(k-r+w):=by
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
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,z0x1,d0x1,d1x0,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,erz,h.q.he.1,h.q.hc,ezr,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hr,erz,h.q.he.1,h.q.hc,ezr,d4x0,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[h.limit,d4x1,h.q.he.1,erz,h.q.hc,ezr,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,erz,h.q.hr,h.q.hc,ezr,av,h.q.he.1,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.he.1,h.q.hc,ezr,h.limit,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hr,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hi,av,h.q.he.1,ezr,h.q.hc,d3x0,d4x0,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
       ·linarith only[re,h.q.he.1,d4x0,d3x0,erz,h.q.hc,d2x0,h.q.hi,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,h.q.ha,erz,h.q.he.1,h.q.hc,av,ezr,d1x0,h.q.hr,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,d3x0,erz,ezr,h.q.he.1,h.q.hc,un,h.q.hi,d1x0,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,d3x0,h.q.hi,erz,h.q.hr,h.q.hc,d2x0,d1x2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,d2x1,bzero,z0x0]
    ·linarith only[d1x3,ut,ez,ezr,erz,h.q.hc,d1x2,h.q.he.1,d1x0,h.cz,h.q.hL,z0x1,d0x1,av,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d3x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d1x1]
       ·linarith only[h.limit,ezr,h.q.hr,h.q.hc,d4x0,h.q.he.1,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
       ·linarith only[d4x1,erz,h.q.he.1,h.q.hc,h.limit,ezr,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.q.hi,d2x0,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,re,h.q.hr,h.q.hc,erz,h.limit,d2x0,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.limit,h.q.he.1,h.q.hc,erz,h.q.hr,d2x0,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[vw,h.q.he.1,vr,h.q.hv.2,d1x2,d2x0,d3x0,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d1x1]
       ·linarith only[d1x3,h.q.hi,ezr,d2x0,h.q.hc,vr,d4x0,un,d1x0,h.cz,h.q.hL,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x1,h.q.he.1,ez,h.q.hc,vr,h.q.hi,uv,d1x0,h.cz,h.q.hL,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d1x3,uv,d1x0,h.cz,h.q.hL,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,d1x3,ez,h.q.hc,h.q.hi,h.q.hv.2,d2x1,uv,d1x0,h.cz,h.q.hL,z0x1,d0x1,vr,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d3x0,d1x1]
      ·linarith only[d3x0,h.q.he.1,h.q.hc,h.q.hr,h.limit,ezr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
      ·linarith only[d3x1,h.q.he.1,h.limit,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
      ·linarith only[d1x3,d3x0,d2x0,h.q.hc,erz,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hr,d2x0,h.limit,h.q.hc,erz,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,re,bzero,z0x0]
      ·linarith only[d3x0,d2x0,h.limit,h.q.hc,erz,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,erz,ez,vr,h.q.hv.2,h.q.hc,h.q.hi,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,d2x1,bzero,z0x0]
   ·linarith only[d0x1,ezr,h.q.hc,erz,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,h.q.hv.1,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,z0x1,d0x1,d1x0,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,erz,h.q.he.1,h.q.hc,ezr,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,un,d1x0,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,ut,ez,ezr,erz,h.q.hc,d1x2,h.q.he.1,d1x0,h.cz,h.q.hL,z0x1,d0x1,av,bzero,z0x0]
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
      ·rcases splitGap53 h.q.hp (by decide) (255) with d4x0|d4x0
       ·exfalso;linarith only[kwz,d4x0,h.q.hv.1,ez,d0x0]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with d5x0|d5x0
        ·linarith only[h.q.he.2,d1x0,ut,h.q.hc,h.q.hi,h.q.hK,h.pay.pos,d3x0,d2x0,kwz,h.q.hL,z0x1,d0x1,bzero,d5x0]
        ·rcases h.zeros60 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·exfalso;linarith only[d6x0,d3x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·rcases step53 r (512) with d8x0|d8x0
           ·linarith only[d3x0,d8x0,d1x0,d2x0,h.q.hc,h.q.hK,h.q.hi,h.pay.pos,ut,d4x0,h.q.hL,z0x1,d0x1,bzero]
           ·linarith only[d2x0,h.q.he.2,d1x0,ay,h.q.hc,d6x1,h.q.hi,h.pay.pos,d3x0,ut,d8x0,h.q.hL,z0x1,d0x1,d7x0,bzero,d5x0]
          ·rcases step53 k (0) with d8x0|d8x0
           ·rcases step53 r (512) with d9x0|d9x0
            ·linarith only[d2x0,d1x0,d9x0,h.q.hc,d3x0,h.q.hi,h.pay.pos,uk,ut,d4x0,h.q.hL,z0x1,d0x1,bzero]
            ·linarith only[d8x0,h.so,ez,d1x0,h.q.hv.1,h.q.hc,h.b0,h.pay.pos,d3x0,ut,d9x0,h.q.hL,z0x1,d0x1,bzero,d5x0]
           ·linarith only[d2x0,ez,d1x0,h.q.hi,h.q.hc,d8x0,h.pay.pos,d3x0,ut,d4x0,h.q.hL,z0x1,d0x1,bzero]
         ·linarith only[ez,d2x0,h.so,d1x0,h.q.hc,h.b0,d6x2,h.pay.floor,d3x0,ut,d6x1,h.q.hL,z0x1,d0x1,h.q.he.2,bzero,d0x0]
         ·linarith only[d6x3,h.q.hi,h.so,d1x0,h.q.hc,h.b0,d6x2,d2x0,d3x0,ut,d6x1,h.q.hL,z0x1,d0x1,h.q.he.2,bzero,d0x0]
         ·linarith only[ez,d2x0,h.so,d1x0,h.q.hc,h.b0,d6x2,h.pay.floor,d3x0,ut,d6x1,h.q.hL,z0x1,d0x1,h.q.he.2,bzero,d0x0]
         ·linarith only[h.q.he.2,d2x0,h.so,d1x0,h.q.hc,h.b0,d6x3,d6x2,d3x0,ut,d6x1,h.q.hL,z0x1,d0x1,h.q.hi,bzero,d0x0]
         ·linarith only[h.q.he.2,d2x0,h.so,d1x0,h.q.hc,h.b0,d6x3,d6x2,d3x0,ut,d6x1,h.q.hL,z0x1,d0x1,bzero,d0x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (255) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,d5x0,ez,d0x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d3x0,d4x0,d6x0]
         ·linarith only[d6x0,un,h.q.hK,d1x0,d2x0,h.q.hc,h.q.hi,h.pay.pos,bone,d5x0,h.q.hL,z0x1,d0x1,h.q.he.2]
       ·rcases splitGap53 h.q.hp (by decide) (255) with d5x0|d5x0
        ·exfalso;linarith only[kwz,ez,d5x0,h.q.hv.1,d0x0]
        ·linarith only[d4x2,d5x0,d1x0,bone,h.q.hc,d4x4,d3x2,ut,d2x0,ez,h.q.hL,z0x1,d0x1,um,h.q.he.2,d0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,ez,d1x0,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,d2x0,d2x4,h.q.hL,z0x1,d0x1,uv,bzero,d0x0]
      ·rcases splitGap53 h.q.hp (by decide) (256) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x1,ve,d4x0,d0x0]
       ·linarith only[ez,d2x4,d1x0,h.q.hi,h.q.hc,d2x0,h.pay.pos,uv,d4x0,h.q.hL,z0x1,d0x1,bzero,kz]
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
    ·linarith only[h.q.hi,d1x0,h.q.he.2,h.q.hK,h.q.hc,h.q.hv.2,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x1,bzero,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.hi,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d0x1,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d2x0,h.q.he.2,d1x0,h.q.hc,h.b0,hg,h.q.hv.2,bone,h.cz,d0x1,z0x2,d0x2,um,bzero,d0x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·rcases step53 k (512) with d5x0|d5x0
        ·linarith only[h.pay.pos,her,cm,d5x0,h.q.hc,h.b0,d3x0,z0x0,d1x0,ef,d4x0,h.cz,d0x1,z0x2,d0x2,bzero,h.q.hi]
        ·linarith only[h.pay.pos,her,d1x0,h.q.he.2,h.q.hi,d5x0,d3x0,cm,h.q.hc,d4x0,h.cz,d0x1,z0x2,d0x2,bzero,d0x0]
       ·linarith only[d4x0,her,d1x0,h.q.he.2,h.q.hi,ef,h.b0,cm,bone,un,h.pay.pos,h.cz,d0x1,z0x2,d0x2,h.q.hc,z0x0]
      ·rcases splitGap53 h.q.hp (by decide) (512) with d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0,hw,d3x2,hg,h.q.he.2]
       ·linarith only[cm,h.q.hc,d1x0,h.q.he.2,d4x0,h.so,h.b0,h.q.hi,bone,um,h.cz,d0x1,z0x2,d0x2,h.pay.pos,bzero,d0x0]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d2x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,hg,h.q.hv.2,uv,d1x4,h.cz,d0x1,z0x2,d0x2,bzero,d0x0]
     ·rcases step53 r (1025) with d3x0|d3x0
      ·exfalso;linarith only[d2x0,d1x3,d1x1,hg,d3x0,d0x0]
      ·rcases splitGap53 h.q.hp (by decide) (512) with d4x0|d4x0
       ·exfalso;linarith only[d4x0,h.q.he.2,d3x0]
       ·rcases step53 k (514) with d5x0|d5x0
        ·exfalso;linarith only[ie,h.q.hi,d5x0,d1x3,d4x0,d1x0,z0x0]
        ·linarith only[h.q.he.2,cm,h.q.hc,ie,d5x0,h.pay.pos,d4x0,h.q.hi,uv,d1x4,h.cz,d0x1,z0x2,d0x2,bzero,d0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,h.q.hc,av,cm,h.q.hi,uv,bone,h.cz,h.q.hL,z0x2,d0x1,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,h.q.hc,bone,cm,uv,h.q.hi,h.cz,h.q.hL,z0x2,d0x1,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,h.q.hc,uv,cm,h.q.hi,bone,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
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
     linarith only[hk,h.q.hv.2,h.so,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,bone,un,h.cz,d0x0,wax1,d0x1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,d0x0,wax1,d0x1,lmu,bzero,hg]
     ·have d3x0:=d1x0
      linarith only[h.so,d2x0,h.q.hv.2,h.q.hi,hk,h.q.hc,h.b0,h.pay.pos,uv,bone,h.cz,h.q.he.2,wax1,d0x1,d0x0,d3x0,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.hv.2,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,bone,un,h.cz,wax3,d0x0,hg,d0x3,d2x0,bzero,wax1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,wax3,lmu,cm,d0x3,bzero,d2x0]
     ·have d3x0:=d1x0
      linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,wax3,d0x0,hg,d0x3,d2x0,d3x0,bzero]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.hv.2,h.so,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,bone,un,h.cz,hg,d1x0,d0x3,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,cm,d1x0,d0x3,lmu,bzero,wax3]
     ·have d3x0:=d1x0
      linarith only[h.so,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,hg,hk,d0x3,d2x0,d3x0,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,bone,uv,h.cz,rv,cm,d0x2,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d5x0,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,bone,h.cz,d0x2,wax0,d6x0,um,cm,bzero,wax2]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
       ·rcases step53 k (0) with d10x0|d10x0
        ·rcases h.uCases with d11x0|⟨d11x0,d11x1,d11x2,d11x3,d11x4⟩
         ·rcases step53 i (0) with d12x0|d12x0
          ·linarith only[re,h.q.he.1,hk,h.q.hc,h.b0,h.so,d11x0,h.pay.pos,d9x0,h.cz,d0x2,wax0,d10x0,cm,d12x0,bzero,wax2]
          ·linarith only[h.so,re,d11x0,ie,h.q.hc,h.b0,hk,h.pay.pos,d9x0,h.cz,d0x2,wax0,d12x0,h.q.he.2,cm,bzero,wax2]
         ·linarith only[d9x0,d11x4,um,h.q.hc,h.q.he.2,ie,h.pay.pos,d11x3,d10x0,h.cz,d0x2,wax0,hk,cm,bzero,wax2]
        ·rcases h.fix with d11x0|⟨d11x0,d11x1,d11x2⟩
         ·linarith only[hk,d5x0,h.q.hc,h.q.hi,h.pay.pos,d11x0,h.cz,d0x2,wax0,d10x0,h.q.he.2,cm,ue,bzero,wax2]
         ·linarith only[av,d5x0,h.q.hc,d11x0,bone,ur,d9x0,d10x0,h.cz,d0x2,wax0,h.q.he.2,d11x2,hk,cm,h.q.hi,wax2]
       ·linarith only[re,d5x0,hk,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,bone,un,h.cz,d0x2,wax0,d9x0,h.q.he.2,cm,wax2]
     ·have vr:=hv d5x0
      rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,d5x4,h.cz,d0x2,wax0,d6x0,cm,bzero,wax2]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
       ·exfalso;linarith only[vr,h.q.he.2,d9x0]
       ·rcases step53 k (2) with d10x0|d10x0
        ·exfalso;linarith only[d5x3,d9x0,d10x0,h.q.hi,ie,hk,d5x0]
        ·linarith only[d9x0,h.q.he.2,h.q.hc,hk,d5x0,h.pay.pos,uv,h.q.hi,h.cz,d0x2,wax0,d10x0,d5x4,cm,bzero,wax2]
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
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pos,bone,un,h.cz,y2,y,hL,lmu2,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,bone,h.q.he.2,h.q.hi,un,h.cz,y,h.pay.pos,lmu2,lmu,y2,av,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,bone,h.q.he.2,h.q.hi,uv,h.cz,y2,h.pay.pos,lmu,rv,y,av,bzero,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.he.2,h.b0,cm,h.pay.pos,uv,bone,h.cz,y2,rv,y,lmu2,d1x0,ue,bzero,g0x0]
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
  ·have fresh73:4*(k-r+w)≤2*1024 ∨ 4*(k-r+w)=3*1024 ∧ -3*1024≤yW ∨ 4*1024≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases step53 r (1023) with d4x0|d4x0
       ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,d4x0,high.eq,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (511) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.he.2,d4x0]
        ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,d5x0,hw,h.q.hv.2,wax0]
      ·rcases step53 r (1023) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,high.eq,h.so,d4x0,wax0]
       ·linarith only[d3x0,h.b0,bone,un,cm,d4x0,h.q.hc,h.q.he.2,h.q.hv.2,h.pay.pos,hw,h.cz,wax1,wax2,d0x2,h.so,wax0]
     ·exfalso;linarith only[h.b0,h.q.hv.1,h.so,d2x2,hg,h.q.hv.2,high.eq,hw,wax0]
    ·exfalso;linarith only[d1x3,d1x1,hg,high.eq,hw,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases fresh73 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,wax0]
    ·linarith only[h.q.he.2,high.eq,av,h.so,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.pay.pos,hg,bone,un,h.cz,h.q.hL,wax1,d1x1,bzero,wax0]
    ·exfalso;linarith only[wax0,d1x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.hv.2,h.q.hi,h.q.hc,h.q.he.2,h.pay.pos,hg,av,bone,un,h.cz,wax1,wax3,d0x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (357) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d4x0,wax0]
       ·linarith only[hg,high.eq,la,h.q.he.2,d2x0,d4x0,h.q.hc,h.b0,d3x0,h.pay.pos,av,d1x0,h.cz,h.q.hL,wax2,d0x2,bzero,wax0]
      ·linarith only[la,h.q.hv.2,d1x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d3x0,un,bone,h.cz,h.q.hL,wax2,d0x2,h.q.he.2,wax0]
     ·linarith only[d1x0,h.so,h.pay.pos,h.q.hi,d2x2,high.eq,h.q.hc,hg,h.q.he.2,bone,um,h.cz,h.q.hL,wax2,d0x2,h.b0,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (358) with d2x0|d2x0
     ·exfalso;linarith only[d1x3,d1x1,high.eq,h.q.he.2,hg,d2x0,wax0]
     ·linarith only[high.eq,h.pay.pos,ie,g0x0,d2x0,d1x0,uv,h.q.hi,cm,d1x4,h.cz,h.q.hL,wax2,d0x2,d1x1,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,av,h.q.hv.2,high.w2,lm,g0x0,h.q.he.2,cm,high.eq,bone,h.cz,wax1,wax2,d0x2,uv,d1x0,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,hg,h.q.he.2,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·rcases step53 k (853) with d5x0|d5x0
        ·rcases step53 r (682) with d6x0|d6x0
         ·exfalso;linarith only[h.q.ha,d6x0,high.eq,d1x1,hg,d2x0]
         ·exfalso;linarith only[d6x0,d4x0,high.eq,g0x0,d5x0,wax0]
        ·rcases step53 p (3394) with d6x0|d6x0
         ·linarith only[d1x3,high.eq,d6x0,av,d4x0,cm,g0x0,h.q.he.2,d5x0,d1x0,un,h.cz,wax1,wax2,d0x2,bzero,wax0]
         ·linarith only[d1x2,high.eq,av,h.q.ha,h.q.hi,h.q.hc,cm,d6x0,h.q.he.2,d1x0,d3x0,h.cz,wax1,wax2,d0x2,bzero,wax0]
       ·rcases step53 p (3358) with d5x0|d5x0
        ·linarith only[d1x3,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,d1x1,cm,d1x0,ut,h.cz,wax1,wax2,d0x2,d5x0,bzero,wax0]
        ·rcases step53 i (0) with d6x0|d6x0
         ·linarith only[d1x3,d4x0,cm,lm,high.eq,d1x2,g0x0,d6x0,d1x0,ut,h.cz,wax1,wax2,d0x2,d3x0,bzero,wax0]
         ·linarith only[d1x1,high.eq,d6x0,d3x0,cm,h.q.hc,d4x0,d5x0,h.q.he.2,d1x0,ut,h.cz,wax1,wax2,d0x2,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
       ·exfalso;linarith only[d4x0,d3x0,d3x1,high.eq,hg,h.q.hv.2,high.w2,h.q.he.2]
       ·linarith only[d1x3,ie,h.q.he.2,high.eq,g0x0,h.q.hi,cm,d4x0,uv,d1x0,h.cz,wax1,wax2,d0x2,d3x1,bzero,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 i (0) with d3x0|d3x0
      ·rcases step53 k (853) with d4x0|d4x0
       ·exfalso;linarith only[d3x0,d4x0,g0x0,d2x0,d1x1,high.eq,lm,wax0]
       ·rcases step53 p (3394) with d5x0|d5x0
        ·rcases step53 a (0) with d6x0|d6x0
         ·exfalso;linarith only[d1x3,d4x0,d3x0,wax0,d6x0,d5x0,g0x0,d2x0,h.q.he.2,high.eq]
         ·linarith only[d1x3,h.q.hi,d6x0,wax0,h.q.hc,d2x0,h.q.he.2,high.eq,d1x0,ut,h.cz,wax1,wax2,d0x2,d4x0,bzero,cm]
        ·linarith only[h.q.he.2,hg,d5x0,h.q.hi,d4x0,h.q.hc,av,h.q.ha,high.eq,d1x0,d2x0,h.cz,wax1,wax2,d0x2,bzero,wax0]
      ·exfalso;linarith only[d3x0,h.q.he.2,d1x1,d2x0]
     ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,d1x2,h.q.he.2,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,h.cz,wax1,wax2,d0x2,ie,bzero,wax0]
    ·linarith only[d1x3,h.q.he.2,cm,d1x1,high.eq,g0x0,d1x2,lm,d1x0,ut,h.cz,wax1,wax2,d0x2,ie,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,h.q.hv.2,high.w2,h.q.he.2,g0x0,lm,cm,high.eq,bone,h.cz,h.q.hL,y7,d0x1,uv,d1x0,wax0]
     ·linarith only[d1x3,high.eq,d1x0,h.q.he.2,h.q.hv.1,d1x2,g0x0,cm,ut,h.cz,h.q.hL,y7,d0x1,high.w2,bzero,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[d1x3,cm,h.q.ha,lm,g0x0,h.q.he.2,d1x1,d2x0,d1x0,ut,h.cz,h.q.hL,y7,d0x1,high.eq,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
     ·linarith only[d1x3,d1x2,h.q.he.2,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,ie,bzero,wax0]
     ·linarith only[d1x3,d1x2,cm,d1x1,h.q.he.2,g0x0,high.eq,lm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,ie,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[ge8,h.pay.floor,lm,bone,h.q.hv.2,h.q.hc,h.q.he.2,cm,high.w2,av,high.eq,h.cz,h.q.hL,wax1,d0x1,uv,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,g0x1,high.w2,h.q.hv.2,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.cz,h.q.hL,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,la,high.w2,h.q.hv.2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.cz,h.q.hL,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,g0x1,h.q.hv.2,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.cz,h.q.hL,y,y2,bzero,g0x0]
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
private theorem CJet73x53geFarG32Psi73skipzx253a0n0sb {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G32Psi73skipzx253a0n0sb:JRulesB72 .z .skip 32 ⟨18666571417656166557095648577405890760992741488320,13874343944826351337935185181537213605537435784672,-21654160180127373285597870871375522162850597302368,4221330806488227177651030185454330296604158150796,9474534026752579802399593405771925834512730983620,-13695864833240806980050623591226256131116889134416,623825718949335594214829683205102425619028023532,0,3220486913208902750889507338737269011533209460980,15847650360387666982588602426300984666991773883808,331510930880240637241902731589935023695235666368,383431450969440548729175662448677734753664306280,-9237557228616493477926114462882387659433130562916,0,1228526998714164682868357654523370491640438047325,314075325020487658379514440829091546284125490654,102685473474449156175269468139432230082013978556⟩ 0 0:=by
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
  ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,un,z0x1,z0x2,z0x3,bzero]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ezr,az,ez,h.q.hc,h.bi,bone,h.q.hv.2,d1x0,av,un,h.q.hL,h.q.hX,z0x1,z0x0]
    ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d1x1,h.pay.pos,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x0,bzero,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x0,d1x1]
     ·linarith only[d1x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,d2x0,bzero,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.he.1,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,bzero,z0x0]
     ·linarith only[h.limit,h.q.hv.2,h.q.hv.1,h.q.hc,h.bi,ezr,erz,d2x1,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.bi,h.q.he.1,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.bi,h.q.he.1,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.bi,h.q.he.1,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,h.q.hr,h.q.hv.1,d0x0,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.limit,h.q.hr,ut,h.q.hc,h.bi,h.q.hv.2,d1x0,erz,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d1x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x1,h.q.hv.2,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,erz,ezr,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[erz,h.q.hr,h.q.hv.1,d0x0,h.q.hc,h.bi,ezr,d1x3,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,erz,h.q.hr,h.q.hc,h.bi,ezr,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[erz,h.q.hv.1,d1x3,h.q.hr,h.q.hc,h.bi,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exfalso;linarith only[vr,h.q.he.1,d0x0,d1x2,d3x0,h.q.hv.2,vw,z0x0]
     ·linarith only[d1x3,d2x0,ez,d0x0,h.q.hc,h.bi,h.q.hv.2,d1x2,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
    ·linarith only[d1x3,h.q.hv.1,ez,ezr,h.q.hc,h.bi,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,d2x0,h.q.hv.1,d3x0,h.q.hc,h.bi,h.pay.pole.1,ezr,d0x0,un,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
      ·linarith only[h.limit,d3x0,h.q.he.1,h.q.hc,h.bi,d1x0,h.q.hr,h.q.hv.1,ut,erz,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d3x0,d0x0,d2x0,h.q.he.1,h.q.hc,h.bi,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
      ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,d3x1,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
     ·linarith only[d1x3,d2x0,h.q.he.1,hz.hw,h.q.hc,h.bi,ezr,h.q.hv.2,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,d2x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[d3x0,hz.hw,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,ezr,h.limit,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,d2x0,h.pay.pole.1,un,h.q.hc,h.bi,h.q.hv.1,d0x0,ezr,h.q.hr,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[d3x0,hz.hw,h.q.hv.2,h.q.hc,h.bi,ezr,h.limit,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,d2x0,h.q.hv.1,d3x0,h.q.hc,h.bi,un,ezr,d0x0,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
      ·linarith only[h.limit,d3x0,h.q.he.1,h.q.hv.1,h.q.hc,h.bi,d1x0,h.q.hr,erz,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d2x1,h.q.hr,re,h.q.hc,h.bi,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[d3x1,h.q.hr,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,erz,bzero,z0x0]
     ·linarith only[d1x3,d2x0,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hz.hw,bzero,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,d2x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[h.limit,d3x0,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hz.hw,bzero,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,d2x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[h.limit,d3x0,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hz.hw,bzero,z0x0]
   ·linarith only[d0x1,hz.hw,ezr,az,ez,h.q.hc,h.bi,bone,h.q.hv.2,d0x0,av,un,h.q.hL,h.q.hX,z0x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,bone,h.q.hv.2,ezr,erz,h.q.hL,h.q.hX,z0x1,d1x0,z0x0]
    ·linarith only[d0x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,h.bi,d1x1,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.hi,bzero,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[d1x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,d2x0,bzero,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.he.1,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,h.pay.pole.1,erz,h.q.hc,h.bi,h.q.hr,h.limit,d2x1,ezr,un,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.bi,h.q.he.1,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.pay.pole.1,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,un,h.q.hL,h.q.hX,z0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,h.pay.pole.1,h.q.hr,h.q.hL,h.q.hX,z0x1,ezr,bzero,z0x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[ut,h.q.he.1,erz,h.q.hc,h.bi,ezr,d4x0,h.q.hr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x1,erz,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,erz,h.q.hc,h.bi,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d1x3,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,ezr,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.he.1,d1x3,h.q.hr,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ezr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d1x3,vr,ez,erz,h.q.hc,h.bi,h.q.hi,av,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,bzero,z0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d3x0,d1x1]
      ·linarith only[d1x3,erz,h.q.hi,ezr,h.q.hc,h.bi,d2x0,d3x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
      ·linarith only[d3x1,d2x0,h.pay.pole.1,h.q.hr,h.q.hc,h.bi,h.q.he.1,ezr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,erz,bzero,z0x0]
      ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
      ·linarith only[d3x0,d2x0,h.q.hv.1,ezr,h.q.hi,h.q.hc,h.bi,d1x3,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,erz,bzero,z0x0]
      ·linarith only[d3x0,d2x0,h.q.hi,h.q.he.1,d1x2,h.q.hc,h.bi,h.q.hr,ezr,ut,h.q.hL,h.q.hX,z0x1,erz,bzero,z0x0]
    ·linarith only[d1x3,h.q.hv.1,ez,ezr,h.q.hc,h.bi,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,bzero,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[hz.hw,ut,h.q.he.1,h.q.hc,h.bi,d2x0,h.q.hr,d1x0,erz,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[h.limit,d3x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,d2x1,h.q.hr,erz,h.q.hc,h.bi,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
      ·linarith only[h.q.hv.2,d3x1,h.q.hr,h.limit,erz,h.q.hc,h.bi,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
     ·linarith only[d1x3,d2x0,h.q.he.1,hz.hw,h.q.hc,h.bi,ezr,h.q.hv.2,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,d2x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[d3x0,hz.hw,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,ezr,h.limit,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,d2x0,h.q.hv.1,ut,h.q.hc,h.bi,h.q.he.1,erz,ezr,h.q.hr,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[d3x0,hz.hw,h.q.hv.2,h.q.hc,h.bi,ezr,h.limit,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[hz.hw,ut,h.q.he.1,h.q.hc,h.bi,d2x0,h.q.hr,d1x0,erz,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[h.limit,d3x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[d3x1,h.q.hr,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,bzero,z0x0]
     ·linarith only[d1x3,d2x0,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hz.hw,bzero,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,d2x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[h.limit,d3x0,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hz.hw,bzero,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,d2x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,bzero,z0x0]
      ·linarith only[h.limit,d3x0,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hz.hw,bzero,z0x0]
  ·linarith only[rb,hz.hw,ez,az,h.pay.floor,h.q.hc,h.bi,erz,h.q.hv.2,ezr,bone,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
  ·linarith only[rb,hz.hw,ez,ezr,h.q.hc,h.bi,uv,h.q.hv.2,um,bone,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,zSpec72] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[d0x0,d2x0,kwz,ez,h.q.hc,h.bi,h.q.hi,h.pay.pos,uk,ut,h.q.hL,d1x1,z0x1,bzero,z0x0]
     ·linarith only[d0x0,kwz,ez,h.q.hc,h.bi,bone,uk,h.pay.pos,h.q.hi,av,h.q.hL,d1x1,z0x1,d2x2,bzero,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,kwz,ez,d3x0,z0x0]
      ·linarith only[d2x0,d3x0,d0x0,h.q.hc,h.bi,h.so,h.q.hi,h.pay.pos,ut,h.q.hL,h.q.hX,z0x1,h.q.he.2,bzero,d1x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (3) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,kwz,ez,d4x0,z0x0]
       ·linarith only[d3x0,d4x0,d0x0,h.q.hc,h.bi,d2x0,h.q.hi,h.pay.pos,h.so,h.q.hL,h.q.hX,z0x1,h.q.he.2,bzero,d1x0]
      ·linarith only[h.q.he.1,kwz,uk,h.q.hc,h.bi,bone,d3x2,ut,ez,d2x2,h.q.hL,h.q.hX,z0x1,d3x0,d0x0,z0x0]
    ·linarith only[h.q.he.2,kwz,ut,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,d0x0,h.q.hL,h.q.hX,z0x1,um,bzero,d1x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,zSpec72] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[kz,ez,h.q.hi,h.q.hc,h.bi,kwz,h.pay.pos,uv,ut,h.q.hL,d1x1,z0x1,d0x0,bzero,z0x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,ez,h.q.hi,h.q.hc,h.b0,h.pay.pos,uv,ut,d2x0,h.q.hL,h.q.hX,z0x1,d0x0,bzero,z0x0]
     ·linarith only[kz,ez,d2x1,h.q.hi,h.q.hc,h.bi,h.pay.pos,uv,ut,d0x0,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
    ·linarith only[ut,ez,kwz,h.q.hi,h.q.hc,h.bi,kz,h.pay.pos,uv,h.q.hL,h.q.hX,z0x1,d0x0,bzero,d1x0]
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
  ·rcases CJet73x53geFarG32Psi73skipzx253a0n0sb more with d0x0|d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.bi,d1x0,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.bi,av,d1x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,bzero,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.hi,h.q.hc,h.bi,h.q.he.1,av,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,bzero,hg]
   ·linarith only[h.so,d0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,z0x0,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,bzero,hg]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,d1x0,h.pay.pos,uv,ut,h.q.hL,d0x0,z0x1,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.bi,av,d1x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,d0x0,z0x1,bzero,hg]
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,gr,ie,h.bi,cm,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,bzero,d0x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,uv,ut,d0x1,h.q.hX,z0x2,bzero,z0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,h.bi,av,cm,h.q.hi,uv,ut,h.q.hL,h.q.hX,z0x2,bzero,d0x0]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,ut,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,bzero,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,bzero,z0x0]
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
   have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,re,h.so,h.q.hi,d0x0,h.q.hc,h.bi,ie,av,h.pay.pos,h.pay.pole.1,un,xmu,h.q.hr,wax1,lmu,bzero,hg]
    ·have d1x0:=d0x0
     linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,ut,wax0,hX,wax1,lmu,bzero,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,re,h.so,h.q.hi,d0x0,h.q.hc,h.bi,ie,av,h.pay.pos,h.pay.pole.1,un,wax3,lmu,hg,xmu,bzero,h.q.hr]
    ·have d1x0:=d0x0
     linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,ut,wax3,wax0,hg,xmu,bzero,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,re,h.so,h.q.hi,h.q.hr,h.q.hc,h.bi,ie,av,h.pay.pos,h.pay.pole.1,un,hg,d0x0,xmu,lmu,bzero,wax3]
    ·have d1x0:=d0x0
     rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,hk,h.q.he.2,lmu,wax0,h.q.hc,h.bi,d2x0,h.pay.pos,d3x0,ut,hg,d0x0,xmu,h.q.hv.2,bzero,wax3]
      ·rcases step53 k (4) with d4x0|d4x0
       ·linarith only[hk,ie,lmu,wax0,h.q.hc,h.q.hv.1,h.so,h.q.hv.2,h.pay.pos,d4x0,hg,d0x0,xmu,um,ut,bzero,wax3]
       ·linarith only[d3x1,hk,h.q.he.2,d2x0,h.q.hv.2,wax0,h.q.hc,h.bi,d4x0,lmu,d3x0,av,hg,d0x0,xmu,bone,um,wax3]
     ·rcases step53 k (5) with d3x0|d3x0
      ·linarith only[wax1,hk,wax2,h.so,cm,g0x0,d3x0,d2x0,h.pay.pos,um,ut,ie,h.b0,h.q.hv.1,bzero,wax3]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·linarith only[d3x0,hk,h.q.he.1,d4x0,wax0,h.q.hc,h.bi,h.q.hi,h.pay.pos,d5x0,ut,hg,d0x0,xmu,lmu,bzero,wax3]
        ·linarith only[d5x2,hk,d4x0,bone,ie,wax0,h.q.hc,h.bi,av,h.q.hi,d5x0,cm,d0x0,xmu,d3x0,um,lmu,wax3]
       ·have vr:=hv d4x0
        linarith only[h.so,hk,wax2,g0x0,h.bi,h.q.hi,ie,h.pay.pos,uv,ut,cm,wax1,d2x0,d4x0,bzero,wax3]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,re,h.so,h.q.hi,d0x0,h.q.hc,h.bi,ie,av,h.pay.pos,h.pay.pole.1,un,h.q.hr,hg,xmu,lmu,bzero,wax2]
    ·have d1x0:=d0x0
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[d3x0,wax0]
      ·exfalso;linarith only[d3x1,wax0]
      ·linarith only[h.q.hK,hk,h.q.he.1,d2x0,g0x0,h.bi,h.q.hi,h.pay.pos,ur,ut,wax1,cm,d3x0,h.q.hr,bzero,wax2]
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,g0x0,h.bi,h.q.hi,ie,h.pay.pos,uv,ut,wax1,cm,wax0,d3x0,bzero,wax2]
      ·obtain ⟨d4x0,d4x1⟩:=And.intro d3x0 d3x1
       rcases jlz with d5x0|⟨d5x0,d5x1⟩|d5x0
       ·exfalso;linarith only[d5x0,wax0]
       ·exfalso;linarith only[d5x1,wax0]
       ·linarith only[vr,ie,h.q.hi,g0x0,h.bi,h.so,h.pay.pos,uv,ut,wax1,cm,d5x0,hk,h.q.he.2,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,av,h.bi,ie,cm,h.pay.pos,h.pay.pole.1,un,y,hX,xmu3,lmu3,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,re,d0x0,h.so,h.bi,xmu3,ie,h.pay.pole.1,un,y,h.q.hi,h.q.hr,h.pay.pos,av,lmu3,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,h.q.he.1,d1x0,h.so,h.bi,xmu,ie,h.pay.pole.1,un,xmu3,h.q.hi,lmu,y,av,h.pay.pos,bzero,g0x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,g0x0]
     ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.bi,d2x1,h.pay.pos,uv,ut,y,rv,xmu3,lmu3,ur,d1x0,bzero,g0x0]
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,d2x1,h.q.hv.2,h.q.hi,d0x0,hk,h.bi,ie,h.pay.pos,uv,ut,y,d3x0,xmu3,lmu3,d1x0,bzero,d2x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hK,d3x0,h.q.he.1,d4x0,d2x1,xmu3,h.bi,h.q.hr,h.q.hi,h.pay.pos,ut,d3x1,hk,ur,y,d1x0,bzero,d2x0]
       ·have vr:=hv d4x0
        linarith only[h.so,d3x0,uv,d2x1,xmu3,h.bi,h.q.hi,ie,h.pay.pos,d4x0,ut,d3x1,hk,rv,y,d1x0,bzero,d2x0]
     ·linarith only[h.so,hk,h.q.hi,d2x1,d0x0,h.bi,ie,h.pay.pos,uv,ut,y,rv,xmu3,lmu3,ur,d1x0,bzero,cm]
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
  ·have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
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
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·linarith only[hw,high.eq,ut,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,av,hg,ie,h.pay.pos,wax1,h.q.hX,wax2,bzero,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,d1x0,h.b0,h.q.hv.2,hg,wax0]
     ·linarith only[hg,h.pay.pos,h.pay.pole.1,av,d1x0,h.q.hc,h.b0,wax0,d0x0,la,high.eq,un,h.q.hL,h.q.hX,wax1,bzero,h.q.hv.1]
    ·linarith only[d0x0,uv,av,h.q.hi,cm,high.eq,h.bi,wax0,h.pay.pos,g0x0,ut,h.q.hL,h.q.hX,wax1,h.so,bzero,ie]
   ·linarith only[av,high.eq,h.bi,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,hg,h.pay.pole.1,un,wax1,wax2,wax3,bzero,wax0]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d1x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
     ·exfalso;linarith only[ie,high.eq,h.q.hv.1,d0x0,h.q.ha,h.so,h.b0,hg,d1x0,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·linarith only[h.q.hi,high.eq,h.pay.pos,d2x0,cm,g0x0,h.bi,d1x0,d3x0,d0x0,wax0,ut,h.q.hL,wax1,wax2,bzero,la]
       ·linarith only[cm,d3x0,h.pay.pos,h.q.hi,g0x0,h.bi,d1x0,h.q.he.1,d2x0,ut,h.q.hL,wax1,wax2,h.so,bzero,wax0]
      ·linarith only[high.eq,h.q.hi,h.so,d2x2,d1x0,h.q.hc,h.bi,h.pay.pos,hg,d2x1,um,h.q.hL,wax1,wax2,h.q.he.1,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,d1x1,h.q.he.2,d1x3,hg,d2x0,wax0]
      ·linarith only[high.eq,h.pay.floor,d1x0,uv,cm,h.q.hi,g0x0,h.bi,d2x0,ie,ut,h.q.hL,wax1,wax2,d1x1,bzero,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.pay.floor,h.q.hv.1,lm,ie,high.eq,g0x0,h.bi,h.q.he.2,cm,high.w2,av,ut,h.q.hL,h.q.hX,y7,bzero,wax0]
    ·linarith only[ge8,h.pay.floor,ie,lm,h.q.hv.1,high.eq,g0x0,h.bi,h.q.he.2,cm,high.w2,av,ut,h.q.hL,h.q.hX,wax1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.he.1,g0x1,high.w2,lm,h.bi,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,g0x1,h.q.he.1,high.w2,lm,high.eq,h.bi,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,lm,h.bi,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
