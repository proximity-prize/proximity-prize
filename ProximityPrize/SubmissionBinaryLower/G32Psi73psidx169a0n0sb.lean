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
theorem G32Psi73psidx169a0n0sb:JRulesB72 .d .psi 32 ⟨10059602124565731026416457458083137425920,10059602124565731026416457458083137425920,-11322166441774401380689303555619179242112,2852180811877182909449173553287423857300,6359680826011663928374220614444492242060,-9211861637888846837823394167731916099360,-1600603921613521145665363486807986458220,0,216100283717214117332191348620355873875,7839574774898016078355634740991842843680,228594637455752172108779331393843466080,-2379538452199071391354428563818252891920,-3896919644992172218189463419017197078535,0,402167994911902549736370733438544111145,0,87370985962918553201076243130255353015⟩ 250318131946382506739049049515120409470 0:=by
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
    ·linarith only[z0x0,h.q.hv.1,erz,h.q.hi,h.q.hc,ezr,h.pay.pos,d1x0,z0x1,z0x3,d0x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,h.q.hv.1,erz,h.q.hi,h.q.hc,ezr,h.pay.pos,d1x0,z0x1,z0x3,d0x4,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d1x0,z0x1,z0x3,d0x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d3x1,h.pay.pos,d1x0,ut,h.q.hL,z0x1,d0x1,d2x0,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·linarith only[d3x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d3x2,d1x0,un,h.q.hL,z0x1,d0x1,d4x0,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,h.q.hr,d1x0,ut,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[h.limit,h.q.hv.2,h.q.hv.1,h.q.hc,ezr,erz,d4x1,d1x0,h.q.hr,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d3x2,d1x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.q.he.1,erz,d1x0,un,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.q.he.1,erz,d1x0,un,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·linarith only[d3x3,h.q.hr,d1x0,h.q.hc,ezr,erz,un,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.limit,h.q.hr,ut,h.q.hc,h.q.hv.2,erz,d1x0,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
        ·linarith only[h.limit,d5x1,h.q.hv.2,h.q.he.1,h.q.hc,erz,h.q.hv.1,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,d3x3,h.q.hr,h.q.hc,erz,h.q.hv.1,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.1,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d3x3,d4x0,ez,d2x0,h.q.hc,h.q.hv.2,d3x2,d1x0,ut,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d3x2,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.hv.1,d5x0,h.q.hc,d1x0,ezr,d2x0,un,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·linarith only[h.q.hr,d5x0,h.q.he.1,h.limit,h.q.hc,d1x0,h.q.hv.1,ut,erz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d3x3,d5x0,d2x0,d4x0,h.q.hv.1,h.q.hc,ezr,d1x0,un,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,ezr,d5x1,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.hv.1,h.q.hr,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,ez,h.q.hv.2,h.q.hc,ezr,h.limit,erz,d1x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,d1x0,un,h.q.hc,h.q.hv.1,d2x0,ezr,h.q.hr,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.q.hv.2,h.q.hc,ezr,h.limit,erz,d1x0,un,h.q.hL,z0x1,d0x1,ez,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,d7x0,d5x0,h.q.hc,d1x0,re,d2x0,ezr,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
          ·linarith only[h.q.hr,d7x0,ut,h.limit,h.q.hc,d1x0,erz,h.q.hv.1,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d3x3,erz,h.q.hr,re,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x1,h.q.hr,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
         ·linarith only[d3x3,d6x0,ez,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[h.limit,d7x0,ez,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[h.limit,d7x0,ez,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exfalso;linarith only[h.q.he.1,d2x0,d5x0,vr,vw,d3x2,h.q.hv.2,z0x0]
       ·linarith only[d3x3,ez,h.q.hv.2,d2x0,h.q.hc,erz,d4x0,d3x2,d1x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[d2x0,h.limit,ez,ezr,d1x0,h.q.hc,d3x1,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·linarith only[d3x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d3x2,d1x0,un,h.q.hL,z0x1,d0x1,d4x0,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,h.q.hr,d1x0,ut,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[d4x0,h.q.hr,erz,h.q.hc,ezr,h.limit,h.q.hv.2,d1x0,un,h.q.hL,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d3x2,d1x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,d1x0,h.q.hr,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[d4x0,d1x0,h.limit,erz,h.q.hv.2,h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hL,z0x1,d0x1,ezr,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d1x0]
         ·exfalso;linarith only[d6x0,d3x1]
         ·linarith only[d3x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d6x0,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
         ·linarith only[d3x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,d3x3,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.hr,ez,h.q.hc,h.q.he.1,h.q.hv.1,d1x0,ut,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
        ·linarith only[h.limit,d5x1,erz,ez,h.q.hc,h.q.he.1,h.q.hr,h.q.hv.1,d1x0,h.q.hL,z0x1,d0x1,ut,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,d3x3,h.q.hc,h.q.hv.1,h.q.hv.2,ezr,d1x0,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ut,h.limit,h.q.hv.1,d1x0,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,erz,h.q.hc,ut,h.q.hv.2,h.q.hv.1,d1x0,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
       ·linarith only[d3x3,d4x0,ez,erz,h.q.hc,h.q.hi,d1x0,un,re,h.q.hL,z0x1,d0x1,ezr,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d3x2,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,hz.hw,ut,h.q.he.1,h.q.hc,d4x0,h.q.hr,d1x0,erz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.q.hr,d5x0,h.limit,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,erz,d1x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d5x0,d4x1,h.q.hr,d4x0,erz,h.q.hc,ezr,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
        ·linarith only[h.q.hv.2,d5x1,h.limit,h.q.hr,erz,h.q.hc,ezr,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,ez,h.q.hv.2,h.q.hc,ezr,h.limit,erz,d1x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,d1x0,h.q.hv.1,h.q.hc,h.q.he.1,erz,ezr,h.q.hr,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.q.hv.2,h.q.hc,ezr,h.limit,erz,d1x0,un,h.q.hL,z0x1,d0x1,ez,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,hz.hw,ut,h.q.he.1,h.q.hc,d4x0,h.q.hr,d1x0,erz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.q.hr,d5x0,h.limit,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,erz,d1x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d3x3,d4x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d3x3,d4x0,ez,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
    ·linarith only[d1x2,hz.hw,h.q.he.1,az,ez,h.q.hc,bone,ezr,h.pay.pos,av,un,h.q.hL,z0x1,d0x1,z0x0]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[h.q.hr,ut,erz,h.pay.floor,h.q.hc,av,re,d1x0,h.q.hv.1,h.pay.pos,h.q.hL,z0x1,d0x2,bzero,z0x0]
    ·linarith only[hz.hw,h.q.he.1,az,ez,h.q.hc,bone,ezr,h.pay.pos,av,un,d1x2,h.q.hL,z0x1,d0x2,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d1x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,z0x1,d0x1,bzero,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·linarith only[d1x0,h.limit,ez,ezr,d2x0,h.q.hc,d3x1,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
      ·linarith only[d3x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·linarith only[d3x3,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,re,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d3x2,ez,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·linarith only[d3x3,d1x0,ez,erz,h.q.hc,ezr,h.q.hi,d2x0,un,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
      ·linarith only[d3x3,d1x0,ez,h.q.hi,h.q.hc,ezr,d2x0,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x2,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.q.hL,z0x1,d0x1,ezr,d1x0,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,ez,ezr,h.q.hc,uv,h.q.hv.2,um,bone,h.q.hL,z0x1,d0x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases cashZ with d1x0|d1x0|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d2x0,d3x0,kwz,h.q.hi,h.q.hc,ez,uk,h.pay.pos,ut,h.q.hL,z0x1,d0x2,bzero,z0x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (3) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,kwz,ez,d5x0,z0x0]
        ·linarith only[d4x0,d5x0,d2x0,h.q.hc,h.b0,bone,h.q.hi,h.pay.pos,h.so,h.q.hL,z0x1,d0x2,h.q.he.2,bzero,d0x0]
       ·linarith only[h.q.he.2,kwz,uk,h.q.hc,bone,d4x2,h.pay.pos,ez,d3x2,h.q.hL,z0x1,d0x2,d4x0,d2x0,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[kz,ez,h.q.hi,h.q.hc,kwz,h.pay.pos,uv,d2x4,h.q.hL,z0x1,d0x2,d2x0,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d2x0,d3x0,kwz,h.q.hi,h.q.hc,ez,uk,h.pay.pos,ut,h.q.hL,z0x1,d0x2,z0x0,bzero]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (3) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.hv.1,kwz,ez,z0x0]
        ·linarith only[d4x0,d5x0,d2x0,h.q.hc,h.b0,bone,h.q.hi,h.pay.pos,h.so,h.q.hL,z0x1,d0x2,h.q.he.2,d0x0,bzero]
       ·linarith only[d3x2,h.q.he.2,kwz,uk,h.q.hc,bone,d4x2,h.pay.pos,ez,h.q.hL,z0x1,d0x2,d4x0,z0x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[kz,ez,h.q.hi,h.q.hc,kwz,h.pay.pos,uv,d2x4,h.q.hL,z0x1,d0x2,d2x0,z0x0,bzero]
    ·exfalso;linarith only[d1x0,z0x0]
   ·linarith only[kz,kwz,h.q.hi,h.q.hc,ez,uk,h.pay.pos,bone,h.q.hL,z0x1,d0x2,uv,bzero,z0x0]
   ·rcases cashZ with d1x0|d1x0|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exfalso;linarith only[kwz,d4x0,h.q.hv.1,ez,d0x0]
       ·linarith only[d3x0,h.q.hK,d2x0,h.q.hc,kwz,h.q.hi,h.pay.pos,ut,d4x0,h.q.hL,z0x1,d0x1,h.q.he.2,bzero]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (7) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,d5x0,ez,d0x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d3x0,d4x0,d6x0]
         ·linarith only[bone,un,h.q.hK,d2x0,h.q.hc,d6x0,h.q.hi,h.pay.pos,kwz,d5x0,h.q.hL,z0x1,d0x1,h.q.he.2]
       ·linarith only[d4x2,h.q.he.2,d3x2,h.q.hc,bone,uk,h.pay.pos,ez,kwz,h.q.hL,z0x1,d0x1,d4x0,d2x0,d0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[ut,ez,h.q.hi,h.q.hc,kz,h.pay.pos,d2x4,d2x0,kwz,h.q.hL,z0x1,d0x1,bzero,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,kz,bzero,d1x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x2,kz,d0x0,bzero]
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
    ·linarith only[h.q.hK,d1x0,h.q.he.2,h.q.hi,h.pay.floor,h.q.hc,av,h.q.hv.2,h.pay.pos,bone,h.q.hL,z0x1,d0x1,uv,bzero,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.q.hL,z0x1,d0x1,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.hv.1,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hc,h.b0,h.q.he.2,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.hv.1,bzero,hg]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·rcases step53 k (14) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·exfalso;linarith only[h.so,z0x0,d3x0,h.q.ha,d4x0,h.b0,h.q.hv.1,d1x0,hg]
       ·linarith only[z0x0,h.so,h.q.he.2,h.q.ha,d4x0,h.q.hc,h.b0,h.q.hv.1,d1x0,h.pay.pos,av,d2x0,h.q.hL,z0x1,d0x2,bzero,hg]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[d3x0,z0x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,d2x0,d4x0,h.q.hL,z0x1,d0x2,h.so,bzero,hg]
       ·linarith only[h.so,z0x0,h.q.he.2,h.q.hi,av,h.q.hc,h.b0,d4x1,d1x0,h.pay.pos,d4x0,d2x0,h.q.hL,z0x1,d0x2,bzero,hg]
     ·linarith only[h.so,z0x0,h.q.he.2,d2x0,h.q.hv.1,un,h.q.hc,h.b0,bone,d1x0,h.pay.pos,h.q.hi,h.q.hL,z0x1,d0x2,av,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,h.q.he.2,h.q.hc,h.b0,hg,h.q.hv.2,uv,bone,d0x1,z0x2,d0x2,h.q.hv.1,bzero,z0x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d1x0,ef,h.q.ha,h.q.hi,h.q.hc,h.b0,av,hg,h.q.he.1,d2x0,d0x1,z0x2,d0x2,bzero,d0x0]
     ·linarith only[d2x0,h.so,d1x0,h.q.he.1,her,h.q.hi,h.q.hc,h.b0,bone,hg,h.pay.pos,un,d0x1,z0x2,d0x2,av,d0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,av,cm,h.q.hi,uv,bone,h.q.hL,z0x2,d0x1,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,bone,cm,uv,h.q.hi,h.q.hL,z0x2,d0x1,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,uv,cm,h.q.hi,bone,h.q.hL,z0x1,d0x1,bzero,z0x0]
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
     linarith only[hk,h.q.hi,h.so,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,d0x0,wax1,d0x1,lmu,bzero,hg]
    ·have d2x0:=d1x0
     linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,d0x0,wax1,d0x1,lmu,h.q.hv.1,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.hi,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,wax3,d0x0,hg,d0x3,d2x0,bzero,wax1]
    ·have d2x0:=d1x0
     linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,wax3,d0x0,hg,d0x3,h.q.hv.1,d2x0,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.2,h.q.hv.1,h.pay.pos,av,bone,hg,d1x0,d0x3,lmu,bzero,wax3]
    ·have d2x0:=d1x0
     linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,hg,d1x0,d0x3,lmu,h.q.hv.1,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hi,h.so,ie,d1x0,g0x0,h.b0,h.q.he.1,un,h.pay.pos,av,bone,re,cm,d0x2,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·linarith only[hk,h.q.hs,ue,d6x0,g0x0,h.q.he.1,h.q.hi,h.pay.pos,d5x0,d0x2,wax0,ur,cm,bzero,wax2]
      ·have vr:=hv d6x0
       linarith only[h.so,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,d5x0,d0x2,wax0,rv,d6x0,cm,bzero,wax2]
     ·linarith only[h.so,hk,re,d5x0,h.q.hi,g0x0,h.b0,h.q.hs,h.pay.pos,bone,un,d0x2,wax0,rv,cm,wax2]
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
     ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hv.1,h.b0,h.q.he.2,cm,h.pay.pos,av,bone,y2,y,hL,lmu3,d2x0,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.hv.1,d0x0,h.so,h.b0,un,h.q.he.2,lmu,bone,y,h.q.hi,lmu3,h.pay.pos,y2,av,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,h.q.hv.1,d0x0,h.so,h.b0,un,h.q.he.2,bone,y2,h.q.hi,lmu3,re,y,h.pay.pos,av,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,d1x0,rv,d0x0,h.so,h.b0,un,h.q.he.2,bone,y2,h.q.hi,re,y,h.pay.pos,d2x0,av,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d0x0,h.q.hv.1,d1x0,h.so,h.b0,un,h.q.he.2,lmu3,bone,h.q.hi,lmu2,y,y2,d2x0,av,h.pay.pos,bzero,g0x0]
     ·linarith only[cm,hk,d0x0,h.q.hv.1,d1x0,h.so,h.b0,un,h.q.he.2,lmu3,bone,y,h.q.hi,lmu2,h.pay.pos,y2,av,d2x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.1,d2x0,h.so,h.b0,un,h.q.he.2,bone,y2,h.q.hi,lmu,re,y,h.pay.pos,av,d1x0,bzero,g0x0]
     ·linarith only[h.so,hk,h.q.hi,d0x0,ur,h.b0,cm,h.pay.pos,uv,bone,y2,rv,y,lmu3,d2x0,ue,d1x0,bzero,g0x0]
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
    ·linarith only[hw,high.eq,d1x0,h.q.hv.1,h.so,h.q.he.2,h.q.hc,h.b0,av,hg,la,h.pay.pos,wax1,wax2,d0x2,bzero,wax0]
    ·linarith only[d1x0,high.eq,h.pay.pos,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,un,hg,bone,la,hw,wax1,wax2,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases fresh73 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,wax0]
    ·obtain ⟨d2x0,d2x1⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (14) with d5x0|d5x0
       ·rcases step53 r (28) with d6x0|d6x0
        ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,d6x0,h.b0,h.q.hv.2,hg,wax0]
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·linarith only[hg,d6x0,av,h.pay.pos,la,h.q.hc,h.b0,d7x0,d4x0,wax0,high.eq,d3x0,h.q.hL,wax1,d1x1,d5x0,bzero]
         ·exfalso;linarith only[hg,d5x0,d7x3,wax0,d7x1,high.eq,h.q.he.2]
       ·linarith only[d5x0,d4x0,h.so,h.q.hi,cm,g0x0,h.b0,wax0,h.pay.pos,uv,d3x0,h.q.hL,wax1,d1x1,ie,bzero]
      ·rcases step53 r (30) with d5x0|d5x0
       ·linarith only[h.q.hv.1,high.eq,h.q.he.2,h.so,d4x2,h.pay.pos,h.q.hc,d5x0,wax0,hg,h.b0,um,d3x0,h.q.hL,wax1,d1x1,bzero]
       ·linarith only[h.q.he.2,d5x0,d3x0,cm,uv,g0x0,h.b0,wax0,h.so,h.q.hi,h.q.hv.1,h.q.hL,wax1,d1x1,h.pay.pos,bzero]
     ·linarith only[d3x0,high.eq,bone,h.so,la,h.q.hv.1,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.he.1,h.q.hL,wax1,d1x1,wax0,av]
    ·exfalso;linarith only[wax0,d1x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[av,high.eq,h.b0,h.so,la,h.q.ha,h.q.hc,h.q.he.1,h.pay.pos,hg,bone,h.q.hv.1,wax1,wax3,d0x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases step53 r (22) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d4x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
       ·exfalso;linarith only[ie,high.eq,h.q.hv.1,d3x0,h.q.ha,h.so,h.b0,hg,d4x0,wax0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.he.2,h.q.hi,d3x0,d2x0,g0x0,h.b0,d4x0,cm,h.pay.pos,h.so,d1x0,h.q.hL,wax2,d0x2,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,d4x1,h.q.he.2,d4x3,hg,d5x0,wax0]
        ·linarith only[high.eq,h.pay.floor,d4x0,uv,cm,h.q.hi,g0x0,d5x0,ie,d1x0,h.q.hL,wax2,d0x2,d4x1,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
      ·exfalso;linarith only[h.so,h.b0,h.q.hv.1,d2x2,high.eq,d3x0,h.q.he.2,hg,h.q.hv.2,wax0]
      ·rcases step53 k (21) with d4x0|d4x0
       ·linarith only[h.q.hv.1,h.pay.pos,h.so,g0x0,h.b0,d4x0,ie,d3x0,um,d1x0,h.q.hL,wax2,d0x2,cm,bzero,wax0]
       ·linarith only[d4x0,d3x0,high.eq,d2x2,g0x0,uv,cm,h.q.hi,d2x1,d1x0,h.q.hL,wax2,d0x2,h.pay.pos,bzero,wax0]
    ·rcases step53 r (22) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exfalso;linarith only[d3x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,h.q.hv.2,h.q.hv.1,wax0]
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.ha,h.so,h.b0,hg,d3x0,ie,d2x0,wax0]
     ·linarith only[d1x0,high.eq,bone,h.so,h.pay.pos,la,h.q.hc,h.b0,hg,h.q.hi,un,d2x0,h.q.hL,wax2,d0x2,av,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,high.w2,h.q.hv.2,d1x0,lm,g0x0,ie,bone,h.pay.pos,cm,av,wax1,wax2,d0x2,high.eq,wax0]
     ·rcases step53 p (53) with d3x0|d3x0
      ·linarith only[d2x3,h.q.hv.1,h.q.hv.2,d2x1,h.q.he.2,high.eq,g0x0,cm,d2x0,ut,wax1,wax2,d0x2,d3x0,bzero,wax0]
      ·rcases step53 e (0) with d4x0|d4x0
       ·linarith only[d2x3,h.q.hi,d2x1,d4x0,h.q.ha,high.eq,g0x0,cm,ie,d2x0,ut,wax1,wax2,d0x2,bzero,wax0]
       ·rcases step53 k (26) with d5x0|d5x0
        ·linarith only[d5x0,lm,high.w2,high.eq,d4x0,g0x0,av,d3x0,cm,d2x0,h.q.hv.2,wax1,wax2,d0x2,bzero,wax0]
        ·linarith only[d2x3,d1x0,d2x2,d5x0,h.q.ha,high.eq,g0x0,cm,d4x0,d2x0,ut,wax1,wax2,d0x2,bzero,wax0]
     ·linarith only[d2x3,high.eq,cm,h.q.ha,g0x0,h.q.he.2,d2x1,lm,d2x0,ut,wax1,wax2,d0x2,d1x0,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,d2x1,high.eq,ie,g0x0,lm,cm,h.q.he.1,d2x0,ut,wax1,wax2,d0x2,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,cm,h.q.he.1,high.eq,g0x0,ie,d2x1,lm,d2x0,ut,wax1,wax2,d0x2,bzero,wax0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d2x0,d1x4]
     ·linarith only[d2x3,d1x0,high.w2,h.q.hv.2,high.eq,g0x0,cm,h.q.he.2,uv,d1x4,wax1,wax2,d0x2,d1x1,bzero,wax0]
     ·exfalso;linarith only[high.w2,h.q.hi,d1x0,h.q.he.2,d2x2,d1x1]
     ·exfalso;linarith only[d1x0,ie,d2x1,high.w2,d1x1]
     ·exfalso;linarith only[d1x0,d2x1,ie,high.w2,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,high.w2,h.q.hv.2,h.pay.floor,ie,g0x0,lm,cm,h.q.hv.1,bone,av,h.q.hL,y7,d0x1,high.eq,wax0]
     ·linarith only[d1x3,h.q.hv.1,h.q.he.2,high.eq,lm,d1x1,g0x0,cm,d1x0,ut,h.q.hL,y7,d0x1,high.w2,bzero,wax0]
     ·linarith only[d1x3,h.q.hv.2,cm,high.w5,high.w2,g0x0,h.q.he.2,h.q.hi,d1x0,ut,h.q.hL,y7,d0x1,high.eq,bzero,wax0]
     ·linarith only[d1x3,h.q.hv.1,cm,high.eq,ie,d1x1,g0x0,h.q.he.1,lm,d1x0,ut,h.q.hL,y7,d0x1,bzero,wax0]
     ·linarith only[d1x3,cm,h.q.he.1,d1x1,high.eq,g0x0,h.q.hv.1,lm,d1x0,ut,h.q.hL,y7,d0x1,ie,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,h.q.hv.2,high.w2,ie,g0x0,cm,high.eq,lm,bone,un,h.q.hL,wax1,d0x1,h.pay.floor,ge8]
     ·linarith only[d1x3,high.eq,high.w2,d1x1,lm,h.q.hv.1,g0x0,cm,h.q.he.2,d1x0,ut,h.q.hL,wax1,d0x1,bzero,ge8]
     ·linarith only[d1x3,h.q.he.2,cm,high.w5,h.q.hv.2,g0x0,high.w2,h.q.hi,d1x0,ut,h.q.hL,wax1,d0x1,high.eq,bzero,ge8]
     ·linarith only[d1x3,lm,h.q.he.1,high.eq,ie,d1x1,g0x0,h.q.hv.1,cm,d1x0,ut,h.q.hL,wax1,d0x1,bzero,ge8]
     ·linarith only[d1x3,h.q.hv.1,cm,d1x1,h.q.he.1,g0x0,high.eq,lm,d1x0,ut,h.q.hL,wax1,d0x1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,high.eq,la,g0x1,h.q.ha,d0x0,h.b0,h.q.he.1,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,bzero,g0x0]
   ·linarith only[h.so,h.q.ha,av,g0x1,high.eq,la,h.b0,h.pay.pos,g0x0,h.q.he.1,bone,h.q.hv.1,d0x1,y,y2,bzero,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.mains60 high with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.2,h.q.ha,d4x0,g0x0,lm,h.q.hv.1]
       ·rcases step53 r (42) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,d3x1,h.q.ha,d4x0,d5x0,g0x0]
        ·rcases step53 e (0) with d6x0|d6x0
         ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
          ·exfalso;linarith only[d5x0,d7x0,d6x0]
          ·linarith only[d3x3,high.eq,g0x0,g0x1,d7x0,h.q.hi,d6x0,ie,d2x0,ut,h.q.hL,y,y2,d3x1,bzero,d0x0]
         ·rcases step53 k (45) with d7x0|d7x0
          ·linarith only[high.eq,d5x0,g0x1,h.q.hv.2,d6x0,d7x0,g0x0,d3x2,h.pay.pos,d2x0,ut,h.q.hL,y,y2,bzero,d0x0]
          ·linarith only[d3x3,high.eq,h.q.ha,g0x1,h.q.hi,g0x0,d1x0,d7x0,d5x0,d2x0,ut,h.q.hL,y,y2,bzero,d3x2]
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (45) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,g0x0,lm,d4x0,d1x0,d3x1,d5x0,d0x0]
        ·linarith only[d3x3,g0x1,g0x0,h.q.ha,d5x0,d1x0,h.q.he.2,lm,d2x0,ut,h.q.hL,y,y2,h.q.hi,bzero,high.eq]
       ·exfalso;linarith only[d4x0,d1x0,h.q.he.2,d3x1]
      ·linarith only[d3x3,h.q.hv.1,g0x0,h.q.he.1,ie,lm,g0x1,high.eq,d2x0,ut,h.q.hL,y,y2,d3x1,bzero,d0x0]
      ·linarith only[d3x3,g0x1,high.eq,g0x0,lm,h.q.hv.1,ie,d3x1,h.q.he.1,d2x0,ut,h.q.hL,y,y2,bzero,d0x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[d2x2,g0x1,bone,ie,high.eq,d1x0,g0x0,d3x1,lm,high.w2,av,h.q.hL,y,y2,h.q.hi,d0x0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d2x0,d1x4]
     ·linarith only[d2x3,d1x0,g0x1,high.w2,high.eq,h.q.hv.2,g0x0,h.q.he.2,uv,d1x4,h.q.hL,y,y2,d1x1,bzero,d0x0]
     ·exfalso;linarith only[d2x2,high.w2,d1x0,h.q.he.2,h.q.hi,d1x1]
     ·exfalso;linarith only[d1x0,d2x1,ie,high.w2,d1x1]
     ·exfalso;linarith only[ie,d2x1,d1x0,high.w2,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,la,d0x0,h.q.ha,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[h.pay.pos,g0x1,h.so,h.q.hv.1,d3x0,high.eq,la,h.b0,h.q.he.1,g0x0,av,d1x0,d0x1,y,y2,bzero,d0x0]
      ·linarith only[g0x1,h.q.hi,d3x2,high.eq,h.so,h.pay.pos,d2x0,g0x0,h.b0,um,d1x0,d0x1,y,y2,h.q.he.2,bzero,d0x0]
     ·linarith only[av,g0x0,h.q.hi,h.pay.pos,uv,high.eq,high.w2,h.q.he.2,cm,d2x0,d1x0,d0x1,y,y2,bzero,d0x0]
    ·linarith only[d1x0,g0x1,h.q.hv.1,av,la,high.eq,high.w2,h.b0,bone,g0x0,un,h.pay.pos,d0x1,y,y2,h.q.he.1,d0x0]
   ·linarith only[d0x0,g0x0,h.pay.pos,lm,high.eq,ie,h.pay.floor,cm,high.w2,av,bone,h.q.hL,y,y2,h.q.he.2,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases splitGap53 h.modT (by decide) (0) with d0x0|d0x0
   ·linarith only[av,high.eq,h.q.hi,high.w2,g0x1,lm,h.b0,h.q.he.2,h.so,h.pay.pos,d0x0,h.q.hL,y,y2,uv,bzero,g0x0]
   ·linarith only[av,high.eq,la,d0x0,high.w2,g0x1,lm,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,g0x0]
