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
private theorem geFarG32Psi73psizx169a0n0sb {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G32Psi73psizx169a0n0sb:JRulesB72 .z .psi 32 ⟨202275698848728067244357285105842840912,202275698848728067244357285105842840912,-228686512142865547133891578635909981008,44525439286942101202320439913048874798,141165284715180068715699561228915547602,-185690724002122169918020001141964422400,-1280815456417484348818949325672026546,0,30787766844133961968997397681132479230,282818720392537298220985601009799613008,5253659547366532648123828971219404160,-16000991156885705432976136761473057392,-118011557018359837932445474496175180885,0,14024990503384114922629177835971507905,0,1631115037671684551276843983765293283⟩ 3196929776501664572529801937743082318 0:=by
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
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,h.q.hv.1,re,erz,h.q.hi,h.q.hc,ezr,h.pay.pos,d1x0,z0x1,z0x3,d0x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,h.q.hv.1,re,erz,h.q.hi,h.q.hc,ezr,h.pay.pos,d1x0,z0x1,z0x3,d0x4,bzero]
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
       ·linarith only[d4x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.q.he.1,erz,d1x0,h.q.hr,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.q.he.1,erz,d1x0,h.q.hr,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,h.q.hr,h.q.hv.1,d2x0,h.q.hc,ezr,erz,d1x0,un,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.limit,h.q.hr,ut,h.q.hc,h.q.hv.2,erz,d1x0,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[h.limit,d6x1,h.q.hv.2,re,h.q.hc,erz,h.q.hv.1,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.hv.1,h.q.hr,h.q.hc,erz,ezr,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[erz,h.q.hr,h.q.hv.1,d2x0,h.q.hc,ezr,d3x3,d1x0,un,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[erz,h.q.hv.1,d3x3,h.q.hr,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.1,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,d2x0,h.q.hc,ez,d3x2,ezr,d1x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
      ·linarith only[d3x3,re,ez,h.q.hv.1,h.q.hc,erz,d3x2,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.hv.1,d5x0,h.q.hc,d1x0,ezr,d2x0,un,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.he.1,h.q.hc,d1x0,h.q.hr,h.q.hv.1,ut,erz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d3x3,d5x0,d2x0,d4x0,h.q.hv.1,h.q.hc,ezr,d1x0,un,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,ezr,d5x1,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.he.1,hz.hw,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.hv.1,h.q.hr,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.q.hv.1,h.q.hv.2,h.q.hc,ezr,h.limit,erz,d1x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,d1x0,un,h.q.hc,h.q.hv.1,d2x0,ezr,h.q.hr,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.q.hv.2,h.q.hc,ezr,h.limit,erz,d1x0,un,h.q.hL,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.hv.1,d5x0,h.q.hc,un,ezr,d2x0,d1x0,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.he.1,h.q.hv.1,h.q.hc,d1x0,h.q.hr,erz,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d3x3,d4x1,h.q.hr,re,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,h.q.hr,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.hv.1,h.q.hr,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hv.1,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.hv.1,h.q.hr,h.q.hc,ezr,d2x0,d1x0,un,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hv.1,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[d2x0,h.limit,ez,ezr,d1x0,h.q.hc,d3x1,h.q.he.2,re,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·linarith only[d3x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d3x2,d1x0,un,h.q.hL,z0x1,d0x1,d4x0,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,h.q.hr,d1x0,ut,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[d4x0,un,erz,h.q.hc,ezr,h.limit,d4x1,d1x0,h.q.hr,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d3x2,d1x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hr,d1x0,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[d4x0,d1x0,h.limit,erz,h.q.hv.2,h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hL,z0x1,d0x1,ezr,bzero,z0x0]
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d6x0,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x0,erz,h.q.hr,ez,h.q.hc,h.q.he.1,h.q.hv.1,d1x0,ut,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d3x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[h.limit,d7x1,erz,ez,h.q.hc,h.q.he.1,h.q.hr,h.q.hv.1,d1x0,h.q.hL,z0x1,d0x1,ut,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,erz,h.q.hc,h.q.hv.1,h.q.hv.2,ezr,d1x0,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ut,h.limit,h.q.hv.1,d1x0,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.he.1,d3x3,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,erz,h.q.hc,d1x0,h.q.hv.2,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d1x0]
         ·exfalso;linarith only[d6x0,d3x1]
         ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,d5x0,d6x0,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
         ·linarith only[d3x3,d6x1,d5x0,ezr,h.q.hr,h.q.hc,h.q.he.1,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
         ·linarith only[d3x3,d6x0,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,d5x0,ezr,h.q.hv.1,h.q.hc,d3x3,h.q.he.1,d1x0,re,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
         ·linarith only[d6x0,d5x0,h.q.hi,h.q.he.1,d3x2,h.q.hc,d1x0,ezr,ut,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d5x0,d3x1]
        ·linarith only[ezr,h.q.hr,h.q.he.1,h.q.hi,un,h.q.hc,d4x0,d5x0,h.limit,d1x0,h.q.hL,z0x1,d0x1,bzero,z0x0]
        ·linarith only[ezr,d5x1,d4x0,h.q.he.1,h.q.hc,h.limit,h.q.hv.1,h.q.hi,d1x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
        ·linarith only[ezr,d5x0,h.q.he.1,d4x0,h.q.hc,av,h.q.hv.1,h.q.hi,d1x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
        ·linarith only[d5x0,d4x0,h.q.hv.1,h.q.he.1,h.q.hc,h.limit,ezr,h.q.hi,d1x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,ezr,d4x0,h.q.hc,h.limit,h.q.hv.1,h.q.hi,d1x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
      ·linarith only[d3x3,re,ez,h.q.hv.1,h.q.hc,erz,d3x2,d1x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,hz.hw,ut,h.q.he.1,h.q.hc,d4x0,h.q.hr,d1x0,erz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,erz,d1x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d5x0,d4x1,h.q.hr,d4x0,erz,h.q.hc,ezr,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
        ·linarith only[h.q.hv.2,d5x1,h.limit,h.q.hr,erz,h.q.hc,ezr,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.he.1,hz.hw,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.q.hv.1,h.q.hv.2,h.q.hc,ezr,h.limit,erz,d1x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,d1x0,ut,h.q.hc,h.q.he.1,erz,ezr,h.q.hr,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.q.hv.2,h.q.hc,ezr,h.limit,erz,d1x0,un,h.q.hL,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,hz.hw,ut,h.q.he.1,h.q.hc,d4x0,h.q.hr,d1x0,erz,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,erz,d1x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d3x3,d4x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hv.1,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hv.1,h.q.hc,ezr,h.q.hv.2,erz,d1x0,un,h.q.hL,z0x1,d0x1,hz.hw,bzero,z0x0]
    ·linarith only[d1x2,hz.hw,re,h.q.he.1,ez,h.q.hc,bone,ezr,d1x0,un,av,h.q.hL,z0x1,d0x1,z0x0]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d3x1,h.pay.pos,d1x0,ut,h.q.hL,z0x1,d0x2,d2x0,bzero,z0x0]
      ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d1x0,ut,d3x3,h.q.hL,z0x1,d0x2,h.limit,bzero,z0x0]
      ·linarith only[d2x0,h.q.hv.1,h.q.hc,ezr,erz,ez,d1x0,un,d3x3,h.q.hL,z0x1,d0x2,h.limit,bzero,z0x0]
      ·linarith only[re,ez,h.q.hv.1,h.q.hc,erz,d3x2,d1x0,ut,d3x3,h.q.hL,z0x1,d0x2,h.q.hr,bzero,z0x0]
      ·linarith only[h.limit,ez,h.q.hv.1,d2x0,h.q.hc,d1x0,h.q.hr,h.q.hv.2,ut,d3x3,h.q.hL,z0x1,d0x2,bzero,z0x0]
      ·linarith only[ez,h.limit,h.q.hv.2,h.q.hc,d2x0,h.q.hr,d1x0,h.q.hv.1,d3x3,h.q.hL,z0x1,d0x2,ut,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.limit,ez,ezr,d1x0,h.q.hc,d3x1,h.q.he.2,re,d2x0,h.q.hL,z0x1,d0x2,h.q.hi,bzero,z0x0]
      ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d1x0,ut,d3x3,h.q.hL,z0x1,d0x2,h.limit,bzero,z0x0]
      ·linarith only[h.q.he.2,h.q.hv.1,d2x0,h.q.hc,h.q.hi,d1x0,ezr,un,d3x3,h.q.hL,z0x1,d0x2,h.limit,bzero,z0x0]
      ·linarith only[re,ez,h.q.hv.1,h.q.hc,erz,d3x2,d1x0,ut,d3x3,h.q.hL,z0x1,d0x2,h.q.hr,bzero,z0x0]
      ·linarith only[d2x0,ez,h.q.hv.1,h.q.hc,ezr,erz,d1x0,re,d3x3,h.q.hL,z0x1,d0x2,h.limit,bzero,z0x0]
      ·linarith only[d2x0,ez,h.q.hv.1,h.q.hc,ezr,erz,d1x0,re,d3x3,h.q.hL,z0x1,d0x2,h.limit,bzero,z0x0]
    ·linarith only[hz.hw,re,h.q.he.1,ez,h.q.hc,bone,ezr,d1x0,un,av,d1x2,h.q.hL,z0x1,d0x2,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d1x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,z0x1,d0x1,bzero,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.q.hv.1,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x0,z0x0]
    ·linarith only[d1x0,h.q.hr,ez,az,hz.hw,h.q.hc,h.q.hv.1,h.q.hv.2,bone,h.q.hL,z0x1,d0x1,ezr,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,ez,ezr,h.q.hc,h.q.hv.1,h.q.hv.2,um,bone,h.q.hL,z0x1,d0x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.he.2,kwz,ez,h.q.hc,h.q.hi,uk,h.pay.pos,bone,h.q.hL,z0x1,d0x2,uv,bzero,z0x0]
   ·linarith only[h.q.he.2,kwz,ez,h.q.hc,h.q.hi,uk,h.pay.pos,bone,h.q.hL,z0x1,d0x2,uv,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,h.q.he.2,bzero,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases geFarG32Psi73psizx169a0n0sb more with d1x0|d1x0|d1x0
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,d2x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,hg]
     ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d2x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x1,bzero,hg]
    ·linarith only[z0x0,d1x0,h.q.hv.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,h.q.hi,h.q.hL,z0x1,d0x1,bzero,hg]
    ·linarith only[h.so,d1x0,h.q.hi,h.q.hc,h.b0,ie,z0x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.he.1,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.he.1,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,her,gr,h.b0,uv,cm,h.q.hi,bone,d0x1,z0x2,d0x2,um,bzero,z0x0]
   ·linarith only[hw,h.pay.floor,ie,her,gr,av,h.q.he.1,h.q.hi,uv,bone,h.q.hL,z0x2,d0x1,h.q.hc,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,her,gr,bone,h.q.he.1,uv,h.q.hi,h.q.hL,z0x2,d0x1,h.q.hc,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,her,gr,uv,h.q.he.1,h.q.hi,bone,h.q.hL,z0x1,d0x1,h.q.hc,bzero,z0x0]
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
   have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,bone,d0x0,wax1,d0x1,lmu,bzero,hg]
    ·have d2x0:=d1x0
     linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,d0x0,wax1,d0x1,lmu,h.q.he.1,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,bone,wax3,d0x0,hg,d0x3,d2x0,bzero,wax1]
    ·have d2x0:=d1x0
     linarith only[h.so,hk,h.q.hi,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax3,d0x0,hg,d0x3,h.q.he.1,d2x0,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,bone,hg,d1x0,d0x3,lmu,bzero,wax3]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     rcases step53 k (5) with d4x0|d4x0
     ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
      ·linarith only[hk,ie,h.so,wax0,h.q.hc,d4x0,lmu,h.pay.pos,d5x0,ut,hg,d1x0,d0x3,h.b0,h.q.hv.1,bzero,wax3]
      ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
       ·exfalso;linarith only[d5x0,d6x0]
       ·rcases step53 a (5) with d7x0|d7x0
        ·rcases splitGap53 h.q.hp (by decide) (7) with d8x0|d8x0
         ·linarith only[um,hk,h.q.he.2,lmu,wax0,h.q.hc,h.b0,h.q.hv.2,h.so,h.pay.pos,hg,d1x0,d0x3,bone,d8x0,bzero,wax3]
         ·linarith only[h.q.hv.1,hk,ie,d4x0,g0x0,h.b0,h.so,h.pay.pos,um,d8x0,cm,wax1,d0x3,bone,bzero,wax3]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d8x0|d8x0
         ·exfalso;linarith only[ay,d7x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (7) with d9x0|d9x0
          ·linarith only[hk,h.q.he.2,d9x0,wax0,h.q.hc,h.b0,h.q.hv.2,h.pay.pos,lmu,um,hg,d1x0,d0x3,h.so,bone,bzero,wax3]
          ·linarith only[d8x0,hk,h.q.hv.1,ie,h.b0,g0x0,ya,d9x0,d6x1,um,bone,cm,wax1,d0x3,d4x0,h.so,bzero,wax3]
     ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
      ·linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,hg,d1x0,d0x3,lmu,d5x0,bzero,wax3]
      ·linarith only[d5x2,hk,d5x1,bone,ie,wax0,g0x0,av,h.q.hi,d5x0,cm,d1x0,d0x3,d4x0,um,lmu,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.q.hr,cm,d0x2,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
     ·exfalso;linarith only[d4x0,wax0]
     ·exfalso;linarith only[d4x1,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
      ·linarith only[h.so,hk,h.q.hi,g0x0,h.b0,h.q.hs,ie,h.pay.pos,ur,d5x0,cm,d0x2,d4x0,rv,bzero,wax2]
      ·linarith only[h.q.hK,h.q.hs,h.q.he.1,d5x0,h.q.hi,g0x0,h.q.hv.1,h.pay.pos,bone,un,cm,d0x2,d4x0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,h.q.hv.1,cm,h.pay.pos,av,bone,y2,y,hL,lmu3,d2x0,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,h.q.hi,d2x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,bone,y,h.q.hr,lmu3,h.pay.pos,y2,av,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hi,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,bone,y2,lmu3,h.q.hr,y,h.pay.pos,av,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,h.q.hi,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,bone,y2,h.q.hr,y,h.pay.pos,d2x0,av,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hi,d0x0,h.q.ha,d1x0,h.so,h.b0,bone,ie,lmu3,h.q.he.1,lmu2,y,y2,d2x0,av,h.pay.pos,bzero,g0x0]
     ·linarith only[cm,hk,h.q.hi,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,ie,bone,y,h.q.hr,lmu2,h.pay.pos,y2,av,d2x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hi,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,ie,bone,y2,lmu,h.q.hr,y,h.pay.pos,av,d1x0,bzero,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,d3x1,h.pay.pos,uv,bone,y2,ur,y,lmu3,d2x0,ue,d1x0,bzero,g0x0]
      ·rcases nearDiv53 nuq3 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.so,d3x1,h.q.hi,d0x0,hk,h.b0,ie,h.pay.pos,uv,bone,y2,d4x0,y,lmu3,d2x0,h.q.he.1,d1x0,bzero,d3x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[h.so,d4x0,h.q.hi,d3x1,h.b0,h.q.he.1,ie,h.pay.pos,ur,d5x0,hk,y2,rv,y,d2x0,d1x0,bzero,d3x0]
        ·linarith only[h.q.hK,d4x0,h.q.he.1,d5x0,h.q.hi,d3x1,h.q.hv.1,h.pay.pos,bone,un,h.q.hs,y2,rv,y,d2x0,d1x0,d3x0]
      ·linarith only[h.so,hk,h.q.hi,d3x1,d0x0,h.b0,ie,h.pay.pos,uv,bone,y2,ur,y,lmu3,d2x0,ue,d1x0,bzero,cm]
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
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,high.eq,bone,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,av,hg,ie,h.pay.pos,wax1,wax2,d0x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
     ·rcases step53 r (28) with d3x0|d3x0
      ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,d3x0,h.b0,h.q.hv.2,hg,wax0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·linarith only[hg,h.pay.pos,d1x0,av,d3x0,h.q.hc,h.b0,wax0,d2x0,d4x0,high.eq,h.q.hv.1,h.q.hL,wax1,d0x1,bzero,la]
       ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,d2x0,h.b0,wax0,d4x2,hg,high.eq,h.q.he.2]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[d2x0,cm,h.q.he.1,h.q.hi,h.so,g0x0,h.b0,wax0,h.pay.pos,d1x0,h.q.hL,wax1,d0x1,d3x0,bzero,ie]
      ·rcases step53 r (30) with d4x0|d4x0
       ·exfalso;linarith only[hg,h.so,high.eq,d2x0,d3x2,ie,h.b0,d4x0,h.q.hv.1,wax0]
       ·linarith only[h.q.hi,d4x0,h.q.he.1,d1x0,cm,uv,g0x0,h.b0,wax0,h.so,h.pay.pos,h.q.hv.1,h.q.hL,wax1,d0x1,bzero]
    ·linarith only[d1x0,high.eq,bone,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.hv.1,h.q.hL,wax1,d0x1,av,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[av,high.eq,h.b0,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,hg,bone,un,wax1,wax3,d0x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases step53 r (22) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d3x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
      ·exfalso;linarith only[ie,high.eq,h.q.hv.1,d2x0,h.q.ha,h.so,h.b0,hg,d3x0,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
        ·linarith only[h.q.hi,high.eq,h.pay.pos,d3x0,cm,g0x0,h.b0,d4x0,d5x0,d2x0,h.so,d1x0,h.q.hL,wax2,d0x2,bzero,la]
        ·linarith only[cm,d5x0,h.pay.pos,h.q.hi,g0x0,h.b0,d4x0,h.q.he.1,d3x0,d1x0,h.q.hL,wax2,d0x2,h.so,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,d4x1,h.q.he.2,d4x3,hg,d5x0,wax0]
        ·linarith only[high.eq,h.pay.floor,d4x0,uv,cm,h.q.hi,g0x0,d5x0,ie,d1x0,h.q.hL,wax2,d0x2,d4x1,bzero,wax0]
      ·rcases step53 k (21) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,d5x0,d4x0,h.q.hv.1,h.so,h.b0,hg,d3x2,ie,wax0]
        ·linarith only[high.eq,d5x0,d4x0,h.q.hv.1,h.pay.pos,h.b0,h.q.hc,h.so,hg,d3x2,um,d1x0,h.q.hL,wax2,d0x2,bzero,wax0]
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·exfalso;linarith only[d3x1,d5x0]
        ·linarith only[d5x2,d3x0,bone,d4x0,high.eq,g0x0,h.q.hi,cm,uv,ie,h.q.hL,wax2,d0x2,wax0,av,ut]
    ·linarith only[d1x0,h.so,h.q.hi,bone,h.q.he.1,high.eq,h.q.hc,h.b0,h.pay.pos,hg,h.q.hv.1,un,h.q.hL,wax2,d0x2,av,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,high.w2,d1x0,h.q.hv.1,lm,g0x0,ie,bone,h.q.he.1,cm,av,wax1,wax2,d0x2,high.eq,wax0]
    ·linarith only[d1x3,h.q.he.1,h.q.hv.1,d1x1,h.q.ha,high.eq,g0x0,cm,d1x0,ut,wax1,wax2,d0x2,high.w2,bzero,wax0]
    ·linarith only[d1x3,lm,cm,high.w5,g0x0,ie,high.w2,h.q.hi,d1x0,ut,wax1,wax2,d0x2,high.eq,bzero,wax0]
    ·linarith only[d1x3,h.q.hv.1,d1x1,high.eq,ie,g0x0,lm,cm,h.q.he.1,d1x0,ut,wax1,wax2,d0x2,bzero,wax0]
    ·linarith only[d1x3,h.q.hv.1,cm,h.q.he.1,high.eq,g0x0,ie,d1x1,lm,d1x0,ut,wax1,wax2,d0x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,h.q.hi,h.q.he.1,d1x0,ie,g0x0,lm,cm,h.q.ha,bone,av,h.q.hL,y7,d0x1,high.eq,wax0]
     ·linarith only[d1x3,h.q.he.1,h.q.hv.1,high.eq,h.q.ha,d1x1,g0x0,cm,d1x0,ut,h.q.hL,y7,d0x1,high.w2,bzero,wax0]
     ·linarith only[d1x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,lm,d1x0,ut,h.q.hL,y7,d0x1,high.eq,bzero,wax0]
     ·linarith only[d1x3,h.q.hv.1,cm,high.eq,ie,d1x1,g0x0,h.q.he.1,lm,d1x0,ut,h.q.hL,y7,d0x1,bzero,wax0]
     ·linarith only[d1x3,cm,h.q.he.1,d1x1,high.eq,g0x0,h.q.hv.1,lm,d1x0,ut,h.q.hL,y7,d0x1,ie,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[ge8,h.pay.floor,ie,lm,h.q.hv.1,high.eq,g0x0,h.q.he.1,cm,high.w2,av,bone,h.q.hL,wax1,d0x1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,bzero,g0x0]
