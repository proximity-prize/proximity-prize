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
private theorem geFarG128Jet73psizx149a0n0L {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G128Jet73psizx149a0n0L:JRules72 .z .psi 128 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x3,d0x3]
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x3,d0x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[hz.hw,h.q.he.1,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,h.pay.floor,ezr,h.q.hL,z0x1,d0x1,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.1,d1x0,h.q.hL,z0x1,d0x1,ezr,z0x0]
     ·linarith only[d1x0,h.limit,ez,ezr,un,h.q.hc,h.bi,d2x1,h.pay.pole.1,re,h.q.hL,z0x1,d0x1,h.q.hi,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,hz.hw,h.q.hi,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,z0x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[h.limit,d2x0,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.q.hi,d4x0,erz,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,z0x0]
       ·linarith only[h.limit,d4x1,h.q.hr,erz,h.q.hi,h.q.hc,h.bi,d2x0,re,ezr,ut,h.q.hL,z0x1,d0x1,z0x0]
       ·linarith only[d2x3,d4x0,h.q.ha,h.q.hi,h.q.hc,h.bi,ezr,erz,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,h.q.hr,z0x0]
       ·linarith only[d4x0,erz,d2x0,re,h.q.hi,h.q.hc,h.bi,h.limit,ezr,ut,h.q.hL,z0x1,d0x1,h.q.hr,z0x0]
       ·linarith only[d4x0,erz,h.q.hi,h.limit,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,ezr,ut,h.q.hL,z0x1,d0x1,h.q.hr,z0x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[d3x0,erz,d2x0,h.q.hv.1,h.q.hi,h.q.hc,h.bi,h.q.hr,d4x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,z0x0]
       ·linarith only[d3x0,d4x1,h.q.hi,h.q.hv.1,h.q.hr,h.q.hc,h.bi,h.pay.pole.1,ezr,ut,h.q.hL,z0x1,d0x1,erz,z0x0]
       ·linarith only[d2x3,d4x0,h.q.hi,h.q.hr,h.q.hc,h.bi,ezr,h.q.ha,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,erz,z0x0]
       ·linarith only[d4x0,h.q.hi,h.pay.pole.1,h.q.hv.1,h.q.hc,h.bi,d3x0,h.q.he.1,ezr,h.q.hr,h.q.hL,z0x1,d0x1,erz,z0x0]
       ·linarith only[d4x0,d3x0,h.q.hi,h.q.hv.1,h.q.hr,h.q.hc,h.bi,re,d2x0,ut,h.q.hL,z0x1,d0x1,erz,z0x0]
     ·linarith only[d2x3,d2x0,h.q.hi,re,d2x2,h.q.hc,h.bi,erz,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,z0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d3x0,d2x1]
      ·linarith only[h.limit,h.q.hi,h.q.hr,d2x0,h.q.hc,h.bi,d3x0,erz,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,h.q.he.1,z0x0]
      ·linarith only[h.limit,d3x1,erz,h.q.hi,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,z0x0]
      ·linarith only[d2x3,d3x0,h.q.hv.1,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.q.hi,d2x0,ut,h.q.hL,z0x1,d0x1,z0x0]
      ·linarith only[d3x0,re,h.q.hi,h.q.hr,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,ezr,z0x0]
      ·linarith only[d3x0,re,h.q.hi,h.q.hr,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,z0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d3x0,d2x1]
      ·linarith only[h.limit,h.q.hi,h.q.hr,d2x0,h.q.hc,h.bi,d3x0,erz,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,h.q.he.1,z0x0]
      ·linarith only[h.limit,d3x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.q.hi,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,d0x1,z0x0]
      ·linarith only[d2x3,d3x0,h.q.hv.1,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.q.hi,d2x0,ut,h.q.hL,z0x1,d0x1,z0x0]
      ·linarith only[d3x0,h.q.hi,ezr,re,h.q.hr,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,z0x0]
      ·linarith only[d3x0,h.q.hi,re,h.q.hr,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,z0x0]
   ·linarith only[hz.hw,ez,ezr,h.q.hc,h.bi,erz,h.q.hv.1,um,ut,rb,h.q.hL,z0x1,d0x2,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d0x1,hz.hw,h.q.hr,ur,ezr,h.q.hc,h.bi,erz,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x1,hz.hw,ur,av,h.q.hc,h.bi,d2x1,erz,ezr,h.q.hr,h.q.hL,z0x1,d3x1,h.q.hv.1,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d0x0,h.limit,ez,ezr,un,h.q.hc,h.bi,d1x1,h.pay.pole.1,re,h.q.hL,z0x1,d2x1,h.q.hi,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,hz.hw,h.q.hi,d1x0,ut,h.q.hL,z0x1,d2x1,h.limit,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,un,h.pay.pole.1,re,h.q.hL,z0x1,d2x1,h.limit,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,d1x0,h.q.hi,re,d1x2,h.q.hc,h.bi,erz,h.q.hv.1,ut,h.q.hL,z0x1,d2x1,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,un,h.pay.pole.1,re,h.q.hL,z0x1,d2x1,h.limit,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,erz,ez,h.q.hi,h.q.hc,h.bi,ezr,un,h.pay.pole.1,re,h.q.hL,z0x1,d2x1,h.limit,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d0x1,hz.hw,h.q.hr,ur,ezr,h.q.hc,h.bi,erz,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x1,hz.hw,ezr,ur,h.q.hv.1,h.q.hc,h.bi,d2x1,erz,h.q.hr,av,h.q.hL,z0x1,d3x1,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d0x0,h.limit,ez,ezr,un,h.q.hc,h.bi,d1x1,h.pay.pole.1,re,h.q.hL,z0x1,d2x1,h.q.hi,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,hz.hw,h.q.hi,d1x0,ut,h.q.hL,z0x1,d2x1,h.limit,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,un,h.pay.pole.1,re,h.q.hL,z0x1,d2x1,h.limit,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,d1x0,h.q.hi,re,d1x2,h.q.hc,h.bi,erz,h.q.hv.1,ut,h.q.hL,z0x1,d2x1,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,un,h.pay.pole.1,re,h.q.hL,z0x1,d2x1,h.limit,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,erz,ez,h.q.hi,h.q.hc,h.bi,ezr,un,h.pay.pole.1,re,h.q.hL,z0x1,d2x1,h.limit,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hi,kz,h.pay.pos,uk,ut,h.q.hL,z0x1,d0x2,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,kz,h.pay.pos,uk,ut,h.q.he.2,h.q.hL,z0x1,d0x2,z0x0]
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hi,kz,h.pay.pos,uk,ut,h.q.hL,z0x1,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases geFarG128Jet73psizx149a0n0L more with d1x0|d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d0x0,h.pay.pos,uv,ut,h.q.hL,z0x1,d2x1,hg]
     ·linarith only[h.so,z0x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d0x0,h.pay.pos,uv,ut,h.q.hL,z0x1,d2x2,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,h.so,d0x0,h.q.hi,av,h.q.hc,h.b0,ie,h.q.hv.2,h.pay.pos,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,hg]
     ·linarith only[h.so,z0x0,ie,d0x0,h.q.hi,h.q.hv.2,h.q.hc,h.b0,h.pay.pos,uv,ut,h.q.hL,z0x1,d2x2,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d0x0,h.pay.pos,uv,ut,h.q.hL,z0x1,d2x1,hg]
     ·linarith only[h.so,z0x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,ut,h.q.hL,z0x1,d2x2,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,h.q.he.1,h.so,h.q.hv.1,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.pay.pole.1,un,h.q.hL,z0x1,d1x1,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,z0x1,d1x2,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,ut,h.q.hL,z0x1,d1x2,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,z0x1,d1x2,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,ut,d1x1,z0x2,d1x2,d1x0]
    ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,ut,h.q.hL,z0x2,d1x1,z0x1]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·linarith only[h.pay.pos,h.so,d0x0,av,h.q.hv.1,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,h.pay.pole.1,un,d1x1,z0x2,d1x2,d1x0]
    ·linarith only[h.pay.floor,h.q.he.2,av,ie,h.q.hi,h.q.hc,h.bi,her,cm,hw,ut,h.q.hL,z0x2,d1x1,uv,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,h.bi,d0x0,hg,h.q.hv.2,uv,ut,h.q.hL,z0x2,d1x1,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[h.pay.floor,hw,av,ie,her,h.q.hc,h.bi,h.q.he.2,cm,h.q.hi,uv,ut,h.q.hL,z0x2,d1x1,z0x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,h.bi,d0x0,hg,h.q.hv.2,uv,ut,h.q.hL,z0x1,d1x1,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[z0x0,h.pay.floor,ie,uv,h.q.he.2,her,h.q.hc,h.bi,av,cm,hw,h.q.hi,ut,h.q.hL,z0x1,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,wax0,wax1,d3x1,lmu,hg]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,wax0,wax1,d4x1,lmu,hg]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      linarith only[h.so,d1x0,h.q.hv.2,h.q.hi,hk,h.q.hc,h.b0,h.pay.pos,uv,ut,ie,wax1,d4x1,wax0,d3x0,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,wax3,wax0,hg,d3x3,d2x0,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,wax3,wax0,hg,d4x3,d3x0,wax1]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,wax3,wax0,hg,d4x3,d1x0,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,hg,d0x0,d3x3,lmu,wax3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
      ·linarith only[h.so,hk,h.q.he.2,lmu,wax0,h.q.hc,h.b0,d5x0,h.pay.pos,ut,hg,d0x0,d4x3,h.q.hv.2,um,wax3]
      ·rcases step53 k (21) with d6x0|d6x0
       ·linarith only[hk,d5x0,h.so,h.q.hc,h.b0,d6x0,h.pay.pos,um,ut,cm,ie,wax1,d4x3,h.q.hv.1,wax3]
       ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
        ·rcases h.fix with d8x0|⟨d8x0,d8x1,d8x2⟩
         ·linarith only[d6x0,hk,h.q.he.1,d7x0,wax0,h.q.hc,h.bi,h.q.hi,h.pay.pos,d8x0,ut,hg,d0x0,d4x3,lmu,wax3]
         ·linarith only[d8x2,hk,d7x0,lmu,ie,wax0,h.q.hc,h.bi,av,h.q.hi,h.pay.pos,hg,d0x0,d4x3,d6x0,um,wax3]
        ·have vr:=hv d7x0
         linarith only[h.so,hk,uv,h.q.hc,h.b0,h.q.hi,ie,h.pay.pos,d7x0,ut,cm,wax1,d4x3,d5x0,wax3]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      linarith only[h.so,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,hg,hk,d4x3,d1x0,d3x0,wax3]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     linarith only[hk,re,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.q.hr,cm,d3x2,lmu,wax2]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
     ·exfalso;linarith only[d4x0,wax0]
     ·exfalso;linarith only[d4x1,wax0]
     ·linarith only[hk,h.q.hs,h.q.he.1,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,ur,ut,cm,d3x2,d4x0,rv,wax2]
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
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,ut,y2,y,hL,lmu3,d2x0,d1x0,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.he.1,d0x0,h.so,h.b0,h.q.hi,h.q.hv.1,h.pay.pole.1,h.q.ha,y,h.pay.pos,lmu3,lmu,y2,av,d1x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,re,d0x0,h.so,h.b0,h.q.hi,ut,h.pay.pole.1,ie,y2,h.pay.pos,lmu3,h.q.hr,y,av,d2x0,g0x0]
     ·linarith only[cm,hk,d1x0,re,d0x0,h.so,h.b0,h.q.hi,ut,h.pay.pole.1,ie,y2,h.pay.pos,h.q.hr,y,d2x0,av,lmu3,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.he.1,d2x0,h.so,h.b0,h.q.hi,h.q.hv.1,h.pay.pole.1,h.q.ha,h.pay.pos,lmu2,y,y2,d3x0,av,lmu3,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.he.1,d2x0,h.so,h.b0,h.q.hi,h.q.hv.1,h.pay.pole.1,h.q.ha,y,h.pay.pos,lmu2,lmu3,y2,av,d3x0,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.he.2,d3x0,h.so,h.b0,h.q.hi,ut,h.pay.pole.1,ie,y2,h.pay.pos,lmu,d1x0,y,av,d2x0,g0x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,ut,y2,d1x0,y,lmu3,d3x0,d2x0,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[d1x0,h.q.he.1,lmu2,h.q.ha,d2x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,ut,h.so,y,y2,d3x0,hk,g0x0]
      ·linarith only[cm,d1x0,d3x0,h.q.he.1,d2x0,h.so,h.b0,h.q.hi,lmu2,h.pay.pole.1,h.q.ha,h.q.hv.1,h.pay.pos,y,y2,av,hk,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,h.q.hr,d2x0,re,d3x0,h.so,h.b0,h.q.hi,lmu,h.pay.pole.1,ut,ie,h.pay.pos,y,y2,av,hk,g0x0]
      ·linarith only[h.so,d1x0,h.q.hi,h.q.hv.1,hk,h.q.he.1,cm,h.pay.pos,ur,ut,h.q.hs,y2,rv,y,d3x0,d2x0,g0x0]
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
  ·have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,ut,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
    ·rcases step53 k (69) with d2x0|d2x0
     ·exfalso;linarith only[d2x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
     ·rcases step53 i (0) with d3x0|d3x0
      ·exfalso;linarith only[d3x0,high.eq,la,h.q.hv.1,h.q.ha,h.b0,h.q.he.2,hg,d1x0,wax0]
      ·linarith only[ie,high.eq,la,h.q.ha,d3x0,h.q.hc,d2x0,h.q.hv.2,hg,h.pay.pos,av,ut,h.q.hL,wax1,d0x1,wax0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.he.1,d1x0,h.b0,d2x0,h.q.hc,d3x0,h.q.hi,h.pay.pos,cm,h.so,h.q.hL,wax1,d0x1,ie,wax0]
      ·linarith only[d1x0,high.eq,h.q.hi,d3x0,g0x0,h.bi,wax0,h.pay.pos,ie,h.q.he.1,ut,h.q.hL,wax1,d0x1,d2x0,cm]
      ·linarith only[wax0,d3x1,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,h.q.hi,ut,h.q.hL,wax1,d0x1,h.q.he.1,d2x0]
      ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d3x2,hg,h.q.hv.1,wax0]
     ·linarith only[hg,h.so,high.eq,d2x2,uv,h.q.hc,h.b0,wax0,h.q.he.1,h.q.hi,d2x1,h.q.hv.1,h.q.hL,wax1,d0x1,h.pay.pos]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,hg,av,h.pay.pole.1,un,wax1,wax3,d0x3,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases step53 r (89) with d1x0|d1x0
    ·linarith only[h.q.hv.1,h.so,d1x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,ut,h.q.hL,wax2,d0x2,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (83) with d4x0|d4x0
       ·linarith only[ie,h.pay.pos,h.q.hv.1,d4x0,h.q.hc,h.b0,cm,d1x0,h.so,d3x0,ut,h.q.hL,wax2,d0x2,wax0]
       ·linarith only[h.q.he.1,high.eq,h.q.hi,d1x0,d4x0,h.q.hc,h.bi,d2x0,cm,h.pay.pos,av,ut,h.q.hL,wax2,d0x2,wax0]
      ·linarith only[h.q.hi,high.eq,h.so,d3x2,h.b0,h.q.hc,d2x0,hg,h.pay.pos,d3x1,um,h.q.hL,wax2,d0x2,h.q.he.1,wax0]
     ·linarith only[ie,high.eq,h.q.hi,h.so,d2x1,h.pay.pos,h.q.hc,d2x0,h.b0,hg,uv,ut,h.q.hL,wax2,d0x2,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      linarith only[d0x1,cm,high.eq,ie,h.q.hi,g0x0,h.bi,lm,d1x1,high.w2,h.q.he.1,av,wax1,wax2,d2x2,wax0]
    ·rcases jlz with d1x0|⟨d1x0,d1x1⟩|d1x0
     ·exfalso;linarith only[d1x0,wax1]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      linarith only[d0x3,h.q.he.1,h.q.hi,h.q.hv.1,lm,high.eq,h.q.hc,h.bi,cm,d1x0,av,ut,wax2,d2x2,high.w2,wax0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      linarith only[d1x0,h.q.he.1,h.q.hi,h.q.hv.1,lm,high.eq,h.q.hc,h.bi,cm,av,ut,d0x3,wax2,d2x2,high.w2,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[d3x0,wax1]
      ·linarith only[d0x3,cm,h.q.ha,lm,h.q.hc,h.bi,h.q.hi,d3x0,d1x0,d0x0,ut,d0x1,wax2,d2x2,high.eq,wax0]
      ·linarith only[d3x0,cm,h.q.ha,lm,h.q.hc,h.bi,h.q.hi,d0x1,d1x0,d0x0,ut,d0x3,wax2,d2x2,high.eq,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.bi,h.q.he.1,d0x0,ut,wax1,wax2,d1x2,ie,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[d0x3,h.q.he.1,h.q.hv.1,d0x1,high.eq,g0x0,h.bi,cm,lm,d0x0,ut,wax1,wax2,d1x2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x1,cm,high.eq,ie,h.q.hi,g0x0,h.bi,lm,d1x1,high.w2,h.q.he.1,av,h.q.hL,y7,d2x1,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·rcases step53 p (1013) with d3x0|d3x0
       ·exfalso;linarith only[d0x3,high.eq,h.q.hv.2,d0x1,d3x0,h.q.hv.1,g0x0,h.q.he.2,d2x0,wax0]
       ·linarith only[av,d0x2,d2x0,h.q.ha,high.eq,h.q.hc,h.bi,hg,h.q.hv.2,wax0,h.pay.pole.1,h.q.hv.1,h.q.hL,y7,d1x1,d3x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[d0x3,d0x1,d3x0,cm,h.q.he.1,g0x0,h.bi,h.q.hi,high.eq,d0x0,ut,h.q.hL,y7,d1x1,d2x0,wax0]
       ·linarith only[d0x3,ie,high.w2,cm,d3x0,h.q.hc,h.bi,h.q.hi,high.eq,uv,ut,h.q.hL,y7,d1x1,d3x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
       ·exfalso;linarith only[hg,lm,d1x0,h.q.he.2,d0x1,h.q.ha,d3x0]
       ·linarith only[d0x3,high.eq,d3x0,cm,g0x0,h.bi,h.q.hi,d0x1,d1x0,d0x0,ut,h.q.hL,y7,d2x1,lm,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,h.bi,d0x1,cm,d0x0,ut,h.q.hL,y7,d1x1,ie,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,y7,d1x1,ie,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x1,cm,h.q.he.1,ie,high.eq,g0x0,h.bi,h.q.hi,d1x1,high.w2,lm,av,h.q.hL,wax1,d2x1,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,high.eq,high.w2,h.q.hv.1,lm,h.q.he.1,h.q.hc,h.bi,cm,h.q.hi,av,ut,h.q.hL,wax1,d1x1,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x3,h.q.hi,cm,h.q.ha,h.q.hc,h.bi,lm,d0x1,d1x0,d0x0,ut,h.q.hL,wax1,d2x1,high.eq,ge8]
      ·exfalso;linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.bi,h.q.hv.1,cm,d0x0,ut,h.q.hL,wax1,d1x1,ie,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,wax1,d1x1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,y,y2,g0x0]
