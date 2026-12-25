import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem earlyPsiLow65:MixRules62 .psi 16 ⟨100000060,100000060,-169228776,59462821,80395881,40,-40537239,4,8048310,39858542,0,19929361,-42348756,10,5623526,626753,1997166⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,yn,ezr,erz,kz,z0x1,z0x2,z0x3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.q.hs,h.b0,h.so,h.pay.pole.1,h.limit,av,yn,ezr,erz,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,yn,ezr,erz,kz,z0x1,z0x2,z0x3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.b0,h.so,h.pay.pole.1,ut,yn,erz,kz,z0x1,z0x2,z0x3,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,yn,ezr,erz,kz,z0x1,z0x2,z0x3]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,cm,kz,z0x1,z0x3,d0x0,d0x1]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,cm,kz,z0x1,z0x2,z0x3,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,h.limit,ut,av,yn,cm,kz,z0x3,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,yn,ezr,erz,kz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.pay.pole.1,h.limit,av,yn,ezr,erz,kz,z0x0,z0x1,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,h.limit,ut,ay,erz,az,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.pay.pole.1,h.limit,ut,ay,erz,az,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,h.limit,av,yn,ezr,erz,kz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.pay.pole.1,h.limit,av,yn,ezr,erz,kz,z0x0,z0x1,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,ezr,erz,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,yn,ezr,erz,kz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.q.hs,h.pay.pole.1,yn,ezr,erz,kz,z0x0,z0x1,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,ezr,erz,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,cm,kz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,cm,kz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,kwz,z0x0,z0x1,d0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,kwz,z0x0,z0x1,d0x1,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.q.hs,h.pay.pole.1,ut,yn,kz,kwz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.q.hs,h.cz,h.pay.pole.1,ut,yn,kz,kwz,z0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.q.hK,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,hg,uv,yn,her,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,hg,av,yn,z0x0,z0x1,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,ur,yn,gr,her,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,gr,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,gr,z0x0,z0x1,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,ur,yn,gr,her,z0x1,d0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,hg,av,yn,her,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,hg,av,yn,gr,z0x0,z0x1,d0x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,ur,yn,gr,her,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,gr,z0x0,z0x1,d0x0,d1x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,ur,yn,gr,z0x0,z0x1,d0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,ur,yn,gr,z0x1,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,ur,yn,gr,z0x0,z0x1,d0x0,d1x1]
     ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,ur,yn,gr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,ur,yn,gr,z0x0,z0x1,d0x0,d1x1]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,ur,yn,gr,z0x1,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,ur,yn,gr,z0x0,z0x1,d1x0,d1x1]
     ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,gr,z0x0,z0x1,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,ur,yn,gr,z0x0,z0x1,d1x0,d1x1]
    ·rcases hf with d2x0|d2x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hr,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,ef,z0x1,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,ef,z0x0,z0x1,d1x0,d1x1,d2x0]
      ·linarith only[h.q.hX,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,cm,ef,z0x0,z0x1,d1x1,d2x0,d3x1]
      ·linarith only[h.q.hL,h.q.hX,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,ef,z0x0,z0x1,d1x0,d1x1,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,cm,z0x1,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,gr,z0x0,z0x1,d1x0,d1x1,d2x0]
      ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,cm,z0x0,z0x1,d1x1,d2x0,d3x1]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,gr,z0x0,z0x1,d1x0,d1x1,d2x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,gr,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,ur,yn,gr,her,z0x0,z0x2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,ur,yn,gr,her,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,ur,yn,gr,her,z0x2,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,cm,gr,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,gr,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,gr,z0x0,z0x2,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,ur,yn,ef,gr,her,z0x2]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,cm,gr,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,cm,gr,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,av,yn,cm,gr,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,hg,ut,ur,yn,ef,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,av,yn,rv,lmu2,xmu2,wax0,wax1,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,av,yn,rv,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,av,yn,rv,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,xmu2,wax0,wax1,d0x0,d1x0,d2x0,d2x1]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,av,yn,rv,lmu2,xmu2,wax1,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,av,yn,rv,xmu2,wax0,wax1,d0x0,d1x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,av,yn,rv,lmu2,wax0,wax1,d0x0,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,rv,lmu2,xmu2,wax0,wax1,d0x0,d1x0,d2x0]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,av,yn,rv,lmu,xmu,wax0,wax1,d1x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,av,yn,rv,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,av,yn,rv,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,xmu2,wax0,wax1,d0x0,d1x0,d2x0,d2x1]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,ut,yn,rv,lmu2,xmu2,wax0,wax1,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,ut,yn,rv,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,ut,yn,rv,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,yn,cm,rv,wax0,wax1,d1x0,d2x0,d2x1]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,rv,lmu2,xmu2,wax1,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,rv,lmu2,xmu2,wax0,wax1,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,rv,lmu2,wax0,wax1,wax3,d0x0,d1x0,d2x2]
      ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,lmu2,xmu2,wax0,wax3,d0x0,d1x0,d2x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,rv,xmu2,lmu,xmu,wax1,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,rv,lmu2,xmu2,wax1,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,av,yn,rv,lmu2,wax1,wax3,d0x0,d2x2]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,lmu2,wax0,wax3,d0x0,d1x0,d2x0,d2x1]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,rv,lmu2,lmu,xmu,wax1,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,rv,lmu,xmu,wax0,wax1,wax3,d1x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,rv,lmu,xmu,wax0,wax1,wax3,d1x0]
      ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,lmu,wax0,wax3,d1x0,d2x0,d2x1]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,yn,rv,lmu2,xmu2,wax1,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,ut,yn,rv,xmu2,wax0,wax1,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,ut,yn,rv,wax0,wax1,wax3,d1x0,d2x2]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,yn,cm,rv,lmu2,xmu2,wax0,wax3,d0x0,d1x0,d2x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,lmu2,xmu2,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,lmu2,xmu2,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,lmu2,xmu2,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,lmu2,xmu2,wax0,wax3,d0x0,d1x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu2,xmu2,lmu,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu2,xmu2,lmu,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,xmu2,lmu,wax0,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu2,xmu2,lmu,wax0,wax3,d0x0,d1x0]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu2,xmu2,xmu,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu2,xmu2,xmu,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu2,lmu,xmu,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu2,xmu2,xmu,wax0,wax3,d0x0,d1x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,yn,cm,rv,lmu2,xmu2,wax0,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,yn,cm,rv,lmu2,xmu2,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hg,ut,yn,rv,lmu2,xmu2,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,yn,cm,rv,lmu2,wax0,wax3,d0x0,d1x0,d2x0,d2x1]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,lmu2,xmu2,g0x0,wax2,d0x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,lmu2,xmu2,wax2,d0x0,d2x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,lmu2,xmu2,wax2,d0x0,d2x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,av,yn,cm,rv,lmu2,xmu2,g0x0,wax2,d0x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu,xmu,g0x0,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu,xmu,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,xmu2,lmu,xmu,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu2,xmu2,lmu,g0x0,wax2,d0x0,d1x0]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hL,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,yn,cm,rv,lmu2,xmu2,wax2,d0x0,d2x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu2,lmu,xmu,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu2,lmu,xmu,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,av,yn,cm,rv,lmu2,xmu2,lmu,g0x0,wax2,d0x0,d1x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hL,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,yn,cm,rv,lmu2,xmu2,wax2,d0x0,d2x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,yn,cm,rv,lmu2,xmu2,wax0,wax2,d0x0,d2x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,yn,cm,rv,lmu2,xmu2,wax0,wax2,d0x0,d2x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,ut,yn,cm,rv,xmu2,g0x0,wax0,wax1,wax2,d0x0]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hL,hg,hX,av,yn,rv,g0x0,y,d1x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hL,ut,av,yn,rv,lmu2,xmu2,g0x0,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hL,hg,hX,av,yn,rv,g0x0,y,d1x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ie,hs,hL,ut,yn,rv,lmu2,xmu2,g0x0,y,d0x0,d1x0]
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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.src,high.eq,high.w2,av,yn,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.src,high.eq,ut,yn,wax0,wax1,wax2]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,wax2,d0x0,d0x2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.src,high.eq,ut,av,yn,wax0,wax1,wax2]
    ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,wax2,d0x0,d0x2]
    ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,d0x0,d0x1,d0x2]
    ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,d0x0,d0x1]
    ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,d0x0,d0x1]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (6) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.src,high.eq,ut,yn,wax0,wax1,d2x0]
      ·rcases step53 k (8) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.src,high.eq,ut,yn,wax0,wax1,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.src,high.eq,av,yn,la,wax0,wax1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,high.hi,high.src,high.eq,ut,av,yn,wax0,wax1,d1x1,d1x2]
    ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,d0x0,d0x1,d0x2]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,d0x0,d0x1]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,wax1,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,wax1,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,wax3,d0x0,d0x1]
    ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.src,high.eq,ut,yn,lm,wax0,wax1,wax2,wax3]
    ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,wax3,d0x0,d0x1]
    ·linarith only[h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,wax1,wax2,wax3,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,wax0,wax1,wax2,d0x0,d0x1]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 r (10) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.src,high.eq,ut,yn,wax0,wax1,wax2,d2x0]
      ·rcases step53 w (21) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.eq,ut,yn,la,wax0,wax1,wax2,d2x0,d4x0,d5x0]
         ·linarith only[h.q.hL,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pole.1,high.src,high.eq,av,yn,cm,la,wax0,wax1,wax2,d2x0,d3x0,d5x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.src,ut,yn,cm,g0x0,wax0,wax1,wax2,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,yn,wax0,wax1,wax2,d4x0,d5x1,d5x3]
       ·rcases step53 k (9) with d4x0|d4x0
        ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,high.src,ut,yn,cm,g0x0,wax0,wax1,wax2,d3x0,d4x0]
        ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
         ·linarith only[h.q.hL,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,av,yn,cm,g0x0,wax0,wax1,wax2,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,high.src,ut,yn,cm,g0x0,wax0,wax1,wax2,d3x0,d5x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,high.hi,high.src,high.eq,ut,ay,lm,wax0,wax1,wax2,d1x1,d1x2]
    ·linarith only[h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.w2,ut,av,yn,cm,lm,g0x0,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.w2,ut,av,yn,cm,lm,g0x0,wax0,wax1,wax2,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0,d0x2]
    ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,wax1,wax2,d0x0,d0x2]
    ·linarith only[h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.w2,ut,av,yn,cm,lm,g0x0,wax0,wax1,wax2,d0x0,d0x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hX,h.q.hi,h.cz,high.src,high.eq,high.w2,high.w5,av,ay,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x0]
      ·rcases step53 k (13) with d3x0|d3x0
       ·rcases step53 r (10) with d4x0|d4x0
        ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lm,g0x0,wax0,wax1,wax2,d2x1,d4x0]
        ·linarith only[h.q.hX,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,ut,yn,cm,lm,g0x0,wax0,wax1,wax2,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,ay,cm,g0x0,wax0,wax1,wax2,d2x1,d3x0]
      ·rcases step53 k (13) with d3x0|d3x0
       ·linarith only[h.q.hX,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lm,g0x0,wax0,wax1,wax2,d2x1,d3x0]
       ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,yn,cm,lm,la,g0x0,wax0,wax1,wax2,d2x1,d3x0]
      ·linarith only[h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,ay,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x1]
      ·linarith only[h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,ay,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,ut,ay,cm,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.w2,ut,av,yn,cm,lm,g0x0,wax0,wax1,wax2,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·linarith only[h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,y7,d0x0,d0x1,d0x2]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,y7,d0x0,d0x1]
     ·linarith only[h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,y7,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,y7,d0x0]
     ·linarith only[h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax0,y7,d0x0,d0x1,d0x2]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.w2,ut,av,yn,cm,lm,g0x0,wax0,y7,d0x0,d0x1]
     ·linarith only[h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.w2,ut,av,yn,cm,lm,g0x0,wax0,y7,d0x0,d0x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
       ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,high.src,high.eq,high.w2,high.w5,av,ay,cm,lm,g0x0,wax0,y7,d2x0]
       ·rcases step53 k (17) with d3x0|d3x0
        ·rcases step53 r (10) with d4x0|d4x0
         ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lm,g0x0,wax0,y7,d2x1,d4x0]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,ut,yn,cm,g0x0,wax0,y7,d2x1,d3x0,d4x0]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lm,g0x0,wax0,y7,d3x0]
       ·rcases step53 k (17) with d3x0|d3x0
        ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lm,la,g0x0,wax0,y7,d2x1]
        ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lm,la,g0x0,wax0,y7,d2x1]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,ay,cm,lm,g0x0,wax0,y7,d2x1]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,ay,cm,lm,g0x0,wax0,y7,d2x1]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,g0x0,wax0,y7,d1x0,d1x1]
    ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·linarith only[h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax1,ge8,d0x0,d0x1,d0x2]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax1,ge8,d0x0]
     ·linarith only[h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,av,yn,cm,g0x0,wax1,ge8,d0x0,d0x1,d0x2]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.w2,ut,av,yn,cm,lm,g0x0,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,high.src,high.w2,ut,av,yn,cm,lm,g0x0,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.cz,h.pay.pole.1,high.src,high.w2,high.w5,ut,yn,cm,lm,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,ut,yn,lm,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.w2,high.w5,ut,yn,lm,g0x1,y,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.w2,high.w5,ut,yn,lm,g0x0,g0x1,y,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,high.w2,ut,av,yn,lm,g0x0,g0x1,y,d0x1,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,ut,yn,lm,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,ut,yn,lm,g0x1,y,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.w2,high.w5,ut,yn,lm,g0x0,g0x1,y,d1x0]
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,high.w2,ut,yn,lm,g0x0,g0x1,y,d0x1,d0x3,d1x0]
    ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,high.w2,av,yn,lm,g0x1,y,d0x1,d0x3,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,lm,g0x0,g0x1,y,d0x1,d0x3,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.w2,high.w5,ut,yn,cm,lm,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
