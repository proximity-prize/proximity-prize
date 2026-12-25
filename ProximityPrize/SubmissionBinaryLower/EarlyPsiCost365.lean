import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem earlyPsiCost365:MixRules62 .psi 16 ⟨100000060,100000060,-93609729,32406207,45182408,-22411505,-23564674,396959,5028836,0,285177,10411952,-22419704,10,2817543,492910,1074544⟩ 0:=by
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
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,yn,erz,kwz,z0x1,z0x2,z0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ur,yn,rb,erz,kz,kwz,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,kwz,az,z0x1,z0x2,z0x3,d0x0]
   ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,kwz,az,z0x1,z0x2,z0x3,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,kwz,az,z0x1,z0x2,z0x3,d0x0]
   ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ur,yn,rb,erz,kz,kwz,z0x1,z0x2,z0x3,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ur,yn,cm,rb,erz,kz,kwz,z0x1,z0x2,z0x3,d0x0]
   ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ur,yn,cm,rb,erz,kz,kwz,z0x1,z0x2,z0x3,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,az,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,az,z0x0,z0x1,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,h.limit,ur,yn,erz,az,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,ur,yn,erz,az,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ur,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pole.1,ur,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.cz,ut,yn,rb,ezr,erz,kz,kwz,z0x0,z0x1,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,az,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,az,z0x0,z0x1,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,az,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,az,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ur,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pole.1,ur,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.cz,ut,ur,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,az,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,az,z0x0,z0x1,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,kwz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,kwz,az,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,h.limit,ur,yn,rb,erz,kz,az,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ur,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pole.1,ur,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ur,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.cz,ut,ur,ue,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,ut,ur,yn,rb,ezr,erz,kz,kwz,z0x0,z0x1,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.cz,ut,ur,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,ut,ur,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ur,yn,rb,erz,kz,kwz,z0x0,z0x1,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ut,av,yn,erz,kz,kwz,z0x0,z0x1,d0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,ut,yn,rb,ezr,erz,kz,kwz,z0x0,z0x1,d0x1,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,av,yn,erz,kz,kwz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ut,ue,yn,rb,kz,kwz,z0x1,d0x0]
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
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pole.1,hg,uv,yn,her,lf,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.q.hK,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,av,yn,her,lf,z0x1,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ie,ut,uv,av,ay,cm,gr,her,z0x1,d0x0]
   ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,ue,yn,cm,ef,gr,her,lf,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,ue,yn,cm,gr,her,lf,z0x0,z0x1,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,yn,cm,gr,her,lf,z0x0,z0x1,d0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ur,ue,ay,her,lf,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,av,yn,ef,her,lf,z0x0,z0x1,d0x0,d2x0]
    ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ay,cm,ef,gr,her,lf,z0x0,z0x1,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,yn,cm,ef,gr,her,lf,z0x0,z0x1,d0x0,d1x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ay,cm,ef,gr,her,lf,z0x1,d0x0,d1x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ay,ef,gr,her,lf,z0x1,d1x1,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ay,ef,gr,her,lf,z0x1,d0x0,d1x1]
     ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,ue,yn,ef,gr,her,lf,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ay,ef,gr,her,lf,z0x0,z0x1,d1x1,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ay,ef,gr,her,lf,z0x1,d1x0,d1x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ay,ef,gr,her,lf,z0x1,d1x0,d1x1]
     ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,ue,yn,ef,gr,her,lf,z0x1,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,yn,ef,gr,her,lf,z0x0,z0x1,d1x0,d1x1,d2x0]
    ·rcases hf with d2x0|d2x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,her,lf,z0x1,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,her,lf,z0x0,z0x1,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,av,ue,yn,her,lf,z0x0,z0x1,d1x1,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,her,lf,z0x0,z0x1,d1x1,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,av,ue,yn,cm,ef,her,lf,z0x1,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,av,ue,yn,cm,ef,her,lf,z0x0,z0x1,d1x1,d2x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,av,ue,yn,cm,ef,her,lf,z0x0,z0x1,d1x1,d2x0,d3x1]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,av,ue,yn,cm,ef,her,lf,z0x0,z0x1,d1x1,d2x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ay,cm,ef,gr,her,lf,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ay,cm,ef,gr,her,lf,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ut,uv,av,yn,cm,ef,gr,her,lf,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ut,uv,av,ay,cm,ef,gr,her,lf,z0x2,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,ue,yn,cm,gr,her,lf,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,ue,yn,cm,gr,her,lf,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,ue,yn,cm,ef,gr,her,lf,z0x0,z0x2,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ue,ay,cm,ef,gr,her,lf,z0x2]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,ue,yn,cm,gr,her,lf,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,ue,yn,cm,gr,her,lf,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,ue,yn,cm,gr,her,lf,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ie,uv,yn,cm,ef,gr,her,lf,z0x0,z0x1]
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
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,rb,lmu2,xmu2,wax0,wax1,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,re,av,ue,yn,rb,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,re,av,ue,yn,rb,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,wax0,wax1,d1x0,d2x0,d2x1]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,rb,lmu2,xmu2,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,hg,re,av,ue,yn,rb,xmu2,wax0,wax1,d0x0,d1x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,hg,re,av,ue,yn,rb,lmu2,wax0,wax1,d0x0,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,ut,av,ue,yn,rb,rv,lmu2,wax0,wax1,d0x0,d1x0,d2x0,d2x1]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,rb,xmu2,lmu,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,re,av,ue,yn,rb,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,re,av,ue,yn,rb,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,wax0,wax1,d1x0,d2x0,d2x1]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,hs,hg,re,ut,ue,yn,rb,rv,lmu2,xmu2,wax0,wax1,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,re,ut,ue,yn,rb,rv,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,re,ut,ue,yn,rb,rv,wax0,wax1,d1x0,d2x1,d2x2]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,ut,ue,yn,cm,rb,rv,wax0,wax1,d1x0,d2x0,d2x1]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,xmu2,wax1,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,rb,lmu2,xmu2,wax0,wax1,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,rb,lmu2,wax0,wax1,wax3,d0x0,d1x0,d2x2]
      ·linarith only[h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,lmu2,wax0,wax3,d0x0,d1x0,d2x0,d2x1]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,xmu,wax1,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,rb,lmu2,xmu2,wax1,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,re,av,ue,yn,rb,lmu2,xmu2,wax1,wax3,d0x0]
      ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,wax0,wax3,d0x0,d1x0,d2x0,d2x1]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu,xmu,wax1,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,rb,lmu,xmu,wax0,wax1,wax3,d1x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,rb,lmu,wax0,wax1,wax3,d1x0,d2x2]
      ·linarith only[h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,wax0,wax3,d0x0,d1x0,d2x0,d2x1]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,ut,ue,yn,cm,rb,rv,xmu2,wax1,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,hg,ut,ue,yn,rb,rv,xmu2,wax0,wax1,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,hg,ut,ue,yn,rb,rv,wax0,wax1,wax3,d1x0,d2x2]
      ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,ut,ue,yn,cm,rb,rv,lmu2,wax0,wax3,d0x0,d1x0,d2x0,d2x1]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hX,re,av,ue,yn,cm,rb,lmu2,wax3,d0x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,lmu2,xmu2,wax2,wax3,d0x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hL,re,av,ue,yn,cm,rb,lmu2,xmu2,wax3,d0x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,lmu2,xmu2,wax2,wax3,d0x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,lmu,xmu,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,xmu2,lmu,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,lmu,xmu,wax3,d0x0,d1x0]
      ·linarith only[h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,lmu,xmu,wax3,d0x0,d1x0,d2x1]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,lmu,xmu,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,xmu2,lmu,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,xmu2,lmu,wax3,d0x0,d1x0]
      ·linarith only[h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,lmu,xmu,wax3,d0x0,d1x0,d2x1]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,ut,ue,yn,cm,rb,rv,lmu2,wax1,wax2,wax3,d0x0,d2x0]
      ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,ut,ue,yn,cm,rb,rv,lmu2,wax1,wax2,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,hs,hg,ut,av,ue,yn,rv,lmu2,xmu2,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,ut,ue,yn,cm,rb,rv,lmu2,wax0,wax3,d0x0,d1x0,d2x0,d2x1]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hL,re,av,ue,yn,cm,rb,lmu2,xmu2,wax2,d0x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,lmu2,xmu2,wax2,d0x0,d2x2]
      ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,lmu2,xmu2,wax2,d0x0,d2x2]
      ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,lmu2,xmu2,wax1,wax2,d0x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,xmu2,lmu,xmu,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,xmu2,lmu,xmu,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,xmu2,lmu,wax1,wax2,d0x0,d1x0]
      ·linarith only[h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,lmu,xmu,wax1,wax2,d0x0,d1x0]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,xmu2,lmu,wax0,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,xmu2,lmu,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,xmu2,lmu,wax1,wax2,d0x0,d1x0]
      ·linarith only[h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,av,ue,yn,cm,rb,rv,lmu2,lmu,xmu,wax0,wax2,d0x0,d1x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,ut,ue,yn,cm,rb,rv,lmu2,xmu2,wax1,wax2,d0x0,d2x0]
      ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,ut,ue,yn,cm,rb,rv,lmu2,wax0,wax1,wax2,d0x0,d2x0]
      ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,ut,ue,yn,cm,rb,rv,lmu2,wax0,wax1,wax2,d0x0,d2x0]
      ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,ur,ue,yn,cm,rb,rv,g0x0,wax0,wax1,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hL,re,av,ue,yn,rb,g0x0,y,d1x0]
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,hL,re,av,ue,yn,rb,rv,lmu2,xmu2,lmu,g0x0,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hL,hX,re,av,ue,yn,rb,g0x0,y,d1x0]
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,hs,re,ut,ue,yn,cm,rb,rv,lmu2,xmu2,g0x0,y,d0x0,d1x0]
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
   ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.hi,high.eq,high.w2,ut,av,yn,lm,la,lb,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.hi,high.eq,ut,av,yn,lm,la,lb,wax0,wax1,wax2]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,ut,yn,ay,cm,lm,la,wax0,wax1,wax2,d0x0,d0x2]
    ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,high.eq,high.w2,ut,av,yn,lm,la,lb,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,ut,av,yn,lm,la,wax0,wax1,wax2]
    ·linarith only[h.q.hc,h.q.hX,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,ut,yn,ay,cm,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,yn,ay,cm,lm,la,wax0,wax1,wax2,d0x0,d0x2]
    ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,high.w2,ut,ay,cm,lm,la,lb,wax0,wax1,d0x0,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,ut,yn,ay,cm,lm,la,wax0,wax1,d0x0,d0x1]
    ·linarith only[h.q.hc,h.q.hX,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,ut,yn,ay,cm,lm,la,wax0,wax1,d0x0,d0x1]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (6) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.hi,high.eq,ut,yn,la,wax0,wax1,d2x0]
      ·rcases step53 k (8) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.hi,high.eq,ut,yn,la,wax0,wax1,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.hi,high.eq,ut,av,yn,la,wax0,wax1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,high.hi,high.eq,ut,ay,la,wax0,wax1,d1x1,d1x2]
    ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,ut,yn,ay,cm,lm,la,wax0,wax1,d0x0,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,d0x0,d0x1]
    ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax3,d0x0,d0x1]
    ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,yn,ay,cm,lm,la,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,ut,yn,ay,cm,lm,la,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.hi,high.eq,ut,yn,lm,la,wax0,wax1,wax2,wax3]
    ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,yn,ay,cm,lm,la,wax0,wax1,wax3,d0x0,d0x1]
    ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,wax3,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,yn,ay,cm,lm,la,wax0,wax1,wax2,d0x0,d0x1]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 r (10) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.hi,high.eq,ut,yn,lm,wax0,wax1,wax2,d2x0]
      ·rcases step53 w (21) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,high.hi,high.eq,ut,yn,la,wax0,wax1,wax2,d4x0,d5x0]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,high.eq,av,yn,cm,la,wax0,wax1,wax2,d2x0,d3x0,d5x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.src,ut,yn,cm,g0x0,wax0,wax1,wax2,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.src,high.eq,ut,ay,cm,g0x0,wax0,wax1,wax2,d4x0,d5x1,d5x3]
       ·rcases step53 k (9) with d4x0|d4x0
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,yn,cm,g0x0,wax0,wax1,wax2,d3x0,d4x0]
        ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,yn,cm,g0x0,wax0,wax1,wax2,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,ut,yn,ay,cm,g0x0,wax0,wax1,wax2,d3x0,d5x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,high.hi,high.eq,ut,ay,lm,wax0,wax1,wax2,d1x1,d1x2]
    ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0,d0x2]
    ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0,d0x1]
    ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0,d0x2]
    ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0,d0x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hX,h.q.hi,h.cz,high.src,high.eq,high.w2,high.w5,av,ay,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x0,d2x1]
      ·rcases step53 k (13) with d3x0|d3x0
       ·rcases step53 r (10) with d4x0|d4x0
        ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lm,g0x0,wax0,wax1,wax2,d2x3,d4x0]
        ·linarith only[h.q.hX,h.cz,h.pay.pole.1,high.eq,high.w2,ut,yn,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x1,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hX,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,wax2,d1x0,d2x2,d2x3,d3x0]
      ·rcases step53 k (13) with d3x0|d3x0
       ·linarith only[h.q.hX,h.q.he.2,h.q.ha,h.cz,h.pay.pole.1,high.eq,av,yn,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,high.eq,av,yn,cm,lm,wax0,wax1,wax2,d1x0,d2x3,d3x0]
      ·linarith only[h.q.hX,h.q.hi,h.cz,h.pay.pole.1,high.src,high.eq,high.w2,ut,ay,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,ut,ay,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x1,d2x3]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,high.w5,ut,ay,cm,g0x0,wax0,wax1,wax2,d1x0,d1x1]
    ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,wax1,wax2,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,y7,d0x0,d0x1,d0x2]
     ·linarith only[h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,y7,d0x0,d0x1]
     ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,y7,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,y7,d0x0]
     ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,y7,d0x0,d0x1,d0x2]
     ·linarith only[h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,y7,d0x0,d0x1]
     ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax0,y7,d0x0,d0x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
       ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,high.w2,high.w5,ut,av,yn,cm,lm,la,g0x0,wax0,y7,d2x0,d2x1]
       ·rcases step53 k (17) with d3x0|d3x0
        ·rcases step53 r (10) with d4x0|d4x0
         ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,high.w2,high.w5,ut,av,yn,cm,lm,g0x0,wax0,y7,d2x2,d2x3,d4x0]
         ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,high.w5,ut,av,yn,cm,lm,g0x0,wax0,y7,d2x2,d2x3]
        ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,high.w5,ut,av,yn,cm,g0x0,wax0,y7,d2x2,d2x3,d3x0]
       ·rcases step53 k (17) with d3x0|d3x0
        ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,high.w5,ut,av,yn,cm,lm,g0x0,wax0,y7,d2x3,d3x0]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.w2,high.w5,ut,ay,cm,lm,g0x0,wax0,y7,d1x0,d2x3,d3x0]
       ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,av,yn,cm,lm,g0x0,wax0,y7,d2x3,d2x4]
       ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,yn,cm,lm,g0x0,wax0,y7,d2x1,d2x3,d2x4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,high.w5,ut,ay,cm,g0x0,wax0,y7,d1x0,d1x1]
    ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax1,ge8,d0x0,d0x1,d0x2]
     ·linarith only[h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax1,ge8,d0x0]
     ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax1,ge8,d0x0,d0x1,d0x2]
     ·linarith only[h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,av,ay,cm,lm,la,lb,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.floor,high.w2,high.w5,ut,av,yn,cm,lm,la,lb,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,high.eq,high.w2,ut,av,yn,lm,la,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,uv,av,ay,lm,la,lb,g0x1,y,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,high.w2,high.w5,ut,av,yn,lm,la,g0x0,g0x1,y,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,high.eq,high.w2,ut,yn,lm,la,g0x0,g0x1,y,d0x0,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,high.eq,ut,av,yn,lm,la,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.w2,ut,yn,ay,lm,la,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,av,yn,lm,la,g0x0,g0x1,y,d1x0]
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,ut,yn,lm,la,g0x0,g0x1,y,d0x1,d0x3,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,ut,yn,ay,lm,la,g0x1,y,d0x3,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,yn,lm,la,g0x0,g0x1,y,d0x1,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.b0,h.so,h.cz,h.pay.floor,high.w2,high.w5,ut,ue,ay,cm,lm,la,lb,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
