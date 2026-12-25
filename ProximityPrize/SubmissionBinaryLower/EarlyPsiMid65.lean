import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem earlyPsiMid65:MixRules62 .psi 16 ⟨100000060,100000060,-101670214,33997961,50235312,-84233073,-25396122,7269739,5463397,68466226,0,1868353,-24592481,10,3125000,0,1343620⟩ 0:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,erz,z0x0,z0x1,z0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x1,z0x3,d0x0]
   ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x1,z0x3,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x3,d0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,erz,z0x0,z0x1,z0x3,d0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hs,h.pay.pole.1,ut,ue,yn,erz,z0x0,z0x1,z0x3,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ue,yn,erz,z0x0,z0x1,z0x3,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,ut,ur,ue,yn,ay,erz,az,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.pay.pole.1,ut,ur,ue,yn,ay,erz,az,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x0,z0x1]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x0,z0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.pay.pole.1,ut,ue,yn,ay,erz,az,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x0,z0x1]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hs,h.cz,h.pay.pole.1,ut,ue,yn,erz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hs,h.pay.pole.1,ut,ue,yn,erz,z0x0,z0x1,d0x0,d0x1,d0x3]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ue,yn,ay,cm,erz,az,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ue,yn,cm,erz,kwz,z0x1,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,ay,ezr,kz,kwz,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,ue,yn,erz,kz,kwz,z0x1,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,av,yn,ay,ezr,kz,kwz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,ue,yn,erz,kz,kwz,z0x1,d0x0]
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
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pole.1,ie,hg,uv,yn,her,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hg,av,ur,ue,yn,her,z0x1,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,uv,av,ay,cm,gr,her,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,ur,ue,yn,gr,her,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,gr,her,z0x0,z0x1,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,uv,av,ay,gr,her,z0x0,z0x1,d1x0]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,hg,uv,av,ur,yn,her,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hg,av,ur,yn,her,z0x0,z0x1,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,uv,av,ur,ay,gr,her,z0x0,z0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,av,ur,yn,ay,gr,her,z0x0,z0x1,d1x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,av,ur,ay,gr,her,z0x0,z0x1,d0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,av,ur,yn,ay,gr,her,z0x1,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,av,ur,yn,ay,gr,her,z0x0,z0x1,d0x0,d1x1]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,av,ur,yn,ay,gr,her,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,av,ur,yn,ay,gr,her,z0x0,z0x1,d0x0,d1x1]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ur,ue,yn,gr,z0x1,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ur,ue,yn,gr,z0x0,z0x1,d1x0,d1x1]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,gr,her,z0x0,z0x1,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ur,ue,yn,gr,z0x0,z0x1,d1x0,d1x1]
    ·rcases hf with d2x0|d2x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,z0x0,z0x1,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,z0x0,z0x1,d1x0,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,z0x0,z0x1,d1x1,d2x0,d3x1]
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,z0x0,z0x1,d1x0,d1x1,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,av,ur,ue,yn,z0x0,z0x1,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,av,ur,ue,yn,z0x0,z0x1,d1x0,d1x1,d2x0]
      ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,av,ur,ue,yn,cm,z0x0,z0x1,d1x1,d2x0,d3x1]
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,av,ur,ue,yn,z0x0,z0x1,d1x0,d1x1,d2x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,av,ur,yn,ay,gr,her,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,uv,av,ur,ay,gr,her,z0x0,z0x2]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,ut,uv,ur,yn,gr,her,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,uv,av,ur,yn,ay,gr,her,z0x2,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,cm,gr,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,gr,her,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,gr,her,z0x0,z0x2,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ie,uv,av,ur,yn,ef,gr,her,z0x2]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,cm,gr,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,cm,gr,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,uv,av,ue,yn,cm,gr,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,uv,av,ur,yn,ay,ef,gr,her,z0x0,z0x1]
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
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,lmu2,wax0,wax1,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,rv,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,rv,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu,wax0,wax1,d1x0,d2x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,lmu2,lmu,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ur,ue,yn,rv,wax0,wax1,d0x0,d1x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ur,ue,yn,rv,lmu2,wax0,wax1,d0x0,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,ut,ur,ue,yn,rv,wax0,wax1,d1x0,d2x0]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,lmu,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,rv,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,rv,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu2,wax0,wax1,d0x0,d1x0,d2x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,ut,ue,yn,rv,lmu2,wax0,wax1,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,ut,ur,ue,yn,rv,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,ut,ur,ue,yn,rv,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,ut,ur,ue,yn,rv,wax0,wax1,d1x0,d2x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu2,wax1,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu2,wax0,wax1,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu2,wax0,wax1,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu,wax0,wax3,d1x0,d2x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu2,lmu,wax1,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu2,wax1,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,rv,lmu2,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu2,wax0,wax3,d0x0,d1x0,d2x0]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu2,lmu,wax1,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu,wax0,wax1,wax3,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu,wax0,wax1,wax3,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,rv,lmu,wax0,wax3,d1x0,d2x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,ut,ur,ue,yn,rv,lmu2,wax1,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,ut,ur,ue,yn,rv,wax0,wax1,wax3,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,ut,ur,ue,yn,rv,wax0,wax1,wax3,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,ut,ur,ue,yn,rv,lmu,wax0,wax3,d1x0,d2x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,cm,rv,lmu2,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,cm,rv,lmu2,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,cm,rv,lmu2,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,cm,rv,lmu,wax0,wax3,d1x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,lmu,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,lmu,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,lmu,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,lmu,wax0,wax3,d0x0,d1x0]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,wax0,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,lmu,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,wax0,wax3,d0x0,d1x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,ut,ur,ue,yn,rv,lmu2,wax0,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,ut,ur,ue,yn,rv,lmu2,wax0,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,ut,ur,ue,yn,rv,lmu2,wax0,wax3,d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,ut,ur,ue,yn,rv,lmu,wax0,wax3,d1x0,d2x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,cm,rv,g0x0,wax2,d0x0,d2x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,cm,rv,lmu2,wax2,d0x0,d2x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ue,yn,cm,rv,lmu2,wax2,d0x0,d2x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,g0x0,wax2,d0x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu,g0x0,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,lmu,g0x0,wax2,d0x0,d1x0]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,lmu,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,lmu,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,lmu,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,av,ur,ue,yn,cm,rv,lmu2,lmu,g0x0,wax2,d0x0,d1x0]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,ut,ur,ue,yn,cm,rv,lmu2,wax2,d0x0,d2x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,ut,ur,ue,yn,cm,rv,lmu2,wax2,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,ut,ur,ue,yn,rv,lmu2,wax0,wax2,d0x0,d2x0]
      ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,ur,ue,yn,cm,rv,lmu2,g0x0,wax0,wax2,d0x0]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,hs,hg,uv,av,ue,yn,y,d1x0]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hL,av,ur,ue,yn,rv,lmu2,lmu,g0x0,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,hs,hg,uv,av,ue,yn,y,d1x0]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hL,ut,ur,ue,yn,rv,lmu2,g0x0,y,d0x0,d1x0]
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
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.eq,ut,av,yn,lm,la,wax0,wax1,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.eq,ut,av,yn,lm,la,wax0,wax2]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.eq,ut,av,yn,lm,la,wax0,wax1,wax2]
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax2,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,lm,la,wax0,wax1,d0x0,d0x1]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (6) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,high.hi,high.eq,ut,av,yn,la,wax0,wax1]
      ·rcases step53 k (8) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,high.hi,high.eq,ut,av,yn,la,wax0,wax1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,high.hi,high.eq,ut,av,yn,la,wax0,wax1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.b0,h.so,h.cz,high.hi,high.eq,ut,av,yn,ay,lm,la,wax0,wax1,d1x2]
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,lm,la,wax0,wax1,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,lm,la,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,high.hi,high.eq,ut,av,yn,lm,la,wax0,wax1,wax3]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax3,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax2,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax2,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax2,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax2,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax2,d0x0,d0x1]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 r (10) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,high.hi,high.eq,ut,av,yn,lm,wax0,wax2,d2x0]
      ·rcases step53 w (21) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,high.hi,high.eq,ut,av,yn,la,wax0,wax2,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,ut,av,yn,wax0,wax2,d2x0,d3x0,d5x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,high.src,ut,yn,cm,g0x0,wax0,wax2,d1x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,high.src,high.eq,ut,av,ay,cm,g0x0,wax0,wax2,d4x0,d5x1,d5x3]
       ·rcases step53 k (9) with d4x0|d4x0
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,ut,yn,cm,g0x0,wax0,wax2,d1x0,d3x0,d4x0]
        ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,yn,cm,g0x0,wax0,wax2,d1x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,high.eq,ut,av,yn,cm,lm,g0x0,wax0,wax2,d3x0,d5x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,high.hi,high.eq,ut,av,ay,lm,wax0,wax2,d1x1,d1x2]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax2,d0x0,d0x1]
    ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax2,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hi,h.cz,high.src,high.eq,high.w2,av,yn,ay,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x0]
      ·rcases step53 k (13) with d3x0|d3x0
       ·rcases step53 r (10) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.cz,high.w2,high.w5,ut,av,yn,cm,lm,wax0,wax1,wax2,d4x0]
        ·linarith only[h.cz,high.eq,high.w2,ut,yn,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hi,h.q.ha,h.cz,h.pay.pole.1,high.eq,high.w2,av,yn,cm,g0x0,wax0,wax1,wax2,d1x0,d2x2,d3x0]
      ·rcases step53 k (13) with d3x0|d3x0
       ·linarith only[h.q.he.2,h.cz,h.pay.pole.1,high.eq,ut,av,yn,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.hi,high.eq,ut,av,yn,lm,wax0,wax1,wax2,d1x0,d3x0]
      ·linarith only[h.q.he.1,h.cz,high.src,high.eq,high.w2,ut,ay,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x0,d2x1]
      ·linarith only[h.q.he.1,h.cz,high.src,high.eq,high.w2,ut,ay,cm,lm,g0x0,wax0,wax1,wax2,d1x0,d2x0,d2x1]
     ·linarith only[h.q.he.2,h.q.hi,h.cz,high.eq,high.w2,high.w5,ut,av,ay,cm,g0x0,wax0,wax1,wax2,d1x0,d1x1]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,wax1,wax2,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,y7,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,y7,d0x0]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,y7,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,y7,d0x0]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,y7,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,y7,d0x0]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax0,y7,d0x0,d0x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
       ·linarith only[h.q.hL,h.q.hi,h.cz,high.src,high.eq,high.w2,av,yn,ay,cm,lm,g0x0,wax0,y7,d1x0,d2x0]
       ·rcases step53 k (17) with d3x0|d3x0
        ·rcases step53 r (10) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.cz,high.w2,high.w5,ut,av,yn,cm,lm,wax0,y7,d4x0]
         ·linarith only[h.q.hL,h.cz,high.eq,high.w2,ut,yn,cm,lm,g0x0,wax0,y7,d1x0,d2x0,d2x1,d3x0,d4x0]
        ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,high.eq,high.w2,av,yn,cm,g0x0,eq7,y7,d1x0,d2x2,d3x0]
       ·rcases step53 k (17) with d3x0|d3x0
        ·linarith only[h.q.hL,h.q.he.2,h.cz,h.pay.pole.1,high.eq,ut,av,yn,cm,lm,g0x0,wax0,y7,d1x0,d2x1,d3x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.hi,high.eq,ut,av,yn,lm,eq7,y7,d1x0,d3x0]
       ·linarith only[h.q.hL,h.q.hi,h.cz,high.src,high.eq,high.w2,ut,ay,cm,lm,g0x0,wax0,y7,d1x0,d2x0,d2x1]
       ·linarith only[h.q.hL,h.q.hi,h.cz,high.src,high.eq,high.w2,ut,ay,cm,lm,g0x0,wax0,y7,d1x0,d2x0,d2x1]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,high.eq,high.w2,high.w5,ut,av,ay,cm,g0x0,wax0,y7,d1x0,d1x1]
    ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax1,ge8,d0x0]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax1,ge8,d0x0]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax1,ge8,d0x0]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,lm,la,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.w2,high.w5,ut,av,yn,cm,lm,la,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,lm,la,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,hw,lm,la,g0x1,y,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,high.w2,high.w5,ut,av,yn,lm,la,g0x0,g0x1,y,d1x0]
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,high.eq,high.w2,ut,av,yn,lm,la,g0x0,g0x1,y,d0x1,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,ut,av,yn,lm,la,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.cz,high.eq,high.w2,high.w5,ut,av,yn,lm,la,g0x1,y,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,high.w2,high.w5,ut,av,yn,lm,la,g0x0,g0x1,y,d1x0]
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,high.eq,high.w2,ut,av,yn,lm,la,g0x0,g0x1,y,d0x1,d1x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,high.w2,high.w5,ut,av,yn,lm,la,g0x1,y,d0x1,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,high.w2,high.w5,ut,av,yn,lm,la,g0x0,g0x1,y,d0x1,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,ut,av,yn,cm,hw,lm,la,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
